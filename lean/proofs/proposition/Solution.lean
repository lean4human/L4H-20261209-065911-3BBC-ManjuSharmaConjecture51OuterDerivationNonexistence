import Mathlib.Data.Nat.Factorization.Basic
import Target

open NumberField

/-- The order of the quotient of the two root images is the conductor divided by this gcd. -/
private theorem manjuSharma51_order {r p e₁ e₂ m : ℕ}
    (hp : p.Prime) (hp₂ : p ≠ 2) (hm : 0 < m)
    (hm₂ : ¬ 2 ∣ m) (hmp : ¬ p ∣ m) :
    let n := 2 ^ r * p
    let d := 2 ^ e₁ * p ^ e₂ * m
    n / n.gcd d = 2 ^ (r - e₁) * p ^ (1 - e₂) := by
  dsimp
  have hn : 2 ^ r * p ≠ 0 := mul_ne_zero (pow_ne_zero _ (by decide)) hp.ne_zero
  have hd : 2 ^ e₁ * p ^ e₂ * m ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by decide)) (pow_ne_zero _ hp.ne_zero)) hm.ne'
  have hg := Nat.gcd_dvd_left (2 ^ r * p) (2 ^ e₁ * p ^ e₂ * m)
  apply Nat.eq_of_factorization_eq
  · exact (Nat.div_pos (Nat.le_of_dvd hn.bot_lt hg) (Nat.gcd_pos_of_pos_left _ hn.bot_lt)).ne'
  · exact mul_ne_zero (pow_ne_zero _ (by decide)) (pow_ne_zero _ hp.ne_zero)
  intro q
  rw [Nat.factorization_div hg, Nat.factorization_gcd hn hd]
  rw [Nat.factorization_mul (by positivity : 2 ^ r ≠ 0) hp.ne_zero,
      Nat.factorization_mul (mul_ne_zero (pow_ne_zero _ (by decide)) (pow_ne_zero _ hp.ne_zero)) hm.ne',
      Nat.factorization_mul (by positivity : 2 ^ e₁ ≠ 0) (pow_ne_zero _ hp.ne_zero),
      Nat.factorization_mul (by positivity : 2 ^ (r - e₁) ≠ 0)
        (pow_ne_zero _ hp.ne_zero)]
  simp only [Nat.prime_two.factorization_pow, hp.factorization_pow, hp.factorization,
    Finsupp.tsub_apply, Finsupp.inf_apply, Finsupp.add_apply]
  rcases eq_or_ne q 2 with rfl | hq₂
  · simp [hp₂, Nat.factorization_eq_zero_of_not_dvd hm₂]
    omega
  rcases eq_or_ne q p with rfl | hqp
  · simp [hp₂, Nat.factorization_eq_zero_of_not_dvd hmp]
    omega
  simp [hq₂, hqp]

/-- For any other order greater than one, the cyclotomic polynomial evaluates to one at one. -/
private theorem manjuSharma51_unit {O : Type*} [CommRing O] [IsDomain O] {n : ℕ} (hn : 0 < n)
    {w : O} (hw : IsPrimitiveRoot w n)
    (hnp : ∀ {q : ℕ}, q.Prime → ∀ k : ℕ, q ^ k ≠ n) : IsUnit (w - 1) := by
  apply isUnit_iff_dvd_one.mpr
  have h := Polynomial.sub_dvd_eval_sub w 1 (Polynomial.cyclotomic n O)
  rw [(hw.isRoot_cyclotomic hn).eq_zero, Polynomial.eval_one_cyclotomic_not_prime_pow hnp,
    zero_sub] at h
  simpa using h

/-- An ordered pair of odd residue representatives has an even positive difference. -/
private theorem manjuSharma51_exp_pos {n u v p e₁ e₂ m : ℕ}
    (hn : 2 ∣ n) (hu : u.Coprime n) (hv : v.Coprime n)
    (hp : ¬ 2 ∣ p) (hm : ¬ 2 ∣ m) (hd : v = u + 2 ^ e₁ * p ^ e₂ * m) :
    1 ≤ e₁ := by
  have hu' : ¬ 2 ∣ u := fun h => by
    have := Nat.dvd_gcd h hn
    rw [hu.gcd_eq_one] at this
    contradiction
  have hv' : ¬ 2 ∣ v := fun h => by
    have := Nat.dvd_gcd h hn
    rw [hv.gcd_eq_one] at this
    contradiction
  by_contra! he
  have he₀ : e₁ = 0 := by omega
  rw [he₀, pow_zero, one_mul] at hd
  have hEven : 2 ∣ p ^ e₂ * m := by omega
  exact (Nat.prime_two.dvd_mul.mp hEven).elim
    (fun h => hp (Nat.prime_two.dvd_of_dvd_pow h)) hm

/-- A unit difference of the root images makes every derivation inner. -/
private theorem manjuSharma51_inner_of_unit {O : Type*} [CommRing O]
    {z : O} {σ τ : O →ₐ[ℤ] O} {D : O →ₗ[ℤ] O}
    (hD : ManjuSharma51.IsDerivation σ τ D) (h : IsUnit (τ z - σ z)) :
    ManjuSharma51.IsInner σ τ D := by
  obtain ⟨δ, hδ⟩ := h
  refine ⟨(↑δ⁻¹ : O) * D z, ?_⟩
  intro x
  have hcomm : D (x * z) = D (z * x) := congrArg D (mul_comm x z)
  rw [hD x z, hD z x] at hcomm
  have hrel : D x * (τ z - σ z) = D z * (τ x - σ x) := by
    linear_combination hcomm
  rw [← hδ] at hrel
  calc
    D x = (↑δ⁻¹ : O) * (D x * δ) := by
      rw [mul_left_comm, ← mul_assoc, mul_assoc (D x), Units.inv_mul, mul_one]
    _ = _ := by
      rw [hrel]
      ring

theorem wishpool_solution : wishpool_target_prop := by
  intro r p hr hp hp₂ n K _ _ _ _ ζ hζ z σ τ hστ
    u v e₁ e₂ m hu hnᵤ hv hnᵥ hcu hcv hσ hτ hm hm₂ hmp he hcase D hD
  let d := 2 ^ e₁ * p ^ e₂ * m
  have horder : IsPrimitiveRoot (z ^ d) (2 ^ (r - e₁) * p ^ (1 - e₂)) := by
    rw [← manjuSharma51_order hp hp₂ hm hm₂ hmp]
    apply hζ.toInteger_isPrimitiveRoot.pow_div_gcd
    exact (Nat.gcd_pos_of_pos_left _ (NeZero.pos n)).ne'
  have hdiff : τ z - σ z = z ^ u * (z ^ d - 1) := by
    rw [hσ, hτ, he, ← show d = 2 ^ e₁ * p ^ e₂ * m from rfl, pow_add, mul_sub, mul_one]
  have hord_ne_one : 2 ^ (r - e₁) * p ^ (1 - e₂) ≠ 1 := by
    intro h
    have hw : z ^ d = 1 := by simpa [h] using horder.pow_eq_one
    apply hστ
    apply hζ.integralPowerBasis.algHom_ext
    rw [hζ.integralPowerBasis_gen]
    have heq : τ z - σ z = 0 := by rw [hdiff, hw, sub_self, mul_zero]
    exact (sub_eq_zero.mp heq).symm
  have hpodd : ¬ 2 ∣ p := fun h => hp₂ ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h).symm
  have htwo : 2 ∣ n :=
    dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega : r ≠ 0)) p
  have he₁ : 1 ≤ e₁ := manjuSharma51_exp_pos htwo hcu hcv hpodd hm₂ he
  have hremaining : e₁ < r ∧ e₂ = 0 := by
    by_contra! h
    have h₃ : r ≤ e₁ ∧ 1 ≤ e₂ := by
      simp only [ManjuSharma51.OuterCase, not_or] at hcase
      omega
    apply hord_ne_one
    simp [Nat.sub_eq_zero_of_le h₃.1, Nat.sub_eq_zero_of_le h₃.2]
  have hql : ∀ {q : ℕ}, q.Prime → ∀ k : ℕ, q ^ k ≠ 2 ^ (r - e₁) * p ^ (1 - e₂) := by
    intro q hq k h
    have h₂ : 2 ∣ 2 ^ (r - e₁) * p ^ (1 - e₂) :=
      dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
    have hp' : p ∣ 2 ^ (r - e₁) * p ^ (1 - e₂) :=
      dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) _
    rw [← h] at h₂ hp'
    have h₂q := Nat.prime_eq_prime_of_dvd_pow Nat.prime_two hq h₂
    have hpq := Nat.prime_eq_prime_of_dvd_pow hp hq hp'
    exact hp₂ (hpq.trans h₂q.symm)
  have hunit := manjuSharma51_unit (Nat.mul_pos (pow_pos (by decide) _) (pow_pos hp.pos _))
    horder hql
  apply manjuSharma51_inner_of_unit hD
  rw [hdiff]
  exact ((hζ.toInteger_isPrimitiveRoot.isUnit (NeZero.ne n)).pow u).mul hunit
