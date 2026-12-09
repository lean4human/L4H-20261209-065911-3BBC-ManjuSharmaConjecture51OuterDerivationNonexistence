import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic

open NumberField

/-- The twisted Leibniz law for an integer-linear map. -/
def ManjuSharma51.IsDerivation {O : Type*} [CommRing O]
    (σ τ : O →ₐ[ℤ] O) (D : O →ₗ[ℤ] O) : Prop :=
  ∀ x y, D (x * y) = D x * τ y + σ x * D y

/-- A single multiplier in the integer ring must work for every input. -/
def ManjuSharma51.IsInner {O : Type*} [CommRing O]
    (σ τ : O →ₐ[ℤ] O) (D : O →ₗ[ℤ] O) : Prop :=
  ∃ γ : O, ∀ x, D x = γ * τ x - σ x * γ

/-- The two cases in Conjecture 5.1 that assert existence of a nonzero outer class. -/
def ManjuSharma51.OuterCase (r e₁ e₂ : ℕ) : Prop :=
  (1 ≤ e₁ ∧ e₁ ≤ r - 1 ∧ 1 ≤ e₂) ∨ (r ≤ e₁ ∧ e₂ = 0)

/-- The nonexistence assertion of Conjecture 5.1(iii). -/
def wishpool_target_prop : Prop :=
  ∀ (r p : ℕ), 1 ≤ r → p.Prime → p ≠ 2 →
  let n := 2 ^ r * p
  ∀ (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {n} ℚ K] [NeZero n]
    (ζ : K) (hζ : IsPrimitiveRoot ζ n),
  let z := hζ.toInteger
  ∀ (σ τ : RingOfIntegers K →ₐ[ℤ] RingOfIntegers K), σ ≠ τ →
  ∀ (u v e₁ e₂ m : ℕ), 0 < u → u < n → 0 < v → v < n →
    u.Coprime n → v.Coprime n → σ z = z ^ u → τ z = z ^ v →
    0 < m → ¬ 2 ∣ m → ¬ p ∣ m → v = u + 2 ^ e₁ * p ^ e₂ * m →
    ¬ ManjuSharma51.OuterCase r e₁ e₂ →
    ∀ D : RingOfIntegers K →ₗ[ℤ] RingOfIntegers K,
      ManjuSharma51.IsDerivation σ τ D → ManjuSharma51.IsInner σ τ D
