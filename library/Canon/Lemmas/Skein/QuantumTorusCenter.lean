import Canon.Lemmas.Skein.TwistedCenter
import Canon.Lemmas.Skein.QuantumTorus
import Canon.Lemmas.Skein.QuantumTorusRankTwo

/-!
# The centre of the symmetric part of a quantum torus

For a commutative domain `R`, a unit `q` which is not a root of unity and a skew non-degenerate
form `ω`, the symmetric part of the quantum torus `Skein.QuantumTorus R q ω` has centre `R`.  For
the rank two torus with the determinant form this is the algebraic half of Bullock–Przytycki,
Theorem 5.2 (1): by the theorem of Frohman and Gelca the symmetric part is the skein algebra of
the torus.
-/

namespace Skein

namespace QuantumTorus

variable {R : Type*} [CommRing R] [IsDomain R] {Λ : Type*} [AddCommGroup Λ]

/-- An element of the quantum torus commuting with every symmetric element `e b + e (-b)` is a
scalar, when `q` is not a root of unity and the form `ω` is skew and non-degenerate. -/
theorem eq_algebraMap_of_commute_threaded (q : Rˣ) (ω : Λ →+ Λ →+ ℤ)
    (hskew : ∀ a b, ω a b = -ω b a) (hq : ∀ n : ℕ, 0 < n → (q : R) ^ n ≠ 1)
    (hω : ∀ a, a ≠ 0 → ∃ b, ω a b ≠ 0) (x : QuantumTorus R q ω)
    (hx : ∀ b, x * (e q ω b + e q ω (-b)) = (e q ω b + e q ω (-b)) * x) :
    ∃ r : R, x = algebraMap R (QuantumTorus R q ω) r := by
  have hmul : ∀ a b, basis q ω a * basis q ω b = ((q ^ ω a b : Rˣ) : R) • basis q ω (a + b) := by
    intro a b
    simp only [basis_apply, e_mul_e]
  have hx' : ∀ b, x * (basis q ω b + basis q ω (-b)) = (basis q ω b + basis q ω (-b)) * x := by
    intro b
    simp only [basis_apply]
    exact hx b
  have h := TwistedCenter.eq_smul_of_commute_symmetric (basis q ω) q ω hmul hskew hq hω x hx'
  refine ⟨(basis q ω).repr x 0, ?_⟩
  rw [Algebra.algebraMap_eq_smul_one]
  rw [basis_apply, e_zero] at h
  exact h

/-- The centre of the symmetric part of a quantum torus over a domain is the ground ring, when
`q` is not a root of unity and the form `ω` is skew and non-degenerate. -/
theorem center_symmetricSubalgebra_eq_bot (q : Rˣ) (ω : Λ →+ Λ →+ ℤ)
    (hskew : ∀ a b, ω a b = -ω b a) (hq : ∀ n : ℕ, 0 < n → (q : R) ^ n ≠ 1)
    (hω : ∀ a, a ≠ 0 → ∃ b, ω a b ≠ 0) :
    Subalgebra.center R (symmetricSubalgebra (R := R) q ω) = ⊥ := by
  have hmul : ∀ a b, basis q ω a * basis q ω b = ((q ^ ω a b : Rˣ) : R) • basis q ω (a + b) := by
    intro a b
    simp only [basis_apply, e_mul_e]
  refine TwistedCenter.center_eq_bot_of_symmetric_mem (basis q ω) q ω hmul hskew hq hω
    (by rw [basis_apply, e_zero]) (symmetricSubalgebra q ω) ?_
  intro b
  simp only [basis_apply]
  exact e_add_e_neg_mem_symmetricSubalgebra b

/-- The determinant form on `ℤ × ℤ` is non-degenerate. -/
theorem exists_detForm_ne_zero (a : ℤ × ℤ) (ha : a ≠ 0) : ∃ b, detForm a b ≠ 0 := by
  by_cases h1 : a.1 = 0
  · have h2 : a.2 ≠ 0 := fun h2 => ha (Prod.ext h1 h2)
    exact ⟨(1, 0), by simp [detForm_apply, h2]⟩
  · exact ⟨(0, 1), by simp [detForm_apply, h1]⟩

/-- Bullock–Przytycki, Theorem 5.2 (1), in the quantum torus: over a domain `R` with `A` not a
root of unity, the centre of the symmetric part of the rank two quantum torus is `R`. -/
theorem center_symmetricSubalgebra_detForm_eq_bot (A : Rˣ)
    (hA : ∀ n : ℕ, 0 < n → (A : R) ^ n ≠ 1) :
    Subalgebra.center R (symmetricSubalgebra (R := R) A detForm) = ⊥ :=
  center_symmetricSubalgebra_eq_bot A detForm (fun a b => detForm_swap b a)
    hA exists_detForm_ne_zero

end QuantumTorus

end Skein
