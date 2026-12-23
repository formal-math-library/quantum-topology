/-
The diagonal of a series of series.
-/
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# The diagonal of a series of series

A series in `z` whose coefficients are series in `q` gives the series in `q` obtained by putting
`z = q`.  This is a homomorphism of rings.

## Main definitions

* `PowerSeries.diagonal`: the homomorphism.
-/

noncomputable section

open Finset

namespace PowerSeries

variable {A : Type*} [CommSemiring A]

/-- The substitution of the inner variable for the outer one. -/
def diagonalFun (F : PowerSeries (PowerSeries A)) : PowerSeries A :=
  mk fun n => ∑ p ∈ antidiagonal n, coeff p.2 (coeff p.1 F)

/-- The diagonal of a product. -/
theorem diagonalFun_mul (F G : PowerSeries (PowerSeries A)) :
    diagonalFun (F * G) = diagonalFun F * diagonalFun G := by
  ext n
  simp only [diagonalFun, coeff_mk, coeff_mul, map_sum, sum_mul_sum, ← sum_product']
  simp only [sum_sigma']
  refine sum_bij'
    (fun x _ => ⟨(x.2.1.1 + x.2.2.1, x.2.1.2 + x.2.2.2), ((x.2.1.1, x.2.2.1), (x.2.1.2, x.2.2.2))⟩)
    (fun y _ => ⟨(y.2.1.1 + y.2.2.1, y.2.1.2 + y.2.2.2), ((y.2.1.1, y.2.2.1), (y.2.1.2, y.2.2.2))⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨e, j⟩, ⟨e₁, e₂⟩, ⟨j₁, j₂⟩⟩ h
    simp only [mem_sigma, mem_product, mem_antidiagonal, and_true] at h ⊢
    omega
  · rintro ⟨⟨n₁, n₂⟩, ⟨e₁, j₁⟩, ⟨e₂, j₂⟩⟩ h
    simp only [mem_sigma, mem_product, mem_antidiagonal, and_true] at h ⊢
    omega
  · rintro ⟨⟨e, j⟩, ⟨e₁, e₂⟩, ⟨j₁, j₂⟩⟩ h
    simp only [mem_sigma, mem_product, mem_antidiagonal] at h
    obtain ⟨-, rfl, rfl⟩ := h
    rfl
  · rintro ⟨⟨n₁, n₂⟩, ⟨e₁, j₁⟩, ⟨e₂, j₂⟩⟩ h
    simp only [mem_sigma, mem_product, mem_antidiagonal] at h
    obtain ⟨-, rfl, rfl⟩ := h
    rfl
  · intros
    rfl

/-- **The diagonal** `z ↦ q` of a series in `z` over series in `q`. -/
def diagonal : PowerSeries (PowerSeries A) →+* PowerSeries A where
  toFun := diagonalFun
  map_zero' := by ext n; simp [diagonalFun]
  map_one' := by
    ext n
    rw [diagonalFun, coeff_mk]
    refine (sum_eq_single (0, n) (fun p hp hne => ?_) (fun h => absurd (by simp) h)).trans (by simp)
    rw [coeff_one, if_neg, map_zero]
    intro h0
    exact hne (Prod.ext h0 (by rw [mem_antidiagonal] at hp; simpa [h0] using hp))
  map_add' F G := by ext n; simp [diagonalFun, sum_add_distrib]
  map_mul' := diagonalFun_mul

/-- The coefficients of the diagonal. -/
theorem coeff_diagonal (F : PowerSeries (PowerSeries A)) (n : ℕ) :
    coeff n (diagonal F) = ∑ p ∈ antidiagonal n, coeff p.2 (coeff p.1 F) := by
  simp [diagonal, diagonalFun]

end PowerSeries
