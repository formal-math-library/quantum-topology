/-
The rank two cube in characteristic two does not depend on the parameter `t`.
-/
import Canon.Lemmas.Khovanov.RankTwoInvariance
import Canon.Lemmas.Khovanov.RankTwoShift
import Mathlib.Algebra.QuadraticAlgebra.Basic

/-!
# The rank two cube in characteristic two

Let `2 = 0` in `R` and `ω` a square root of `t`, adjoined as in `R[ω]/(ω² - t)`.  The substitution
`X ↦ X + ω` carries the algebra `R[X]/(X² - t)` to `R[X]/X²`, so its action on every circle carries
the cube of `0`, `t` to that of `0`, `0`.  As both cubes have entries in `R`, the part without `ω`
of that action does the same; it is unitriangular, so invertible.

## Main results

* `MutationInvariance.rankTwoMatrix_mul_rootGauge`: the gauge carries one matrix to the other.
* `MutationInvariance.numX_lt_of_shiftTransfer_ne_zero` and
  `MutationInvariance.isNilpotent_of_lowers`: the gauge is unitriangular, so invertible.
-/

namespace MutationInvariance

open KhovanovB KhovanovB.RankTwo Diagram

variable {R : Type} [CommRing R] {D : PD}

/-- The element `ω` with `ω² = t`. -/
def root (t : R) : QuadraticAlgebra R t 0 := ⟨0, 1⟩

/-- The part without `ω` of the substitution `X ↦ X + ω` on every circle. -/
def rootGauge (t : R) (D : PD) : Matrix (EnhancedState D) (EnhancedState D) R :=
  Matrix.of fun x y => (shiftTransfer (root t) x y).re

/-- The number of circles labelled `X` in an enhanced state. -/
def numX (x : EnhancedState D) : ℕ := (Finset.univ.filter fun C => x.label C = true).card

/-- **The gauge.**  Where `2 = 0` the gauge carries the cube of `0`, `t` to that of `0`, `0`. -/
theorem rankTwoMatrix_mul_rootGauge (h2 : (2 : R) = 0) (t : R) {σ : D.State → D.Crossing → ℤ}
    (hσ : IsSignAssignment D σ) :
    Matrix.of (rankTwoIncidence (0 : R) t D σ hσ) * rootGauge t D =
      rootGauge t D * Matrix.of (rankTwoIncidence (0 : R) 0 D σ hσ) := by
  let f : R →+* QuadraticAlgebra R t 0 := algebraMap R _
  have h2' : (2 : QuadraticAlgebra R t 0) = 0 := by
    have := congrArg f h2
    rwa [map_ofNat, map_zero] at this
  have hsq : root t ^ 2 = f t := by
    ext <;> simp [root, f, sq]
  ext x z
  have key := congrArg QuadraticAlgebra.re
    (sum_rankTwoIncidence_mul_shiftTransfer (R := QuadraticAlgebra R t 0) hσ (f 0) (f t) (root t)
      x z)
  rw [show f 0 + 2 * root t = f 0 by rw [h2', zero_mul, add_zero],
    show f t - f 0 * root t - root t ^ 2 = f 0 by rw [map_zero, hsq]; ring] at key
  simp only [← map_rankTwoIncidence] at key
  simp only [Matrix.mul_apply, Matrix.of_apply, rootGauge]
  let re : QuadraticAlgebra R t 0 →+ R :=
    ⟨⟨fun w => w.re, rfl⟩, fun _ _ => rfl⟩
  calc ∑ y, rankTwoIncidence 0 t D σ hσ x y * (shiftTransfer (root t) y z).re
      = re (∑ y, f (rankTwoIncidence 0 t D σ hσ x y) * shiftTransfer (root t) y z) := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun y _ => by simp [re, f]
    _ = re (∑ y, shiftTransfer (root t) x y * f (rankTwoIncidence 0 0 D σ hσ y z)) := key
    _ = _ := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun y _ => by simp [re, f]

/-- The substitution `X ↦ X + a` on every circle is unitriangular for the number of `X`-labels. -/
theorem shiftTransfer_self {S : Type*} [CommRing S] (a : S) (x : EnhancedState D) :
    shiftTransfer a x x = 1 := by
  rw [shiftTransfer, dif_pos rfl]
  exact Finset.prod_eq_one fun C _ => by cases h : x.label C <;> simp [shiftMatrix, h]

/-- Off the diagonal the substitution lowers the number of circles labelled `X`. -/
theorem numX_lt_of_shiftTransfer_ne_zero {S : Type*} [CommRing S] (a : S) {x y : EnhancedState D}
    (h : shiftTransfer a x y ≠ 0) (hxy : x ≠ y) : numX y < numX x := by
  by_cases hs : x.state = y.state
  · obtain ⟨s, l⟩ := x
    obtain ⟨s', l'⟩ := y
    obtain rfl : s = s' := hs
    rw [shiftTransfer, dif_pos rfl] at h
    have hle : ∀ C, l' C = true → l C = true := fun C hC => by
      by_contra hl
      refine h (Finset.prod_eq_zero (Finset.mem_univ C) ?_)
      simp only [cast_eq]
      simp [shiftMatrix, hC, Bool.eq_false_iff.2 hl]
    refine Finset.card_lt_card ⟨fun C hC => ?_, fun hsub => hxy ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hC ⊢
      exact hle C hC
    · have : l = l' := funext fun C => by
        cases hl : l C
        · cases hl' : l' C
          · rfl
          · exact absurd (hle C hl') (by simp [hl])
        · have := hsub (show C ∈ Finset.univ.filter fun C => l C = true by simp [hl])
          exact (Finset.mem_filter.1 this).2.symm
      rw [this]
  · exact absurd (shiftTransfer_eq_zero a hs) h

/-- A matrix that lowers a natural weight is nilpotent. -/
theorem isNilpotent_of_lowers {G : Type*} [Fintype G] [DecidableEq G] {N : Matrix G G R}
    (μ : G → ℕ) (h : ∀ x y, N x y ≠ 0 → μ y < μ x) : IsNilpotent N := by
  refine ⟨Finset.univ.sup μ + 1, ?_⟩
  have key : ∀ k x y, (N ^ k) x y ≠ 0 → μ y + k ≤ μ x := by
    intro k
    induction k with
    | zero =>
      intro x y hne
      by_cases hxy : x = y
      · simp [hxy]
      · simp [Matrix.one_apply_ne hxy] at hne
    | succ k ih =>
      intro x y hne
      rw [pow_succ, Matrix.mul_apply] at hne
      obtain ⟨z, -, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      have := ih x z (left_ne_zero_of_mul hz)
      have := h z y (right_ne_zero_of_mul hz)
      omega
  ext x y
  by_contra hne
  have := key _ x y hne
  have := Finset.le_sup (f := μ) (Finset.mem_univ x)
  omega

end MutationInvariance
