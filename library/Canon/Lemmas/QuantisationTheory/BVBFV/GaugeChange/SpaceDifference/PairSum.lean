/-
Signed sums of products of forms on pairs of points, in mixed degrees.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.LeafShift.Products
import Canon.Lemmas.FieldTheoryResults.BV.CrossPrimitive

/-!
# Sums of products on pairs

A family of forms on each side gives, in one degree, the signed sum of the products of complementary
degree.  Its values are sums of values on pairs, and its derivative is given by Leibniz' rule.

## Main definitions

* `QuantisationTheory.BVBFV.degreeCast`: a form read in a given degree, zero in another.
* `QuantisationTheory.BVBFV.productSum`: the sum of the products.

## Main results

* `QuantisationTheory.BVBFV.extDeriv_productSum`: its derivative.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open Manifold Manifold.LocalCohomology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV AcyclicPair

variable {n : ℕ} {P : PolarisedManifold n}

/-- A form read in degree `q`, zero if its degree is another. -/
def degreeCast {p : ℕ} (q : ℕ) (η : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin p]→L[ℝ] ℝ) :
    (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ :=
  if h : p = q then castForm h η else 0

/-- In its own degree it is the form. -/
@[simp]
theorem degreeCast_self {q : ℕ} (η : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ) :
    degreeCast q η = η :=
  dif_pos rfl

/-- In another degree it is zero. -/
theorem degreeCast_of_ne {p q : ℕ} (h : p ≠ q)
    (η : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin p]→L[ℝ] ℝ) : degreeCast q η = 0 :=
  dif_neg h

/-- It keeps Dirichlet conditions. -/
theorem degreeCast_mem_relativeForms {s : Set P.N} {p : ℕ} (q : ℕ)
    (η : relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl s p) :
    degreeCast q η.1 ∈ relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl s q := by
  unfold degreeCast
  split
  next h => exact castForm_mem_relativeForms h η
  next => exact Submodule.zero_mem _

/-- Reading in the complementary degree does not change the value on pairs, on the left. -/
theorem crossValue_degreeCast_left {p q j N : ℕ} (h : q + j = N)
    (η : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin p]→L[ℝ] ℝ)
    (b : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin j]→L[ℝ] ℝ) (y : P.M)
    (w : Fin N → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) :
    crossValue (degreeCast q η y) b w = crossValue (η y) b w := by
  by_cases hpq : p = q
  · subst hpq
    rw [degreeCast_self]
  · rw [degreeCast_of_ne hpq]
    refine (?_ : _ = (0 : ℝ)).trans (?_ : _ = (0 : ℝ)).symm
    · refine ((crossLeft_apply h (0 : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ)
        (fun _ => b) (y, y) w).symm.trans (map_zero _))
    · exact dif_neg (by simp [degreeSum]; omega)

/-- Reading in the complementary degree does not change the value on pairs, on the right. -/
theorem crossValue_degreeCast_right {p q i N : ℕ} (h : i + q = N)
    (a : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin i]→L[ℝ] ℝ)
    (η : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin p]→L[ℝ] ℝ) (y : P.M)
    (w : Fin N → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) :
    crossValue a (degreeCast q η y) w = crossValue a (η y) w := by
  by_cases hpq : p = q
  · subst hpq
    rw [degreeCast_self]
  · rw [degreeCast_of_ne hpq]
    refine (?_ : _ = (0 : ℝ)).trans (?_ : _ = (0 : ℝ)).symm
    · refine ((crossRight_apply h (fun _ => a)
        (0 : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ) (y, y) w).symm.trans
        (map_zero _))
    · exact dif_neg (by simp [degreeSum]; omega)

/-- The value of a form on pairs at a point, as a linear function. -/
def pairEval {N : ℕ} (x : P.M × P.M)
    (w : Fin N → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) :
    P.PairForm N →ₗ[ℝ] ℝ where
  toFun η := η x w
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {R : Type} [Fintype R] {p q : R → ℕ} (c : R → ℝ)
  (A : ∀ r, relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart (p r))
  (B : ∀ r, relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.bPart (q r))

/-- **The signed sum of the products of degree `N`.** -/
def productSum (N : ℕ) : P.PairForm N :=
  ∑ r, if h : p r + q r = N then c r • castForm h (externalWedge (A r).1 (B r).1) else 0

/-- Its values. -/
theorem productSum_apply (N : ℕ) (x : P.M × P.M)
    (w : Fin N → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) :
    productSum c A B N x w = ∑ r, c r * crossValue ((A r).1 x.1) ((B r).1 x.2) w := by
  refine (map_sum (pairEval x w) _ _).trans ?_
  refine Finset.sum_congr rfl fun r _ => ?_
  split
  next h => exact congrArg (c r * ·) (crossValue_eq_externalWedge h (A r).1 (B r).1 x w).symm
  next h => exact (mul_eq_zero_of_right _ (dif_neg (by simpa [degreeSum] using h))).symm

/-- It is smooth with the conditions at all pairs. -/
theorem productSum_mem (N : ℕ) : productSum c A B N ∈ FieldTheoryResults.BV.pairForms P N := by
  refine Submodule.sum_mem _ fun r _ => ?_
  split
  next h => exact Submodule.smul_mem _ _ (FieldTheoryResults.BV.externalWedge_mem_pairForms h _ _)
  next => exact Submodule.zero_mem _

/-- It is smooth. -/
theorem isSmoothForm_productSum (N : ℕ) :
    IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (productSum c A B N) :=
  FieldTheoryResults.BV.isSmoothForm_of_mem_pairForms (productSum_mem c A B N)

/-- **Its derivative.** -/
theorem extDeriv_productSum (N : ℕ) (x : P.M × P.M)
    (w : Fin (N + 1) → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) :
    Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (productSum c A B N) x w =
      ∑ r, c r * (crossValue (Manifold.extDeriv (𝓡∂ (n + 1)) (A r).1 x.1) ((B r).1 x.2) w +
        (-1) ^ p r * crossValue ((A r).1 x.1) (Manifold.extDeriv (𝓡∂ (n + 1)) (B r).1 x.2) w) := by
  rw [productSum, FieldTheoryResults.BV.extDeriv_sum _ fun r _ => by
    split
    next h =>
      exact FieldTheoryResults.BV.isSmoothForm_of_mem_pairForms
        (Submodule.smul_mem _ _ (FieldTheoryResults.BV.externalWedge_mem_pairForms h _ _))
    next => exact isSmoothForm_zero]
  refine (map_sum (pairEval x w) _ _).trans ?_
  refine Finset.sum_congr rfl fun r _ => ?_
  split
  next h =>
    rw [Manifold.extDeriv_smul]
    exact congrArg (c r * ·) (extDeriv_product h (A r).2.1 (B r).2.1 x w)
  next h =>
    have h₁ : p r + 1 + q r ≠ N + 1 := by omega
    have h₂ : p r + (q r + 1) ≠ N + 1 := by omega
    rw [show crossValue (Manifold.extDeriv (𝓡∂ (n + 1)) (A r).1 x.1) ((B r).1 x.2) w = 0 from
        dif_neg (by simpa [degreeSum] using h₁),
      show crossValue ((A r).1 x.1) (Manifold.extDeriv (𝓡∂ (n + 1)) (B r).1 x.2) w = 0 from
        dif_neg (by simpa [degreeSum] using h₂), mul_zero, add_zero, mul_zero]
    exact congrArg (fun f : P.PairForm (N + 1) => f x w)
      (map_zero (extDerivLinear ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (P.M × P.M) N))

end QuantisationTheory.BVBFV

end
