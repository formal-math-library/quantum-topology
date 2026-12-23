/-
The values of products of forms on pairs, as linear functions of each factor.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.DiscSpace.AcyclicPair

/-!
# Linearity of products of forms on pairs

The values `crossValue (a x₁) (b x₂) w` are linear in each form, and the derivative of a product is
given by Leibniz' rule.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open Manifold Manifold.LocalCohomology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV AcyclicPair

variable {n : ℕ} {P : PolarisedManifold n} {i j N : ℕ}

/-- The value as a linear function of the first form. -/
def crossLeft (h : i + j = N) (b : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin j]→L[ℝ] ℝ)
    (x : P.M × P.M) (w : Fin N → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) :
    ((x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin i]→L[ℝ] ℝ) →ₗ[ℝ] ℝ where
  toFun a := castForm h (externalWedge a b) x w
  map_add' a a' := by rw [externalWedge_add_left]; subst h; rfl
  map_smul' c a := by rw [externalWedge_smul_left, castForm_smul]; rfl

/-- The value as a linear function of the second form. -/
def crossRight (h : i + j = N) (a : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin i]→L[ℝ] ℝ)
    (x : P.M × P.M) (w : Fin N → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) :
    ((x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin j]→L[ℝ] ℝ) →ₗ[ℝ] ℝ where
  toFun b := castForm h (externalWedge a b) x w
  map_add' b b' := by rw [externalWedge_add_right]; subst h; rfl
  map_smul' c b := by rw [externalWedge_smul_right, castForm_smul]; rfl

/-- The value is the value on pairs. -/
theorem crossLeft_apply (h : i + j = N)
    (a : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin i]→L[ℝ] ℝ)
    (b : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin j]→L[ℝ] ℝ) (x : P.M × P.M)
    (w : Fin N → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) :
    crossLeft h b x w a = crossValue (a x.1) (b x.2) w :=
  (crossValue_eq_externalWedge h a b x w).symm

/-- The value is the value on pairs. -/
theorem crossRight_apply (h : i + j = N)
    (a : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin i]→L[ℝ] ℝ)
    (b : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin j]→L[ℝ] ℝ) (x : P.M × P.M)
    (w : Fin N → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) :
    crossRight h a x w b = crossValue (a x.1) (b x.2) w :=
  (crossValue_eq_externalWedge h a b x w).symm

/-- **The derivative of a product.** -/
theorem extDeriv_product (h : i + j = N)
    {a : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin i]→L[ℝ] ℝ}
    {b : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin j]→L[ℝ] ℝ}
    (ha : IsSmoothForm (𝓡∂ (n + 1)) a) (hb : IsSmoothForm (𝓡∂ (n + 1)) b) (x : P.M × P.M)
    (w : Fin (N + 1) → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) :
    Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (castForm h (externalWedge a b)) x w =
      crossValue (Manifold.extDeriv (𝓡∂ (n + 1)) a x.1) (b x.2) w +
        (-1) ^ i * crossValue (a x.1) (Manifold.extDeriv (𝓡∂ (n + 1)) b x.2) w := by
  rw [crossValue_eq_externalWedge (show i + 1 + j = N + 1 by omega)
      (Manifold.extDeriv (𝓡∂ (n + 1)) a) b x w,
    crossValue_eq_externalWedge (show i + (j + 1) = N + 1 by omega)
      a (Manifold.extDeriv (𝓡∂ (n + 1)) b) x w,
    FieldTheoryResults.BV.extDeriv_castForm, extDeriv_externalWedge ha hb]
  exact castForm_add_smul_eval _ _ _ _ _ _ x w

/-- Renaming the degree does not change the value on pairs. -/
theorem crossValue_castForm_left {i' : ℕ} (h : i = i')
    (η : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin i]→L[ℝ] ℝ)
    (b : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin j]→L[ℝ] ℝ) (y : P.M)
    (w : Fin N → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) :
    crossValue (castForm h η y) b w = crossValue (η y) b w := by
  subst h
  rfl

/-- A renamed form on vectors, as a product of one factor. -/
theorem castForm_apply_eq_wedgeValue {q q' : ℕ} (h : q = q')
    (η : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ) (x : P.M)
    (w : Fin q' → EuclideanSpace ℝ (Fin (n + 1))) :
    castForm h η x w = wedgeValue [⟨q, η x⟩] w := by
  subst h
  exact (wedgeValue_singleton_apply (V := EuclideanSpace ℝ (Fin (n + 1))) (η x) w).symm

end QuantisationTheory.BVBFV
