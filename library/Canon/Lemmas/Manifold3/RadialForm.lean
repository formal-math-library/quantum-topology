/-
One-forms on three-space that are invariant under rotations about the vertical axis.
-/
import Canon.Lemmas.Manifold.DifferentialForm.Basic
import Canon.Lemmas.Manifold.DifferentialForm.WedgeLeibniz
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Manifold.Orientation.Euclidean
import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.Lemmas.Manifold.SpinHalfPlane
import Mathlib.Tactic

/-!
# Radial one-forms on three-space

The forms `f(s) dz + g(s) (x dy - y dx)` with `s = x² + y²`, their exterior derivatives and the
values of `α ∧ dα`.
-/

open scoped Manifold ContDiff
open Set Module Manifold

namespace Manifold3.RadialForm

/-- Euclidean three-space. -/
abbrev Space3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The constant one-form `dxᵢ`. -/
noncomputable def dx (i : Fin 3) : Space3 [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ Space3 ℝ (0 : Fin 1) (EuclideanSpace.proj i)

/-- The one-form with the coefficient functions `c`. -/
noncomputable def form (c : Fin 3 → Space3 → ℝ) : Space3 → Space3 [⋀^Fin 1]→L[ℝ] ℝ :=
  fun p => ∑ i, c i p • dx i

/-- The coefficients of `f(s) dz + g(s) (x dy - y dx)`, `s = x² + y²`. -/
noncomputable def radialCoeff (f g : ℝ → ℝ) : Fin 3 → Space3 → ℝ :=
  ![fun p => -(g (p 0 ^ 2 + p 1 ^ 2) * p 1), fun p => g (p 0 ^ 2 + p 1 ^ 2) * p 0,
    fun p => f (p 0 ^ 2 + p 1 ^ 2)]

/-- The form `f(s) dz + g(s) (x dy - y dx)`. -/
noncomputable def radialForm (f g : ℝ → ℝ) :
    Space3 → Space3 [⋀^Fin 1]→L[ℝ] ℝ :=
  form (radialCoeff f g)

/-- The value of a coordinate form. -/
theorem dx_apply (i : Fin 3) (w : Fin 1 → Space3) : dx i w = w 0 i :=
  rfl

/-- The value of a form on one vector. -/
theorem form_apply (c : Fin 3 → Space3 → ℝ) (p v : Space3) :
    form c p ![v] = c 0 p * v 0 + c 1 p * v 1 + c 2 p * v 2 := by
  simp [form, dx_apply, Fin.sum_univ_three]

/-- A smooth radial form is smooth. -/
theorem isSmoothForm_radialForm {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    IsSmoothForm 𝓘(ℝ, Space3) (M := Space3) (radialForm f g) := by
  refine (isSmoothForm_self_iff (V := ℝ) (k := 1) _).2 ?_
  show ContDiff ℝ ∞ fun q : Space3 => ∑ i, radialCoeff f g i q • dx i
  refine ContDiff.sum fun i _ => ?_
  refine ContDiff.smul (f := fun q : Space3 => radialCoeff f g i q) (g := fun _ : Space3 => dx i) ?_
    contDiff_const
  have hs : ContDiff ℝ ∞ fun p : Space3 => p 0 ^ 2 + p 1 ^ 2 := by fun_prop
  fin_cases i <;> simp only [radialCoeff, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.reduceFinMk, Matrix.cons_val]
  · exact ((hg.comp hs).mul (by fun_prop)).neg
  · exact (hg.comp hs).mul (by fun_prop)
  · exact hf.comp hs

/-- The exterior derivative of a radial form. -/
theorem extDeriv_radialForm {f g : ℝ → ℝ} {f' g' : ℝ} (p u v : Space3)
    (hf : HasDerivAt f f' (p 0 ^ 2 + p 1 ^ 2)) (hg : HasDerivAt g g' (p 0 ^ 2 + p 1 ^ 2)) :
    Manifold.extDeriv 𝓘(ℝ, Space3) (M := Space3) (radialForm f g) p ![u, v] =
      2 * (g (p 0 ^ 2 + p 1 ^ 2) + g' * (p 0 ^ 2 + p 1 ^ 2)) * (u 0 * v 1 - u 1 * v 0) +
        2 * f' * (p 0 * (u 0 * v 2 - u 2 * v 0) + p 1 * (u 1 * v 2 - u 2 * v 1)) := by
  have h0 : HasFDerivAt (fun p : Space3 => p 0) (EuclideanSpace.proj (0 : Fin 3) : Space3 →L[ℝ] ℝ) p :=
    (EuclideanSpace.proj (0 : Fin 3) : Space3 →L[ℝ] ℝ).hasFDerivAt
  have h1 : HasFDerivAt (fun p : Space3 => p 1) (EuclideanSpace.proj (1 : Fin 3) : Space3 →L[ℝ] ℝ) p :=
    (EuclideanSpace.proj (1 : Fin 3) : Space3 →L[ℝ] ℝ).hasFDerivAt
  have hs := (h0.pow 2).fun_add (h1.pow 2)
  have hG := hg.comp_hasFDerivAt p hs
  have hF := hf.comp_hasFDerivAt p hs
  have hc0 := ((hG.mul h1).neg).smul_const (dx 0)
  have hc1 := (hG.mul h0).smul_const (dx 1)
  have hc2 := hF.smul_const (dx 2)
  have h : HasFDerivAt (radialForm f g) _ p := ((hc0.fun_add hc1).fun_add hc2).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun q => by
      simp [radialForm, form, radialCoeff, Fin.sum_univ_three, Function.comp]; exact neg_smul (R := ℝ) _ (dx 0))
  have hd : Manifold.extDeriv 𝓘(ℝ, Space3) (M := Space3) (radialForm f g) p ![u, v] =
      _root_.extDeriv (radialForm f g) p ![u, v] :=
    congrArg (fun η : Space3 [⋀^Fin 2]→L[ℝ] ℝ => η ![u, v])
      (congrFun (extDeriv_self (E := Space3) (V := ℝ) (k := 1) (radialForm f g)) p)
  rw [hd, ← extDerivWithin_univ, Manifold.extDerivWithin_apply_pair, fderivWithin_univ, h.fderiv]
  simp [dx_apply]
  ring

/-- The volume of `α ∧ dα` for a radial form. -/
theorem wedge_radialForm {f g : ℝ → ℝ} {f' g' : ℝ} (p u v w : Space3)
    (hf : HasDerivAt f f' (p 0 ^ 2 + p 1 ^ 2)) (hg : HasDerivAt g g' (p 0 ^ 2 + p 1 ^ 2)) :
    wedgeOne 𝓘(ℝ, Space3) (M := Space3) (ContinuousLinearMap.mul ℝ ℝ) (radialForm f g)
        (Manifold.extDeriv 𝓘(ℝ, Space3) (M := Space3) (radialForm f g)) p ![u, v, w] =
      (2 * f (p 0 ^ 2 + p 1 ^ 2) * g (p 0 ^ 2 + p 1 ^ 2) + 2 * (p 0 ^ 2 + p 1 ^ 2) *
          (f (p 0 ^ 2 + p 1 ^ 2) * g' - g (p 0 ^ 2 + p 1 ^ 2) * f')) *
        (u 0 * (v 1 * w 2 - v 2 * w 1) - u 1 * (v 0 * w 2 - v 2 * w 0) +
          u 2 * (v 0 * w 1 - v 1 * w 0)) := by
  refine (wedgeOne_apply_two (I := 𝓘(ℝ, Space3)) (M := Space3) (ContinuousLinearMap.mul ℝ ℝ)
    (radialForm f g) (Manifold.extDeriv 𝓘(ℝ, Space3) (M := Space3) (radialForm f g)) p u v w).trans ?_
  simp only [ContinuousLinearMap.mul_apply']
  rw [extDeriv_radialForm p u v hf hg, extDeriv_radialForm p u w hf hg,
    extDeriv_radialForm p v w hf hg]
  have hα : ∀ y : Space3, (radialForm f g p : Space3 [⋀^Fin 1]→L[ℝ] ℝ) ![y] =
      -(g (p 0 ^ 2 + p 1 ^ 2) * p 1) * y 0 + g (p 0 ^ 2 + p 1 ^ 2) * p 0 * y 1 +
        f (p 0 ^ 2 + p 1 ^ 2) * y 2 := fun y => (form_apply _ p y).trans (by simp [radialCoeff])
  erw [hα u, hα v, hα w]
  ring

/-- The standard basis is positive. -/
noncomputable def stdBasis : Basis (Fin (finrank ℝ Space3)) ℝ Space3 :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex (finCongr finrank_euclideanSpace_fin.symm)

/-- The standard basis gives the standard orientation. -/
theorem stdBasis_orientation (x : Space3) :
    stdBasis.orientation = (Orientation.euclidean 3).toFun x :=
  orientation_basisFun_reindex 3 x

/-- The vectors of the standard basis. -/
theorem stdBasis_apply (i : Fin 3) :
    stdBasis (finCongr finrank_euclideanSpace_fin.symm i) = EuclideanSpace.single i 1 := by
  simp [stdBasis]

end Manifold3.RadialForm
