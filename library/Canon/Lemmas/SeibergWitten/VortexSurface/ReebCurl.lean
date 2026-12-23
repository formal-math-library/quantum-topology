/-
The Reeb field of a contact form is the curl of the form.
-/
import Canon.Lemmas.Manifold.FrameHodge.Harmonic
import Canon.Lemmas.Manifold.FrameHodge.Lattice
import Canon.Lemmas.SeibergWitten.VortexSurface.ReebFrame

/-!
# The curl of a contact form

## Main results

* `SeibergWitten.VortexSurface.frameCurl_eq_of_extDeriv_apply`: the curl of a one-form is the field
  whose two-form is the exterior derivative.
* `SeibergWitten.VortexSurface.IsReebFrame.frameCurl_eq`: in an orthonormal frame the Reeb field is
  the curl of the contact form.
* `SeibergWitten.VortexSurface.IsReebFrame.codifferential_eq_zero`: so it is divergence free.
-/

open Manifold Set
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y}
  {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ} {v : Y → Fin 3 → ℝ}
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}

/-- The components of a smooth one-form are smooth. -/
theorem contMDiff_apply_frame (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hα : IsSmoothForm (𝓡 3) α) (k : Fin 3) :
    ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun y => α y fun _ => e k y := by
  refine (hα.contMDiff_apply_vectorField (contMDiffOn_univ.1 (he.contMDiffOn k))).congr fun y => ?_
  exact congrArg (α y) (Matrix.vec_single_eq_const _).symm

/-- **The curl of a one-form** is the field whose two-form is the exterior derivative. -/
theorem frameCurl_eq_of_extDeriv_apply (hα : IsSmoothForm (𝓡 3) α)
    (h : ∀ (y : Y) (a b : Fin 3 → ℝ), extDeriv (𝓡 3) α y
      ![∑ k, a k • e k y, ∑ k, b k • e k y] = v y ⬝ᵥ (a ⨯₃ b)) (k : Fin 3) (y : Y) :
    frameCurl he (fun k y => α y fun _ => e k y) k y = v y k := by
  have h1 : ofFrame he (fun i y => α y fun _ => e i y) = α := funext fun x => by
    refine FrameHodge.form_ext_frame he fun w => ?_
    have hw : (fun i => e (w i) x) = ![e (w 0) x] := funext fun i => by fin_cases i; rfl
    rw [hw, ofFrame_apply_frame]
    exact congrArg (α x) (Matrix.vec_single_eq_const _).symm
  have h2 := extDeriv_ofFrame_apply he (contMDiff_apply_frame he hα) (k + 1) (k + 2) y
  have h3 := h y (Pi.single (k + 1) 1) (Pi.single (k + 2) 1)
  simp only [Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
    if_true] at h3
  rw [h1, h3] at h2
  refine h2.symm.trans ?_
  fin_cases k <;> simp [cross_apply, dotProduct, Fin.sum_univ_three]

namespace IsReebFrame

/-- The components of the contact form are smooth. -/
theorem contMDiff_apply (h : IsReebFrame o he α v) (k : Fin 3) :
    ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun y => α y fun _ => e k y :=
  contMDiff_apply_frame he h.isSmoothForm k

/-- The contact form is `1` on the Reeb field. -/
theorem dotProduct_eq_one (h : IsReebFrame o he α v) (y : Y) :
    (fun k => α y fun _ => e k y) ⬝ᵥ v y = 1 := by
  let A : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := (ContinuousAlternatingMap.ofSubsingleton ℝ
    (EuclideanSpace ℝ (Fin 3)) ℝ (0 : Fin 1)).symm (α y)
  let E (k : Fin 3) : EuclideanSpace ℝ (Fin 3) := e k y
  have h1 : A (∑ k, v y k • E k) = 1 := h.form_apply y
  rw [map_sum] at h1
  refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) h1
  rw [map_smul, smul_eq_mul, mul_comm]
  rfl

/-- **The Reeb field is the curl of the contact form.** -/
theorem frameCurl_eq (h : IsReebFrame o he α v) (k : Fin 3) (y : Y) :
    frameCurl he (fun k y => α y fun _ => e k y) k y = v y k :=
  frameCurl_eq_of_extDeriv_apply h.isSmoothForm h.extDeriv_apply k y

/-- The Reeb field is **divergence free**. -/
theorem codifferential_eq_zero [T2Space Y] [CompactSpace Y] (h : IsReebFrame o he α v) (y : Y) :
    FrameHodge.codifferential he (fun k x => v x k) y = 0 := by
  borelize Y
  have h1 := FrameHodge.codifferential_frameCurl he (contMDiff_pi_space.2 h.contMDiff_apply) y
  simpa only [h.frameCurl_eq] using h1

end IsReebFrame

end SeibergWitten.VortexSurface
