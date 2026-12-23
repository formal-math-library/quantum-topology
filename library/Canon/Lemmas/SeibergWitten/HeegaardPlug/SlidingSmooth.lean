/-
Smoothness of the fields of a line that slides.
-/
import Canon.Lemmas.Manifold.DifferentialForm.DiffeomorphDeriv
import Canon.Lemmas.Manifold.FamilyInverse
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SpeedBounds

/-!
# Smoothness of the fields of a line that slides

An isotopy moves the fields of a path of exact fields. Everything depends smoothly on the time and
on the point: the inverse isotopy, its velocity, the one-forms and the fields.

## Main results

* `SeibergWitten.HeegaardPlug.isSmoothFamily_field`
* `SeibergWitten.HeegaardPlug.IsSlidingLine.isSmoothFamily_velocity`
-/

open Manifold FurtherProofs.MonopoleKnot SeibergWitten.LargeField SeibergWitten.VortexSurface Set
open scoped ContDiff

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- The fields of a smooth family of one-forms are a smooth family. -/
theorem isSmoothFamily_field {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {F : W → ExactField o} {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x} (hF : ∀ p, (F p).frame = e)
    (h : IsSmoothFunctionFamily fun p => formField e (F p).form) :
    IsSmoothFunctionFamily fun p => (F p).field := by
  have he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ := hF 0 ▸ (F 0).isFrame
  exact ((isFrameFamily_const he).frameCurl (he := fun _ => he) h).congr fun q => funext fun k =>
    (frameCurl_eq_of_extDeriv_apply (he := he) (F q.1).isSmoothForm
      (hF q.1 ▸ (F q.1).extDeriv_apply) k q.2).symm

variable [T2Space M] {K : ℝ → ExactField o} {Θ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}
  {Z : ℝ → M → Fin 3 → ℝ} {n : ℂ × ℝ → M} {a b η : ℝ} (h : IsSlidingLine K Θ Z n a b η)
include h

/-- The inverse isotopy is smooth in the time and the point. -/
theorem IsSlidingLine.contMDiff_symm :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × M => (Θ p.1).symm p.2 :=
  fun _ => contMDiffAt_symm_family h.isIsotopy.1 BoundarylessManifold.isInteriorPoint

/-- The moved one-forms are a smooth family. -/
theorem IsSlidingLine.isSmoothFamily_form :
    IsSmoothFunctionFamily fun s => formField (K 0).frame (K s).form := by
  refine contMDiff_pi_space.2 fun k => ?_
  refine (contMDiff_form_mfderiv (Ψ := fun s => (Θ s).symm) h.contMDiff_symm (K 0).isSmoothForm
    (contMDiffOn_univ.1 ((K 0).isFrame.contMDiffOn k))).congr fun q => ?_
  have h1 := pullback_symm_pullback (Θ q.1) (K q.1).form
  rw [h.pullback_form] at h1
  exact congrArg (fun η => η q.2 fun _ => (K 0).frame k q.2) h1.symm

/-- The moved fields are a smooth family. -/
theorem IsSlidingLine.isSmoothFamily_field : IsSmoothFunctionFamily fun s => (K s).field :=
  HeegaardPlug.isSmoothFamily_field h.frame_eq h.isSmoothFamily_form

/-- The velocity of the isotopy is a smooth family. -/
theorem IsSlidingLine.isSmoothFamily_velocity : IsSmoothFunctionFamily Z :=
  (h.contMDiff_velocity.comp (contMDiff_fst.prodMk h.contMDiff_symm)).congr fun q =>
    congrArg (Z q.1) ((Θ q.1).apply_symm_apply q.2).symm

end SeibergWitten.HeegaardPlug
