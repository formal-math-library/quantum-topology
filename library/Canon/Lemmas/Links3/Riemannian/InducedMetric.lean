/-
The inner product induced on the tangent spaces by a smooth map to a Euclidean space.
-/
import Canon.Lemmas.Manifold.BilinearFormSection
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# The first fundamental form of a smooth map

A smooth map from a manifold to an inner product space gives a smooth family of bilinear forms on
the tangent spaces, the inner products of the images of tangent vectors.
-/

open Bundle Set
open scoped Manifold ContDiff RealInnerProductSpace Topology

set_option maxSynthPendingDepth 3

namespace Published3.Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

set_option synthInstance.maxHeartbeats 200000 in
set_option backward.isDefEq.respectTransparency false in
/-- The inner products of the images of tangent vectors by the derivative of a smooth map to an
inner product space form a smooth section of the bundle of bilinear forms. -/
theorem contMDiff_of_eq_inner_mvfderiv {f : M → V} (hf : ContMDiff I 𝓘(ℝ, V) ∞ f)
    {Q : M → E →L[ℝ] E →L[ℝ] ℝ}
    (hQ : ∀ x (v w : TangentSpace I x), Q x v w = ⟪mvfderiv I f x v, mvfderiv I f x w⟫) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞ fun x : M =>
      TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) x
        (Q x :) := by
  intro x₀
  rw [contMDiffAt_section]
  set e := trivializationAt E (TangentSpace I (M := M)) x₀ with he
  let B : V →L[ℝ] V →L[ℝ] ℝ := innerSL ℝ
  let A : M → (E →L[ℝ] V) := inTangentCoordinates I 𝓘(ℝ, V) id f (mfderiv I 𝓘(ℝ, V) f) x₀
  have hA : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] V) ∞ A x₀ := hf.contMDiffAt.mfderiv_const le_rfl
  have hF : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞ (fun x => B.bilinearComp (A x) (A x)) x₀ := by
    have hflip : ContDiff ℝ ∞ (fun C : E →L[ℝ] V →L[ℝ] ℝ => C.flip) := by
      show ContDiff ℝ ∞ ⇑(ContinuousLinearMap.flipₗᵢ ℝ E V ℝ)
      exact LinearIsometryEquiv.contDiff _
    have hflip' : ContDiff ℝ ∞ (fun C : E →L[ℝ] E →L[ℝ] ℝ => C.flip) := by
      show ContDiff ℝ ∞ ⇑(ContinuousLinearMap.flipₗᵢ ℝ E E ℝ)
      exact LinearIsometryEquiv.contDiff _
    exact hflip'.contMDiff.contMDiffAt.comp x₀
      ((hflip.contMDiff.contMDiffAt.comp x₀
        ((contMDiffAt_const (c := B)).clm_comp hA)).clm_comp hA)
  refine hF.congr_of_eventuallyEq ?_
  filter_upwards [(chartAt H x₀).open_source.mem_nhds (mem_chart_source H x₀)] with x hx
  ext v w
  have key : ∀ z : E, A x z = mvfderiv I f x (e.symmL ℝ x z) := fun z => by
    simp [A, inTangentCoordinates, ContinuousLinearMap.inCoordinates, ← he, mvfderiv]
    rfl
  simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
    Trivialization.linearMapAt_apply, TangentSpace, hx, ← he, key, B]
  exact hQ x _ _

end Published3.Riemannian
