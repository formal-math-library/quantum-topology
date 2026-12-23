/-
The canonical one-form of the cotangent bundle.
-/
import Canon.Geometry.Manifold.CotangentBundle
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# The canonical one-form of the cotangent bundle

At a covector `p` the canonical one-form is `p` applied to the derivative of the projection.  It is
smooth, and its pull-back along a one-form is this one-form.

## Main definition

* `Manifold.canonicalForm I p`: the canonical one-form at `p`.

## Main results

* `Manifold.contMDiff_canonicalForm`: the canonical form is smooth.
* `Manifold.canonicalForm_mfderiv_section`: the pull-back along a one-form.
-/

open Bundle Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The canonical one-form of the cotangent bundle: at a covector `p` it is `p` applied to the
derivative of the projection. -/
def canonicalForm (p : CotangentBundle I M) :
    TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) p →L[ℝ] ℝ :=
  (p.2 : TangentSpace I p.proj →L[ℝ] ℝ).comp
    (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I (fun r : CotangentBundle I M => r.proj) p)

/-- **The canonical form is smooth.** -/
theorem contMDiff_canonicalForm :
    ContMDiff (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
      ((I.prod 𝓘(ℝ, E →L[ℝ] ℝ)).prod 𝓘(ℝ, (E × (E →L[ℝ] ℝ)) →L[ℝ] ℝ)) ∞
      fun p => (⟨p, canonicalForm I p⟩ :
        CotangentBundle (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (CotangentBundle I M)) := by
  intro p₀
  refine (contMDiffAt_hom_bundle _).2 ⟨contMDiffAt_id, ?_⟩
  have h1 := ((contMDiffAt_hom_bundle (F₁ := E) (E₁ := (TangentSpace I : M → Type _)) (F₂ := ℝ)
    (E₂ := Bundle.Trivial M ℝ) (IM := I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (IB := I) (n := ∞)
    (x₀ := p₀) (id : CotangentBundle I M → CotangentBundle I M)).1 contMDiffAt_id).2
  have hπ : ContMDiffAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I ∞
    (fun r : CotangentBundle I M => r.proj) p₀ := Bundle.contMDiffAt_proj _
  have h2 := hπ.mfderiv_const (m := ∞) le_rfl
  refine (h1.clm_comp h2).congr_of_eventuallyEq ?_
  filter_upwards [hπ.continuousAt
    ((trivializationAt E (TangentSpace I) p₀.proj).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt' p₀.proj))] with p hp
  refine ContinuousLinearMap.ext fun w => ?_
  have key (v : TangentSpace I p.proj) :
      (trivializationAt E (TangentSpace I) p₀.proj).symmL ℝ p.proj
        ((trivializationAt E (TangentSpace I) p₀.proj).continuousLinearMapAt ℝ p.proj v) = v :=
    Trivialization.symmL_continuousLinearMapAt _ hp v
  simp only [inTangentCoordinates, ContinuousLinearMap.inCoordinates,
    ContinuousLinearMap.comp_apply, id_eq, key, Trivial.fiberBundle_trivializationAt',
    Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_apply]
  rfl

/-- The canonical form along a map into the cotangent bundle is the covector applied to the
derivative of the base point. -/
theorem canonicalForm_mfderiv {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
    [ChartedSpace H' N] {f : N → CotangentBundle I M} {z : N}
    (h : MDifferentiableAt J (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) f z) (w : TangentSpace J z) :
    canonicalForm I (f z) (mfderiv J (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) f z w) =
      (f z).2 (mfderiv J I (fun y => (f y).proj) z w) := by
  have hπ : MDifferentiableAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I
      (fun r : CotangentBundle I M => r.proj) (f z) :=
    (Bundle.contMDiffAt_proj _ (n := ∞)).mdifferentiableAt (by simp)
  exact (congrArg (fun L : TangentSpace J z →L[ℝ] TangentSpace I (f z).proj => (f z).2 (L w))
    (mfderiv_comp z hπ h)).symm

/-- **The pull-back of the canonical form along a one-form** is this one-form. -/
theorem canonicalForm_mfderiv_section {η : ∀ x : M, TangentSpace I x →L[ℝ] ℝ} {x : M}
    (h : MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
      (fun y => (⟨y, η y⟩ : CotangentBundle I M)) x) (v : TangentSpace I x) :
    canonicalForm I ⟨x, η x⟩ (mfderiv I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
      (fun y => (⟨y, η y⟩ : CotangentBundle I M)) x v) = η x v :=
  (canonicalForm_mfderiv I h v).trans (congrArg (η x) (DFunLike.congr_fun mfderiv_id v))

end Manifold

end
