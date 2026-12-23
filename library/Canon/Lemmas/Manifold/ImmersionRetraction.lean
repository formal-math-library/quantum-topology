/-
Local smooth retractions onto immersed manifolds, and immersed copies of one subset.
-/
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Local retractions of immersions

At every point an immersion of a manifold without boundary has a smooth map, defined near the
image of the point, that reads the chart of the point back.  Hence two immersed embedded manifolds
with the same image differ by a diffeomorphism.

## Main results

* `Manifold.exists_localRetraction`: the map.
* `Manifold.contMDiffAt_of_immersion_comp`: smoothness of maps into an immersed manifold.
* `Manifold.exists_diffeomorph_of_range_eq`: the diffeomorphism.
-/

open Set Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  {S : Type*} [TopologicalSpace S] [ChartedSpace E S]

/-- An immersion has, near the image of each point, a smooth map that reads the chart of the point
back. -/
theorem exists_localRetraction {ι : S → N} (hι : ContMDiff 𝓘(ℝ, E) I ∞ ι) {z : S}
    (hd : Injective (mfderiv 𝓘(ℝ, E) I ι z)) :
    ∃ π : N → E, ContMDiffAt I 𝓘(ℝ, E) ∞ π (ι z) ∧
      ∀ᶠ x in 𝓝 z, π (ι x) = chartAt E z x := by
  set c := chartAt E z z with hc
  set G : E → F := fun u => extChartAt I (ι z) (ι ((chartAt E z).symm u)) with hG
  have hzs : z ∈ (chartAt E z).source := mem_chart_source E z
  have hG' : ContDiffAt ℝ ∞ G c := by
    have h := (contMDiffAt_iff.1 (hι z)).2
    simp only [extChartAt, OpenPartialHomeomorph.extend, modelWithCornersSelf_partialEquiv,
      PartialEquiv.trans_refl, modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ] at h
    exact h
  set A : E →L[ℝ] F := fderiv ℝ G c
  have hA : Injective A := by
    rw [(hι z).mdifferentiableAt (by simp) |>.mfderiv] at hd
    simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend,
      modelWithCornersSelf_partialEquiv, PartialEquiv.trans_refl, modelWithCornersSelf_coe,
      range_id, fderivWithin_univ] at hd
    exact hd
  obtain ⟨B, hB⟩ := (A : E →ₗ[ℝ] F).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hA)
  set B' : F →L[ℝ] E := LinearMap.toContinuousLinearMap B
  have hid : B'.comp A = ContinuousLinearEquiv.refl ℝ E :=
    ContinuousLinearMap.ext fun v => LinearMap.congr_fun hB v
  set g : E → E := fun u => B' (G u) with hg
  have hg' : ContDiffAt ℝ ∞ g c := B'.contDiff.contDiffAt.comp c hG'
  have hfd : HasFDerivAt g ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) c :=
    hid ▸ B'.hasFDerivAt.comp c (hG'.differentiableAt (by simp)).hasFDerivAt
  set ψ := hg'.localInverse hfd (by simp)
  refine ⟨fun y => ψ (B' (extChartAt I (ι z) y)), ?_, ?_⟩
  · have h1 : ContDiffAt ℝ ∞ ψ (g c) := hg'.to_localInverse hfd (by simp)
    have h2 : ContMDiffAt I 𝓘(ℝ, E) ∞ (fun y => B' (extChartAt I (ι z) y)) (ι z) :=
      B'.contMDiff.contMDiffAt.comp _ contMDiffAt_extChartAt
    exact ContMDiffAt.comp_of_eq h1.contMDiffAt h2 (by simp [hg, hG, hc])
  · have hleft : ∀ᶠ u in 𝓝 c, ψ (g u) = u :=
      (hg'.hasStrictFDerivAt' hfd (by simp)).eventually_left_inverse
    filter_upwards [((chartAt E z).continuousAt hzs).eventually hleft,
      (chartAt E z).open_source.mem_nhds hzs] with x hx hxs
    simpa [hg, hG, (chartAt E z).left_inv hxs] using hx

variable {S' : Type*} [TopologicalSpace S'] [ChartedSpace E S']

/-- A map into an immersed manifold with the induced topology is smooth at a point where it is
smooth into the ambient one. -/
theorem contMDiffAt_of_immersion_comp {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {HT : Type*} [TopologicalSpace HT] {J : ModelWithCorners ℝ G HT} {T : Type*}
    [TopologicalSpace T] [ChartedSpace HT T] {κ : S' → N} (hκ : ContMDiff 𝓘(ℝ, E) I ∞ κ)
    (he : IsInducing κ) {f : T → S'} {x : T} (hd : Injective (mfderiv 𝓘(ℝ, E) I κ (f x)))
    (h : ContMDiffAt J I ∞ (κ ∘ f) x) : ContMDiffAt J 𝓘(ℝ, E) ∞ f x := by
  obtain ⟨π, hπ, hπe⟩ := exists_localRetraction hκ hd
  have hf : ContinuousAt f x := he.continuousAt_iff.2 h.continuousAt
  refine contMDiffAt_iff_target.2 ⟨hf, ?_⟩
  refine (ContMDiffAt.comp x hπ h).congr_of_eventuallyEq ?_
  filter_upwards [hf.eventually hπe] with y hy
  simp only [comp_apply, extChartAt, OpenPartialHomeomorph.extend,
    modelWithCornersSelf_partialEquiv, PartialEquiv.trans_refl]
  exact hy.symm

/-- Two immersed embedded manifolds with the same image differ by a diffeomorphism. -/
theorem exists_diffeomorph_of_range_eq {ι : S → N} {ι' : S' → N} (hι : ContMDiff 𝓘(ℝ, E) I ∞ ι)
    (hι' : ContMDiff 𝓘(ℝ, E) I ∞ ι') (he : IsEmbedding ι) (he' : IsEmbedding ι')
    (hd : ∀ z, Injective (mfderiv 𝓘(ℝ, E) I ι z)) (hd' : ∀ z, Injective (mfderiv 𝓘(ℝ, E) I ι' z))
    (hr : range ι = range ι') :
    ∃ e : S ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ S', ∀ x, ι' (e x) = ι x := by
  set e : S ≃ₜ S' := he.toHomeomorph.trans ((Homeomorph.setCongr hr).trans he'.toHomeomorph.symm)
  have hspec : ∀ x, ι' (e x) = ι x := fun x =>
    congrArg Subtype.val (he'.toHomeomorph.apply_symm_apply
      (Homeomorph.setCongr hr (he.toHomeomorph x)))
  have hsymm : ∀ y, ι (e.symm y) = ι' y := fun y => by rw [← hspec, e.apply_symm_apply]
  refine ⟨⟨e.toEquiv, fun x => contMDiffAt_of_immersion_comp hι' he'.isInducing (hd' _) ?_,
    fun y => contMDiffAt_of_immersion_comp hι he.isInducing (hd _) ?_⟩, hspec⟩
  · exact (hι x).congr_of_eventuallyEq (Filter.Eventually.of_forall hspec)
  · exact (hι' y).congr_of_eventuallyEq (Filter.Eventually.of_forall hsymm)

end Manifold
