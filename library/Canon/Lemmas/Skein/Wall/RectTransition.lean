/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Analysis.LeftInverseWithin
import Canon.Lemmas.Skein.BandTransition
import Canon.Lemmas.Skein.HelixBand

/-!
# The transition between two parametrisations of a rectangle

Two maps `f`, `f'` of the rectangle `[0, 1] × [-1, 1]` (`Skein.bandRect`) into a manifold, smooth
on the closed rectangle, the second one injective with injective differential, such that the
image of the first lies in the image of the second, are related by the *transition*
`Skein.rectTransition f' f`, a map of the rectangle to itself with `f' ∘ θ = f`.  The maps are
smooth only *on* the closed rectangle, and the rectangle may meet the boundary of the manifold,
so the transition is studied with the inverse function theorem within a convex set
(`exists_contDiffOn_leftInverse`).

## Main results

* `Skein.continuousOn_rectTransition`, `Skein.contDiffOn_rectTransition`: the transition is
  continuous and smooth on the closed rectangle.
* `Skein.injective_fderivWithin_rectTransition`: its derivative along the rectangle is injective
  where the differential of `f` is.
* `Skein.rectTransition_mem_interior`: interior points of the rectangle go to interior points.
-/

open Set Filter Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-! ### Maps of a set into a manifold, read in a chart -/

section Chart

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- Read in a chart of the target, a map from a normed space which is smooth on a set is smooth
on the part of the set sent into the domain of the chart. -/
theorem contDiffOn_extChartAt_comp_of_contMDiffOn [IsManifold I ∞ M] {f : E' → M} {s : Set E'}
    (hf : ContMDiffOn 𝓘(ℝ, E') I ∞ f s) (y : M) :
    ContDiffOn ℝ ∞ (extChartAt I y ∘ f) (s ∩ f ⁻¹' (extChartAt I y).source) := by
  rw [← contMDiffOn_iff_contDiffOn]
  have h1 : ContMDiffOn I 𝓘(ℝ, E) ∞ (extChartAt I y) (chartAt H y).source :=
    contMDiffOn_extChartAt
  rw [extChartAt_source]
  exact h1.comp (hf.mono inter_subset_left) fun x hx => hx.2

/-- If the differential within a set of a map from a normed space into a manifold is injective
at a point, so is the derivative within the set of the map read in a chart of the target. -/
theorem injective_fderivWithin_extChartAt_comp [IsManifold I ∞ M] {f : E' → M} {s : Set E'}
    {p : E'} (hs : UniqueDiffWithinAt ℝ s p)
    (hf : MDifferentiableWithinAt 𝓘(ℝ, E') I f s p) (y : M)
    (hp : f p ∈ (extChartAt I y).source)
    (hinj : Function.Injective (mfderivWithin 𝓘(ℝ, E') I f s p)) :
    Function.Injective (fderivWithin ℝ (extChartAt I y ∘ f) s p) := by
  have hcd : MDifferentiableAt I 𝓘(ℝ, E) (extChartAt I y) (f p) :=
    mdifferentiableAt_extChartAt (by rwa [extChartAt_source] at hp)
  have hcomp := mfderiv_comp_mfderivWithin p hcd hf
    (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 hs)
  rw [mfderivWithin_eq_fderivWithin] at hcomp
  rw [hcomp]
  exact (isInvertible_mfderiv_extChartAt (I := I) hp).injective.comp hinj

end Chart

/-! ### The rectangle -/

/-- The interior of the rectangle. -/
theorem interior_bandRect : interior bandRect = Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 := by
  rw [bandRect, interior_prod_eq, interior_Icc, interior_Icc]

/-- The rectangle has nonempty interior. -/
theorem nonempty_interior_bandRect : (interior bandRect).Nonempty := by
  rw [interior_bandRect]
  exact ⟨(1 / 2, 0), ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩

/-! ### The transition -/

/-- The transition from the map `f` of the rectangle to the map `f'`: the point `θ p` of the
rectangle with `f' (θ p) = f p`, if there is one. -/
def rectTransition (f' f : ℝ × ℝ → M) (p : ℝ × ℝ) : ℝ × ℝ :=
  Function.invFunOn f' bandRect (f p)

section Transition

variable {f f' : ℝ × ℝ → M}

omit [TopologicalSpace M] [ChartedSpace H M] in
/-- The transition maps the rectangle into the rectangle. -/
theorem rectTransition_mem (himg : f '' bandRect ⊆ f' '' bandRect) {p : ℝ × ℝ}
    (hp : p ∈ bandRect) : rectTransition f' f p ∈ bandRect :=
  Function.invFunOn_mem (himg (mem_image_of_mem f hp))

omit [TopologicalSpace M] [ChartedSpace H M] in
/-- The second map after the transition is the first map. -/
theorem apply_rectTransition (himg : f '' bandRect ⊆ f' '' bandRect) {p : ℝ × ℝ}
    (hp : p ∈ bandRect) : f' (rectTransition f' f p) = f p :=
  Function.invFunOn_eq (himg (mem_image_of_mem f hp))

omit [TopologicalSpace M] [ChartedSpace H M] in
/-- The transition is determined by the two maps. -/
theorem rectTransition_eq (hinj' : InjOn f' bandRect) {p q : ℝ × ℝ} (hq : q ∈ bandRect)
    (h : f' q = f p) : rectTransition f' f p = q := by
  have h1 : f p ∈ f' '' bandRect := ⟨q, hq, h⟩
  exact hinj' (Function.invFunOn_mem h1) hq ((Function.invFunOn_eq h1).trans h.symm)

omit [TopologicalSpace M] [ChartedSpace H M] in
/-- The two transitions between two injective maps with the same image are inverse to each
other. -/
theorem rectTransition_rectTransition (hinj : InjOn f bandRect)
    (himg : f '' bandRect ⊆ f' '' bandRect) {p : ℝ × ℝ} (hp : p ∈ bandRect) :
    rectTransition f f' (rectTransition f' f p) = p :=
  rectTransition_eq hinj hp (apply_rectTransition himg hp).symm

/-- The transition is continuous on the rectangle. -/
theorem continuousOn_rectTransition [T2Space M] (hf : ContinuousOn f bandRect)
    (hf' : ContinuousOn f' bandRect) (hinj' : InjOn f' bandRect)
    (himg : f '' bandRect ⊆ f' '' bandRect) : ContinuousOn (rectTransition f' f) bandRect := by
  have hcpt : IsCompact bandRect := isCompact_Icc.prod isCompact_Icc
  rw [continuousOn_iff_isClosed]
  intro C hC
  have hcl : IsClosed (f' '' (C ∩ bandRect)) :=
    ((hcpt.inter_left hC).image_of_continuousOn
      (hf'.mono inter_subset_right)).isClosed
  refine ⟨bandRect ∩ f ⁻¹' (f' '' (C ∩ bandRect)),
    hf.preimage_isClosed_of_isClosed hcpt.isClosed hcl, ?_⟩
  ext p
  constructor
  · rintro ⟨hpC, hp⟩
    exact ⟨⟨hp, _, ⟨hpC, rectTransition_mem himg hp⟩, apply_rectTransition himg hp⟩, hp⟩
  · rintro ⟨⟨hp, q, ⟨hqC, hq⟩, hqp⟩, -⟩
    refine ⟨?_, hp⟩
    show rectTransition f' f p ∈ C
    rw [rectTransition_eq hinj' hq hqp]
    exact hqC

variable [IsManifold I ∞ M]

/-- **The transition is smooth on the closed rectangle.** -/
theorem contDiffOn_rectTransition [T2Space M]
    (hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ f bandRect)
    (hf' : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ f' bandRect) (hinj' : InjOn f' bandRect)
    (himg : f '' bandRect ⊆ f' '' bandRect)
    (hd' : ∀ p ∈ bandRect,
      Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I f' bandRect p)) :
    ContDiffOn ℝ ∞ (rectTransition f' f) bandRect := by
  intro p₀ hp₀
  set θ := rectTransition f' f with hθ
  obtain ⟨p₀', hp₀'def⟩ : ∃ p₀', θ p₀ = p₀' := ⟨_, rfl⟩
  have hp₀' : p₀' ∈ bandRect := hp₀'def ▸ rectTransition_mem himg hp₀
  have h0 : f' p₀' = f p₀ := hp₀'def ▸ apply_rectTransition himg hp₀
  set φ := extChartAt I (f' p₀') with hφ
  have hsrc' : f' p₀' ∈ φ.source := mem_extChartAt_source (I := I) (f' p₀')
  have hsrc : f p₀ ∈ φ.source := h0 ▸ hsrc'
  have hc' : ContDiffOn ℝ ∞ (φ ∘ f') (bandRect ∩ f' ⁻¹' φ.source) :=
    contDiffOn_extChartAt_comp_of_contMDiffOn hf' _
  have hc : ContDiffOn ℝ ∞ (φ ∘ f) (bandRect ∩ f ⁻¹' φ.source) :=
    contDiffOn_extChartAt_comp_of_contMDiffOn hf _
  -- a small part of the rectangle around `p₀'` is sent into the chart
  obtain ⟨r₀, hr₀, hr₀s⟩ : ∃ r₀ > 0, bandRect ∩ closedBall p₀' r₀ ⊆ f' ⁻¹' φ.source := by
    have h1 : f' ⁻¹' φ.source ∈ 𝓝[bandRect] p₀' :=
      (hf'.continuousOn p₀' hp₀').preimage_mem_nhdsWithin
        (extChartAt_source_mem_nhds (I := I) (f' p₀'))
    obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhdsWithin_iff.1 h1
    refine ⟨ε / 2, by positivity, fun q hq => hεs ⟨?_, hq.1⟩⟩
    exact lt_of_le_of_lt (mem_closedBall.1 hq.2) (by linarith)
  set K : Set (ℝ × ℝ) := bandRect ∩ closedBall p₀' r₀ with hK
  have hKc : Convex ℝ K := convex_bandRect.inter (convex_closedBall p₀' r₀)
  have hKi : (interior K).Nonempty :=
    convex_bandRect.nonempty_interior_inter_closedBall nonempty_interior_bandRect hp₀' hr₀
  have hp₀'K : p₀' ∈ K := ⟨hp₀', mem_closedBall_self hr₀.le⟩
  have hKu : UniqueDiffOn ℝ K := uniqueDiffOn_convex hKc hKi
  have hc'K : ContDiffOn ℝ ∞ (φ ∘ f') K := hc'.mono fun q hq => ⟨hq.1, hr₀s hq⟩
  -- a linear left inverse of the derivative at `p₀'`
  have hD : Function.Injective (fderivWithin ℝ (φ ∘ f') K p₀') := by
    rw [hK, fderivWithin_inter (closedBall_mem_nhds p₀' hr₀)]
    exact injective_fderivWithin_extChartAt_comp (uniqueDiffOn_bandRect p₀' hp₀')
      ((hf' p₀' hp₀').mdifferentiableWithinAt (by simp)) _ hsrc' (hd' p₀' hp₀')
  obtain ⟨L, hL⟩ := exists_continuousLinearMap_leftInverse _ hD
  set g' : ℝ × ℝ → ℝ × ℝ := fun q => L (φ (f' q)) with hg'
  have hg's : ContDiffOn ℝ ∞ g' K := L.contDiff.comp_contDiffOn hc'K
  have hg'inj : Function.Injective (fderivWithin ℝ g' K p₀') := by
    have h1 : HasFDerivWithinAt g' (L.comp (fderivWithin ℝ (φ ∘ f') K p₀')) K p₀' :=
      L.hasFDerivAt.comp_hasFDerivWithinAt p₀'
        ((hc'K.differentiableOn (by simp)) p₀' hp₀'K).hasFDerivWithinAt
    rw [h1.fderivWithin (hKu p₀' hp₀'K)]
    intro v w hvw
    have h2 := congrArg id hvw
    simp only [ContinuousLinearMap.comp_apply, hL, id] at h2
    exact h2
  obtain ⟨r, hr, h, hleft, hsm⟩ := exists_contDiffOn_leftInverse hKc hKi hg's hp₀'K hg'inj
  -- near `p₀` the transition is the left inverse after the first map read in the chart
  have hθc : ContinuousOn θ bandRect :=
    continuousOn_rectTransition hf.continuousOn hf'.continuousOn hinj' himg
  have hev : ∀ᶠ p in 𝓝[bandRect] p₀, θ p ∈ K ∩ closedBall p₀' r ∧ f p ∈ φ.source := by
    have h1 : ball p₀' (min r₀ r) ∈ 𝓝 (θ p₀) := by
      rw [hp₀'def]
      exact ball_mem_nhds p₀' (lt_min hr₀ hr)
    have h2 : ∀ᶠ p in 𝓝[bandRect] p₀, θ p ∈ ball p₀' (min r₀ r) := hθc p₀ hp₀ h1
    have h3 : ∀ᶠ p in 𝓝[bandRect] p₀, f p ∈ φ.source :=
      (hf.continuousOn p₀ hp₀) ((isOpen_extChartAt_source (I := I) (f' p₀')).mem_nhds hsrc)
    filter_upwards [h2, h3, self_mem_nhdsWithin] with p hp hp3 hpR
    have h4 : dist (θ p) p₀' < min r₀ r := hp
    exact ⟨⟨⟨rectTransition_mem himg hpR, mem_closedBall.2 (h4.le.trans (min_le_left _ _))⟩,
      mem_closedBall.2 (h4.le.trans (min_le_right _ _))⟩, hp3⟩
  obtain ⟨N, hN, hp₀N, hNsub⟩ := mem_nhdsWithin.1 hev
  have hinner : ContDiffWithinAt ℝ ∞ (fun p => L (φ (f p))) (N ∩ bandRect) p₀ := by
    have h1 : ContDiffWithinAt ℝ ∞ (φ ∘ f) (N ∩ bandRect) p₀ :=
      ((hc p₀ ⟨hp₀, hsrc⟩).mono fun p hp => ⟨hp.2, (hNsub hp).2⟩)
    exact L.contDiff.contDiffAt.comp_contDiffWithinAt p₀ h1
  have hmaps : MapsTo (fun p => L (φ (f p))) (N ∩ bandRect) (g' '' (K ∩ closedBall p₀' r)) := by
    intro p hp
    refine ⟨θ p, (hNsub hp).1, ?_⟩
    show L (φ (f' (θ p))) = L (φ (f p))
    rw [hθ, apply_rectTransition himg hp.2]
  have hval : L (φ (f p₀)) = g' p₀' := by
    show L (φ (f p₀)) = L (φ (f' p₀'))
    rw [h0]
  have houter : ContDiffWithinAt ℝ ∞ h (g' '' (K ∩ closedBall p₀' r)) (L (φ (f p₀))) := by
    rw [hval]
    exact hsm _ (mem_image_of_mem g' ⟨hp₀'K, mem_closedBall_self hr.le⟩)
  have hcomp : ContDiffWithinAt ℝ ∞ (fun p => h (L (φ (f p)))) (N ∩ bandRect) p₀ :=
    houter.comp p₀ hinner hmaps
  have hcongr : ∀ p ∈ N ∩ bandRect, θ p = h (L (φ (f p))) := by
    intro p hp
    have h1 := hleft (θ p) (hNsub hp).1
    rw [← h1]
    show h (L (φ (f' (θ p)))) = h (L (φ (f p)))
    rw [hθ, apply_rectTransition himg hp.2]
  have h5 : ContDiffWithinAt ℝ ∞ θ (N ∩ bandRect) p₀ :=
    hcomp.congr hcongr (hcongr p₀ ⟨hp₀N, hp₀⟩)
  rw [inter_comm] at h5
  exact (contDiffWithinAt_inter (hN.mem_nhds hp₀N)).1 h5

/-- **The derivative of the transition is injective** at the points of the rectangle where the
differential of the first map is. -/
theorem injective_fderivWithin_rectTransition [T2Space M]
    (hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ f bandRect)
    (hf' : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ f' bandRect) (hinj' : InjOn f' bandRect)
    (himg : f '' bandRect ⊆ f' '' bandRect)
    (hd' : ∀ p ∈ bandRect,
      Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I f' bandRect p))
    {p : ℝ × ℝ} (hp : p ∈ bandRect)
    (hd : Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I f bandRect p)) :
    Function.Injective (fderivWithin ℝ (rectTransition f' f) bandRect p) := by
  set θ := rectTransition f' f with hθ
  have hθs : ContDiffOn ℝ ∞ θ bandRect := contDiffOn_rectTransition hf hf' hinj' himg hd'
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) bandRect p :=
    uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_bandRect p hp)
  have hθd : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) θ bandRect p :=
    ((hθs p hp).differentiableWithinAt (by simp)).mdifferentiableWithinAt
  have hf'd : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) I f' bandRect (θ p) :=
    (hf' (θ p) (rectTransition_mem himg hp)).mdifferentiableWithinAt (by simp)
  have hcomp := mfderivWithin_comp p hf'd hθd
    (fun q hq => rectTransition_mem himg hq) hu
  have hcongr : mfderivWithin 𝓘(ℝ, ℝ × ℝ) I (f' ∘ θ) bandRect p =
      mfderivWithin 𝓘(ℝ, ℝ × ℝ) I f bandRect p :=
    mfderivWithin_congr_of_mem (fun q hq => apply_rectTransition himg hq) hp
  rw [hcongr, mfderivWithin_eq_fderivWithin] at hcomp
  rw [hcomp] at hd
  exact Function.Injective.of_comp hd

/-- **Interior points go to interior points.**  The transition maps an interior point of the
rectangle at which the differential of the first map is injective to an interior point. -/
theorem rectTransition_mem_interior [T2Space M]
    (hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ f bandRect)
    (hf' : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ f' bandRect) (hinj' : InjOn f' bandRect)
    (himg : f '' bandRect ⊆ f' '' bandRect)
    (hd' : ∀ p ∈ bandRect,
      Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I f' bandRect p))
    {p : ℝ × ℝ} (hp : p ∈ interior bandRect)
    (hd : Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I f bandRect p)) :
    rectTransition f' f p ∈ interior bandRect := by
  set θ := rectTransition f' f with hθ
  have hpR : p ∈ bandRect := interior_subset hp
  have hnhds : bandRect ∈ 𝓝 p := mem_interior_iff_mem_nhds.1 hp
  have hθs : ContDiffAt ℝ ∞ θ p :=
    (contDiffOn_rectTransition hf hf' hinj' himg hd' p hpR).contDiffAt hnhds
  have hinj : Function.Injective (fderiv ℝ θ p) := by
    rw [← fderivWithin_of_mem_nhds hnhds]
    exact injective_fderivWithin_rectTransition hf hf' hinj' himg hd' hpR hd
  obtain ⟨A, hA⟩ := exists_continuousLinearEquiv_of_injective _ hinj
  have hder : HasFDerivAt θ (A : ℝ × ℝ →L[ℝ] ℝ × ℝ) p := by
    rw [hA]
    exact (hθs.differentiableAt (by simp)).hasFDerivAt
  have hmap := (hθs.hasStrictFDerivAt' hder (by simp)).map_nhds_eq_of_equiv
  rw [mem_interior_iff_mem_nhds, ← hmap, Filter.mem_map]
  exact Filter.mem_of_superset hnhds fun q hq => rectTransition_mem himg hq

end Transition

end Skein
