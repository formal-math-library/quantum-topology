import Canon.Lemmas.Analysis.Seeley.Rectangle
import Canon.Lemmas.Skein.Relative.SubBand
import Canon.Lemmas.Skein.Wall.RectTransition

/-!
# The transition germ between two rectangles with a common end

Let `G` and `G'` be two smooth embeddings of the rectangle `[0, 1] × [-1, 1]` into a manifold,
smooth on the closed rectangle, which meet a set `B` (for a rectangle of a relative framed link:
the boundary of the region) exactly in their two end edges.  If they agree along the end edge
`s = 0` and have the same image near it, the second is the first after a change of parameters
near that edge: `G ∘ Θ = G'` for `s ≤ η₁`, where `Θ` is a smooth map of the plane which fixes
the end edge, maps the two side edges into the side lines and has invertible derivative along
the end edge (`Skein.exists_transition_germ`).  This is the input of the isotopy of the
rectangle `Skein.RelKauffmanCylinder.exists_rect_isotopy`.

The map `Θ` is the transition `Skein.rectTransition` from the second rectangle, rescaled so that
the strip of depth `η₁` becomes the whole rectangle, to the first; it is smooth on the closed
rectangle and is extended to the plane by Seeley's theorem.  The side edges go to the side
lines because no point of a side edge lies over an interior point of the other rectangle
(`Skein.mem_interior_bandRect_of_apply_eq`), nor over an end, and the side edge is connected.

## Main results

* `Skein.mem_interior_bandRect_of_apply_eq`: a point of one rectangle which lies over an
  interior point of another is an interior point.
* `Skein.exists_transition_germ_of_notMem`: the transition germ of a rectangle whose far end may
  lie anywhere into a rectangle with both ends in `B`.
* `Skein.exists_transition_germ`: the transition germ.
-/

open Set Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The rescaling of the first variable of the plane by a nonzero factor has injective
derivative. -/
theorem injective_fderiv_mul_fst {c : ℝ} (hc : c ≠ 0) (p : ℝ × ℝ) :
    Injective (fderiv ℝ (fun q : ℝ × ℝ => (c * q.1, q.2)) p) := by
  have h0 : HasFDerivAt (Prod.fst : ℝ × ℝ → ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    hasFDerivAt_fst
  have h1 : HasFDerivAt (Prod.snd : ℝ × ℝ → ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    hasFDerivAt_snd
  have h : HasFDerivAt (fun q : ℝ × ℝ => (c * q.1, q.2))
      ((c • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
    (h0.const_mul c).prodMk h1
  rw [h.fderiv]
  intro v w hvw
  have h2 := congrArg Prod.fst hvw
  have h3 := congrArg Prod.snd hvw
  simp only [ContinuousLinearMap.prod_apply, smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul] at h2 h3
  exact Prod.ext (mul_left_cancel₀ hc h2) h3

variable [T2Space M] [IsManifold I ∞ M]

/-- **Interior points lie over interior points.**  Let `f` and `G` be two smooth immersions of
the rectangle into a manifold, `f` injective, and let `U` be an open set in which the image of
`G` lies in the image of `f`.  If an interior point `q` of the rectangle and a point `p` of the
rectangle have the same image `G q = f p` in `U`, then `p` is an interior point. -/
theorem mem_interior_bandRect_of_apply_eq {f G : ℝ × ℝ → M} {U : Set M} (hU : IsOpen U)
    (hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ f bandRect) (hfi : InjOn f bandRect)
    (hfd : ∀ p ∈ bandRect, Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I f bandRect p))
    (hG : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ G bandRect)
    (hGd : ∀ p ∈ bandRect, Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I G bandRect p))
    (hsub : G '' bandRect ∩ U ⊆ f '' bandRect) {p q : ℝ × ℝ} (hp : p ∈ bandRect)
    (hq : q ∈ interior bandRect) (hpq : G q = f p) (hpU : f p ∈ U) :
    p ∈ interior bandRect := by
  have hqR : q ∈ bandRect := interior_subset hq
  -- a small square around `q` which `G` sends into `U`
  obtain ⟨r, hr, hrs⟩ : ∃ r > 0, Metric.closedBall q r ⊆ bandRect ∩ G ⁻¹' U := by
    have h1 : bandRect ∩ G ⁻¹' U ∈ 𝓝 q := by
      have h2 : G ⁻¹' U ∈ 𝓝[bandRect] q :=
        (hG.continuousOn q hqR).preimage_mem_nhdsWithin (hU.mem_nhds (hpq ▸ hpU))
      rw [nhdsWithin_eq_nhds.2 (mem_interior_iff_mem_nhds.1 hq)] at h2
      exact Filter.inter_mem (mem_interior_iff_mem_nhds.1 hq) h2
    exact Metric.nhds_basis_closedBall.mem_iff.1 h1
  -- the rectangle, rescaled onto the square
  obtain ⟨c, hc⟩ : ∃ c : ℝ × ℝ, c = (q.1 - r / 2, q.2) := ⟨_, rfl⟩
  have hαs : ContDiff ℝ ∞ (fun z : ℝ × ℝ => c + r • z) :=
    contDiff_const.add (contDiff_id.const_smul r)
  have hαmem : ∀ z ∈ bandRect, c + r • z ∈ Metric.closedBall q r := by
    intro z hz
    rw [Metric.mem_closedBall, Prod.dist_eq, hc]
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      Real.dist_eq]
    refine max_le ?_ ?_
    · rw [abs_le]
      constructor <;> nlinarith [hz.1.1, hz.1.2]
    · rw [abs_le]
      constructor <;> nlinarith [hz.2.1, hz.2.2]
  have hαR : MapsTo (fun z : ℝ × ℝ => c + r • z) bandRect bandRect := fun z hz =>
    (hrs (hαmem z hz)).1
  have hα0 : c + r • ((1 / 2 : ℝ), (0 : ℝ)) = q := by
    rw [hc]
    exact Prod.ext (by simp; ring) (by simp)
  have hgs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (G ∘ fun z : ℝ × ℝ => c + r • z) bandRect :=
    hG.comp hαs.contMDiff.contMDiffOn hαR
  have himg : (G ∘ fun z : ℝ × ℝ => c + r • z) '' bandRect ⊆ f '' bandRect := by
    rintro _ ⟨z, hz, rfl⟩
    exact hsub ⟨⟨_, hαR hz, rfl⟩, (hrs (hαmem z hz)).2⟩
  have hc₀ : ((1 / 2 : ℝ), (0 : ℝ)) ∈ interior bandRect := by
    rw [interior_bandRect]
    exact ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
  have hgd : Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I (G ∘ fun z : ℝ × ℝ => c + r • z) bandRect
      ((1 / 2 : ℝ), (0 : ℝ))) := by
    have hder : HasFDerivAt (fun z : ℝ × ℝ => c + r • z) (r • ContinuousLinearMap.id ℝ (ℝ × ℝ))
        ((1 / 2 : ℝ), (0 : ℝ)) := ((hasFDerivAt_id _).const_smul r).const_add c
    refine KRel.injective_mfderivWithin_comp_of_within hG uniqueDiffOn_bandRect hαR
      (interior_subset hc₀) hder.differentiableAt.differentiableWithinAt ?_ ?_
    · rw [hder.differentiableAt.fderivWithin (uniqueDiffOn_bandRect _ (interior_subset hc₀)),
        hder.fderiv]
      intro v w hvw
      simpa [hr.ne'] using hvw
    · rw [hα0]
      exact hGd q hqR
  have h1 := rectTransition_mem_interior hgs hf hfi himg hfd hc₀ hgd
  have h2 : rectTransition f (G ∘ fun z : ℝ × ℝ => c + r • z) ((1 / 2 : ℝ), (0 : ℝ)) = p :=
    rectTransition_eq hfi hp (by rw [Function.comp_apply, hα0, hpq])
  rwa [h2] at h1

/-- **The transition germ, of a rectangle into another one.**  Let `G` and `G'` be two smooth
injective immersions of the rectangle `[0, 1] × [-1, 1]` into a manifold which agree along the end
edge `s = 0` and have the same image in an open set `U` containing that edge.  Let `G` meet a set
`B` exactly in its two ends and let `G'` avoid `B` at the positive depths up to `1 / 2`; the far
end of `G'` may lie anywhere.  Then near the end edge they differ by a smooth map `Θ` of the
plane, `G ∘ Θ = G'`, which fixes the end edge, maps the two side edges into the side lines, maps a
strip along the end edge into the rectangle and has injective derivative along the end edge. -/
theorem exists_transition_germ_of_notMem {G G' : ℝ × ℝ → M} {B : Set M}
    (hG : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ G bandRect)
    (hG' : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ G' bandRect)
    (hGi : InjOn G bandRect) (hGi' : InjOn G' bandRect)
    (hGd : ∀ p ∈ bandRect, Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I G bandRect p))
    (hGd' : ∀ p ∈ bandRect, Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I G' bandRect p))
    (hGB : ∀ p ∈ bandRect, G p ∈ B ↔ p.1 = 0 ∨ p.1 = 1)
    (hGB' : ∀ p ∈ bandRect, 0 < p.1 → p.1 ≤ 1 / 2 → G' p ∉ B)
    (h0 : ∀ t ∈ Icc (-1 : ℝ) 1, G (0, t) = G' (0, t)) {U : Set M} (hU : IsOpen U)
    (hU0 : ∀ t ∈ Icc (-1 : ℝ) 1, G (0, t) ∈ U)
    (hGU : G '' bandRect ∩ U = G' '' bandRect ∩ U) :
    ∃ (η₁ : ℝ) (Θ : ℝ × ℝ → ℝ × ℝ), 0 < η₁ ∧ ContDiff ℝ ∞ Θ ∧
      (∀ t ∈ Icc (-1 : ℝ) 1, Θ (0, t) = (0, t)) ∧
      (∀ s ∈ Icc (0 : ℝ) η₁, (Θ (s, 1)).2 = 1) ∧
      (∀ s ∈ Icc (0 : ℝ) η₁, (Θ (s, -1)).2 = -1) ∧
      (∀ t ∈ Icc (-1 : ℝ) 1, Injective (fderiv ℝ Θ (0, t))) ∧
      ∀ s ∈ Icc (0 : ℝ) η₁, ∀ t ∈ Icc (-1 : ℝ) 1,
        Θ (s, t) ∈ bandRect ∧ G (Θ (s, t)) = G' (s, t) := by
  have hcpt : IsCompact bandRect := isCompact_Icc.prod isCompact_Icc
  -- a depth to which the second rectangle stays in `U`
  obtain ⟨η₁, hη₁, hη₁1, hη₁U⟩ : ∃ η₁ : ℝ, 0 < η₁ ∧ η₁ ≤ 1 / 2 ∧
      ∀ s ∈ Icc (0 : ℝ) η₁, ∀ t ∈ Icc (-1 : ℝ) 1, G' (s, t) ∈ U := by
    have hC : IsCompact (bandRect ∩ G' ⁻¹' Uᶜ) :=
      hcpt.of_isClosed_subset
        (hG'.continuousOn.preimage_isClosed_of_isClosed hcpt.isClosed hU.isClosed_compl)
        inter_subset_left
    rcases (bandRect ∩ G' ⁻¹' Uᶜ).eq_empty_or_nonempty with hemp | hne
    · refine ⟨1 / 2, by norm_num, le_rfl, fun s hs t ht => ?_⟩
      by_contra hnot
      have hmem : ((s, t) : ℝ × ℝ) ∈ bandRect ∩ G' ⁻¹' Uᶜ :=
        ⟨⟨⟨hs.1, by linarith [hs.2]⟩, ht⟩, hnot⟩
      rw [hemp] at hmem
      exact hmem
    · obtain ⟨p₀, hp₀, hmin⟩ := hC.exists_isMinOn hne continuous_fst.continuousOn
      have hp₀pos : 0 < p₀.1 := by
        rcases hp₀.1.1.1.eq_or_lt with h | h
        · exfalso
          apply hp₀.2
          have h1 : p₀ = (0, p₀.2) := Prod.ext h.symm rfl
          rw [h1, ← h0 _ hp₀.1.2]
          exact hU0 _ hp₀.1.2
        · exact h
      refine ⟨min (1 / 2) (p₀.1 / 2), lt_min (by norm_num) (by positivity), min_le_left _ _,
        fun s hs t ht => ?_⟩
      by_contra hnot
      have hmem : ((s, t) : ℝ × ℝ) ∈ bandRect ∩ G' ⁻¹' Uᶜ :=
        ⟨⟨⟨hs.1, by linarith [hs.2, min_le_left (1 / 2 : ℝ) (p₀.1 / 2)]⟩, ht⟩, hnot⟩
      have h1 : p₀.1 ≤ s := isMinOn_iff.1 hmin _ hmem
      have h2 : s ≤ p₀.1 / 2 := hs.2.trans (min_le_right _ _)
      linarith
  -- the second rectangle, rescaled so that the strip of depth `η₁` becomes the rectangle
  have hρmem : ∀ p ∈ bandRect, ((η₁ * p.1, p.2) : ℝ × ℝ) ∈ bandRect := fun p hp =>
    ⟨⟨mul_nonneg hη₁.le hp.1.1, by nlinarith [hp.1.1, hp.1.2]⟩, hp.2⟩
  have hρs : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (η₁ * p.1, p.2)) :=
    (contDiff_const.mul contDiff_fst).prodMk contDiff_snd
  obtain ⟨f, hf⟩ : ∃ f : ℝ × ℝ → M, f = G' ∘ fun p : ℝ × ℝ => (η₁ * p.1, p.2) := ⟨_, rfl⟩
  have hfs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ f bandRect := by
    rw [hf]
    exact hG'.comp hρs.contMDiff.contMDiffOn hρmem
  have hfU : ∀ p ∈ bandRect, f p ∈ U := fun p hp => by
    rw [hf]
    exact hη₁U _ ⟨mul_nonneg hη₁.le hp.1.1, by nlinarith [hp.1.1, hp.1.2]⟩ _ hp.2
  have himg : f '' bandRect ⊆ G '' bandRect := by
    rintro _ ⟨p, hp, rfl⟩
    have h1 : f p ∈ G' '' bandRect ∩ U := ⟨by rw [hf]; exact ⟨_, hρmem p hp, rfl⟩, hfU p hp⟩
    rw [← hGU] at h1
    exact h1.1
  have hfd : ∀ p ∈ bandRect, Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I f bandRect p) := by
    intro p hp
    have hd : DifferentiableAt ℝ (fun p : ℝ × ℝ => (η₁ * p.1, p.2)) p :=
      hρs.differentiable (by simp) p
    rw [hf]
    refine KRel.injective_mfderivWithin_comp_of_within hG' uniqueDiffOn_bandRect hρmem hp
      hd.differentiableWithinAt ?_ (hGd' _ (hρmem p hp))
    rw [hd.fderivWithin (uniqueDiffOn_bandRect p hp)]
    exact injective_fderiv_mul_fst hη₁.ne' p
  -- the transition
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ × ℝ → ℝ × ℝ, θ = rectTransition G f := ⟨_, rfl⟩
  have hθmem : ∀ p ∈ bandRect, θ p ∈ bandRect := fun p hp => hθ ▸ rectTransition_mem himg hp
  have hθeq : ∀ p ∈ bandRect, G (θ p) = f p := fun p hp => hθ ▸ apply_rectTransition himg hp
  have hθs : ContDiffOn ℝ ∞ θ bandRect := hθ ▸ contDiffOn_rectTransition hfs hG hGi himg hGd
  have hθd : ∀ p ∈ bandRect, Injective (fderivWithin ℝ θ bandRect p) := fun p hp =>
    hθ ▸ injective_fderivWithin_rectTransition hfs hG hGi himg hGd hp (hfd p hp)
  have hθ0 : ∀ t ∈ Icc (-1 : ℝ) 1, θ (0, t) = (0, t) := fun t ht => by
    rw [hθ]
    refine rectTransition_eq hGi ⟨⟨le_rfl, zero_le_one⟩, ht⟩ ?_
    rw [hf, Function.comp_apply, mul_zero]
    exact h0 t ht
  -- the side edges go to the side lines
  have hside : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∀ s ∈ Icc (0 : ℝ) 1, (θ (s, σ)).2 = σ := by
    intro σ hσ s hs
    have hσmem : σ ∈ Icc (-1 : ℝ) 1 := by rcases hσ with rfl | rfl <;> norm_num
    have hval : ∀ s' ∈ Icc (0 : ℝ) 1, (θ (s', σ)).2 = 1 ∨ (θ (s', σ)).2 = -1 := by
      intro s' hs'
      have hp : ((s', σ) : ℝ × ℝ) ∈ bandRect := ⟨hs', hσmem⟩
      rcases hs'.1.eq_or_lt with h | h
      · rw [← h, hθ0 σ hσmem]
        exact hσ
      · have hnotB : G (θ (s', σ)) ∉ B := by
          rw [hθeq _ hp, hf, Function.comp_apply]
          exact hGB' _ (hρmem _ hp) (mul_pos hη₁ h)
            ((mul_le_of_le_one_right hη₁.le hs'.2).trans hη₁1)
        have hm := hθmem _ hp
        have hnotint : θ (s', σ) ∉ interior bandRect := by
          intro hq
          have h1 := mem_interior_bandRect_of_apply_eq hU hG' hGi' hGd' hG hGd
            (by rw [hGU]; exact inter_subset_left) (hρmem _ hp) hq
            (by rw [hθeq _ hp, hf, Function.comp_apply]) (by have := hfU _ hp; rwa [hf] at this)
          rw [interior_bandRect] at h1
          rcases hσ with rfl | rfl
          · exact lt_irrefl _ h1.2.2
          · exact lt_irrefl _ h1.2.1
        rw [interior_bandRect] at hnotint
        by_contra hcon
        rw [not_or] at hcon
        exact hnotint ⟨⟨lt_of_le_of_ne hm.1.1 fun h1 => hnotB ((hGB _ hm).2 (Or.inl h1.symm)),
          lt_of_le_of_ne hm.1.2 fun h1 => hnotB ((hGB _ hm).2 (Or.inr h1))⟩,
          lt_of_le_of_ne hm.2.1 (Ne.symm hcon.2), lt_of_le_of_ne hm.2.2 hcon.1⟩
    have hcont : ContinuousOn (fun s' : ℝ => (θ (s', σ)).2) (Icc 0 s) :=
      continuous_snd.comp_continuousOn (hθs.continuousOn.comp
        (Continuous.prodMk_left σ).continuousOn fun s' hs' =>
          ⟨⟨hs'.1, hs'.2.trans hs.2⟩, hσmem⟩)
    have h00 : (θ (0, σ)).2 = σ := by rw [hθ0 σ hσmem]
    by_contra hne
    have h0mem : (0 : ℝ) ∈ (fun s' : ℝ => (θ (s', σ)).2) '' Icc 0 s := by
      rcases hσ with rfl | rfl
      · have hneg : (θ (s, 1)).2 = -1 := (hval s hs).resolve_left hne
        exact intermediate_value_Icc' hs.1 hcont
          ⟨by rw [hneg]; norm_num, by rw [h00]; norm_num⟩
      · have hpos : (θ (s, -1)).2 = 1 := (hval s hs).resolve_right hne
        exact intermediate_value_Icc hs.1 hcont
          ⟨by rw [h00]; norm_num, by rw [hpos]; norm_num⟩
    obtain ⟨s', hs', h0'⟩ := h0mem
    have h0'' : (θ (s', σ)).2 = 0 := h0'
    rcases hval s' ⟨hs'.1, hs'.2.trans hs.2⟩ with h | h <;> rw [h0''] at h <;> norm_num at h
  -- extension to the plane and rescaling
  obtain ⟨θ', hθ', hθ'eq⟩ := SeeleyExtension.exists_contDiff_extension_rect_of_contDiffOn θ hθs
  have hscale : ∀ s ∈ Icc (0 : ℝ) η₁, η₁⁻¹ * s ∈ Icc (0 : ℝ) 1 := fun s hs =>
    ⟨mul_nonneg (inv_nonneg.2 hη₁.le) hs.1, by rw [inv_mul_le_iff₀ hη₁]; linarith [hs.2]⟩
  have hσs : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (η₁⁻¹ * p.1, p.2)) :=
    (contDiff_const.mul contDiff_fst).prodMk contDiff_snd
  refine ⟨η₁, θ' ∘ fun p : ℝ × ℝ => (η₁⁻¹ * p.1, p.2), hη₁, hθ'.comp hσs, fun t ht => ?_,
    fun s hs => ?_, fun s hs => ?_, fun t ht => ?_, fun s hs t ht => ?_⟩
  · rw [Function.comp_apply, mul_zero, hθ'eq _ ⟨⟨le_rfl, zero_le_one⟩, ht⟩, hθ0 t ht]
  · rw [Function.comp_apply, hθ'eq _ ⟨hscale s hs, by norm_num⟩]
    exact hside 1 (Or.inl rfl) _ (hscale s hs)
  · rw [Function.comp_apply, hθ'eq _ ⟨hscale s hs, by norm_num⟩]
    exact hside (-1) (Or.inr rfl) _ (hscale s hs)
  · have hp : ((0 : ℝ), t) ∈ bandRect := ⟨⟨le_rfl, zero_le_one⟩, ht⟩
    have hd : DifferentiableAt ℝ (fun p : ℝ × ℝ => (η₁⁻¹ * p.1, p.2)) (0, t) :=
      hσs.differentiable (by simp) _
    have hd' : DifferentiableAt ℝ θ' (0, t) := hθ'.differentiable (by simp) _
    have hA : Injective (fderiv ℝ θ' (0, t)) := by
      have h1 : fderivWithin ℝ θ' bandRect (0, t) = fderivWithin ℝ θ bandRect (0, t) :=
        fderivWithin_congr (fun q hq => hθ'eq q hq) (hθ'eq _ hp)
      rw [← hd'.fderivWithin (uniqueDiffOn_bandRect _ hp), h1]
      exact hθd _ hp
    have hcomp : fderiv ℝ (θ' ∘ fun p : ℝ × ℝ => (η₁⁻¹ * p.1, p.2)) (0, t) =
        (fderiv ℝ θ' (0, t)).comp (fderiv ℝ (fun p : ℝ × ℝ => (η₁⁻¹ * p.1, p.2)) (0, t)) := by
      rw [fderiv_comp _ (hθ'.differentiable (by simp) _) hd, mul_zero]
    rw [hcomp]
    exact hA.comp (injective_fderiv_mul_fst (inv_ne_zero hη₁.ne') _)
  · have hp : ((η₁⁻¹ * s, t) : ℝ × ℝ) ∈ bandRect := ⟨hscale s hs, ht⟩
    rw [Function.comp_apply, hθ'eq _ hp]
    refine ⟨hθmem _ hp, ?_⟩
    rw [hθeq _ hp, hf, Function.comp_apply, mul_inv_cancel_left₀ hη₁.ne']

/-- **The transition germ.**  Let `G` and `G'` be two smooth injective immersions of the
rectangle `[0, 1] × [-1, 1]` into a manifold which meet a set `B` exactly in their two ends,
agree along the end edge `s = 0` and have the same image in an open set `U` containing that
edge.  Then near the end edge they differ by a smooth map `Θ` of the plane, `G ∘ Θ = G'`, which
fixes the end edge, maps the two side edges into the side lines, maps a strip along the end edge
into the rectangle and has injective derivative along the end edge. -/
theorem exists_transition_germ {G G' : ℝ × ℝ → M} {B : Set M}
    (hG : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ G bandRect)
    (hG' : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ G' bandRect)
    (hGi : InjOn G bandRect) (hGi' : InjOn G' bandRect)
    (hGd : ∀ p ∈ bandRect, Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I G bandRect p))
    (hGd' : ∀ p ∈ bandRect, Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I G' bandRect p))
    (hGB : ∀ p ∈ bandRect, G p ∈ B ↔ p.1 = 0 ∨ p.1 = 1)
    (hGB' : ∀ p ∈ bandRect, G' p ∈ B ↔ p.1 = 0 ∨ p.1 = 1)
    (h0 : ∀ t ∈ Icc (-1 : ℝ) 1, G (0, t) = G' (0, t)) {U : Set M} (hU : IsOpen U)
    (hU0 : ∀ t ∈ Icc (-1 : ℝ) 1, G (0, t) ∈ U)
    (hGU : G '' bandRect ∩ U = G' '' bandRect ∩ U) :
    ∃ (η₁ : ℝ) (Θ : ℝ × ℝ → ℝ × ℝ), 0 < η₁ ∧ ContDiff ℝ ∞ Θ ∧
      (∀ t ∈ Icc (-1 : ℝ) 1, Θ (0, t) = (0, t)) ∧
      (∀ s ∈ Icc (0 : ℝ) η₁, (Θ (s, 1)).2 = 1) ∧
      (∀ s ∈ Icc (0 : ℝ) η₁, (Θ (s, -1)).2 = -1) ∧
      (∀ t ∈ Icc (-1 : ℝ) 1, Injective (fderiv ℝ Θ (0, t))) ∧
      ∀ s ∈ Icc (0 : ℝ) η₁, ∀ t ∈ Icc (-1 : ℝ) 1,
        Θ (s, t) ∈ bandRect ∧ G (Θ (s, t)) = G' (s, t) :=
  exists_transition_germ_of_notMem hG hG' hGi hGi' hGd hGd' hGB
    (fun p hp h1 h2 hB => by rcases (hGB' p hp).1 hB with h | h <;> linarith) h0 hU hU0 hGU

end Skein
