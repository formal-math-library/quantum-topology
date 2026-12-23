/-
Strips of a page moved sideways.
-/
import Canon.Lemmas.FloerApplications.Contact.Diagram.PageCut
import Canon.Lemmas.FurtherProofs.ContactClass.HalfTwist.Thin

/-!
# Strips moved sideways

The arcs of a basis of a page can be moved sideways within their strips.  The strips about the new
arcs are narrower, and the page is cut along the new arcs as it was along the old ones.

## Main results

* `FarFloer.Contact.IsStripSystem.slide`: the new strips.
* `FarFloer.Contact.IsStripSystem.exists_isPageCut_slide`: the new page cut.
-/

open Set Function Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.Contact

/-- The interval `[-1, 1]` can be moved within itself so that its middle is moved by `c`. -/
theorem bijOn_slide {c : ℝ} (hc : |c| ≤ 1 / 2) :
    BijOn (fun u : ℝ => u + c * (1 - u ^ 2)) (Icc (-1) 1) (Icc (-1) 1) := by
  obtain ⟨h1, h2⟩ := abs_le.1 hc
  have hm : StrictMonoOn (fun u : ℝ => u + c * (1 - u ^ 2)) (Icc (-1) 1) := fun u hu v hv huv => by
    have h3 : 0 < 1 - c * (u + v) := by nlinarith [hu.1, hv.2]
    have h4 := mul_pos (sub_pos.2 huv) h3
    simp only
    nlinarith
  refine ⟨fun u hu => ⟨?_, ?_⟩, hm.injOn, ?_⟩
  · have := hm.monotoneOn ⟨le_rfl, by norm_num⟩ hu hu.1
    norm_num at this
    exact this
  · have := hm.monotoneOn hu ⟨by norm_num, le_rfl⟩ hu.2
    norm_num at this
    exact this
  · have := intermediate_value_Icc (show (-1 : ℝ) ≤ 1 by norm_num)
      (f := fun u : ℝ => u + c * (1 - u ^ 2)) (by fun_prop)
    norm_num at this
    exact this

namespace IsStripSystem

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Knot.Link (𝓡 3) M n} {κ : Type*} {π : M → ℂ} {T : Knot.Tube L} {δ : ℝ} {F : κ → ℝ × ℝ → M}
  {χ : κ → ℝ → ℝ}

/-- Exactly the two ends of a strip are in the binding. -/
theorem mem_binding_iff (h : IsStripSystem π T δ F) (i : κ) {p : ℝ × ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :
    F i p ∈ ⋃ i, range (L i) ↔ p.1 ∉ Ioo (0 : ℝ) 1 := by
  refine ⟨fun h1 h2 => (h.mem_page i p ⟨h2, hp.2⟩).2 h1, fun h1 => ?_⟩
  rcases hp.1.1.eq_or_lt with h0 | h0
  · obtain ⟨j, t, c, k, -, -, -, he⟩ := h.exists_end_zero i
    have := he 0 ⟨le_rfl, h.pos.le⟩ p.2 hp.2
    rw [mul_zero, neg_zero, Complex.ofReal_zero, T.core, h0] at this
    exact mem_iUnion.2 ⟨j, _, this.symm⟩
  · obtain ⟨j, t, c, k, -, -, -, he⟩ := h.exists_end_one i
    have := he 1 ⟨by linarith [h.pos], le_rfl⟩ p.2 hp.2
    rw [sub_self, mul_zero, neg_zero, Complex.ofReal_zero, T.core,
      ← hp.1.2.antisymm (not_lt.1 fun h2 => h1 ⟨h0, h2⟩)] at this
    exact mem_iUnion.2 ⟨j, _, this.symm⟩

/-- **Strips moved sideways.**  They are narrower, and near the ends they stay in place. -/
theorem slide (h : IsStripSystem π T δ F) {μ η : ℝ} (hμ : 0 < μ) (hη : 0 < η)
    (hχ : ∀ i, ContDiff ℝ ∞ (χ i)) (hχμ : ∀ i s, |χ i s| + μ ≤ 1)
    (hχ0 : ∀ i s, s ≤ η ∨ 1 - η ≤ s → χ i s = 0) :
    IsStripSystem π T (min δ η) fun i p => F i (p.1, χ i p.1 + μ * p.2) := by
  let e : κ → ℝ × ℝ → ℝ × ℝ := fun i p => (p.1, χ i p.1 + μ * p.2)
  have hI : ∀ i s, ∀ u ∈ Icc (-1 : ℝ) 1, χ i s + μ * u ∈ Icc (-1 : ℝ) 1 := fun i s u hu => by
    obtain ⟨h1, h2⟩ := abs_le.1 (le_sub_iff_add_le.2 (hχμ i s))
    constructor <;> nlinarith [hu.1, hu.2]
  have hO : ∀ i s, ∀ u ∈ Ioo (-1 : ℝ) 1, χ i s + μ * u ∈ Ioo (-1 : ℝ) 1 := fun i s u hu => by
    obtain ⟨h1, h2⟩ := abs_le.1 (le_sub_iff_add_le.2 (hχμ i s))
    constructor <;> nlinarith [hu.1, hu.2]
  have he : ∀ i, ContDiff ℝ ∞ (e i) := fun i =>
    contDiff_fst.prodMk (((hχ i).comp contDiff_fst).add (contDiff_const.mul contDiff_snd))
  refine ⟨lt_min h.pos hη, (min_le_left _ _).trans h.le_quarter, fun i => ?_, fun i => ?_,
    fun i j hij => ?_, fun i p hp => h.mem_page i _ ⟨hp.1, hI i _ _ hp.2⟩, fun i => ?_,
    fun i p hp => ?_, fun i => ?_, fun i => ?_⟩
  · exact (h.continuousOn i).comp (he i).continuous.continuousOn fun z hz => ⟨hz.1, hI i _ _ hz.2⟩
  · intro z hz w hw hzw
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (h.injOn i (x₁ := e i z) (x₂ := e i w) ⟨hz.1, hI i _ _ hz.2⟩
      ⟨hw.1, hI i _ _ hw.2⟩ hzw)
    have h1' : z.1 = w.1 := h1
    refine Prod.ext h1' (mul_left_cancel₀ hμ.ne' (add_left_cancel (a := χ i z.1) ?_))
    exact h2.trans (by rw [h1'])
  · have hsub : ∀ i, (fun p => F i (e i p)) '' (Icc 0 1 ×ˢ Icc (-1) 1) ⊆
        F i '' (Icc 0 1 ×ˢ Icc (-1) 1) := fun i => by
      rintro _ ⟨p, hp, rfl⟩
      exact ⟨e i p, ⟨hp.1, hI i p.1 p.2 hp.2⟩, rfl⟩
    exact (h.disjoint hij).mono (hsub i) (hsub j)
  · exact (h.contMDiffOn i).comp (he i).contMDiff.contMDiffOn fun z hz => ⟨hz.1, hO i _ _ hz.2⟩
  · have hep : e i p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 := ⟨hp.1, hO i _ _ hp.2⟩
    have hd : HasFDerivAt (e i) ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        ((fderiv ℝ (χ i) p.1).comp (ContinuousLinearMap.fst ℝ ℝ ℝ) +
          μ • ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
      hasFDerivAt_fst.prodMk ((((hχ i).differentiable (by simp) p.1).hasFDerivAt.comp p
        hasFDerivAt_fst).add (hasFDerivAt_snd.const_mul μ))
    have h1 := mfderiv_comp p (g := F i) (f := e i)
      (((h.contMDiffOn i).contMDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds
        hep)).mdifferentiableAt (by simp))
      ((he i).differentiable (by simp) p).mdifferentiableAt
    rw [mfderiv_eq_fderiv, hd.fderiv] at h1
    show Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (F i ∘ e i) p)
    rw [h1]
    refine (h.mfderiv_injective i _ hep).comp fun v w hvw => ?_
    obtain ⟨h2, h3⟩ := Prod.ext_iff.1 hvw
    have h2' : v.1 = w.1 := h2
    refine Prod.ext h2' (mul_left_cancel₀ hμ.ne' (add_left_cancel (a := fderiv ℝ (χ i) p.1 v.1) ?_))
    exact h3.trans (by rw [h2']; rfl)
  · obtain ⟨j, t, c, k, hc, hk, hk1, hF⟩ := h.exists_end_one i
    refine ⟨j, t, c * μ, k, mul_pos hc hμ, hk, hk1, fun s hs u hu => ?_⟩
    rw [hF s ⟨by linarith [hs.1, min_le_left δ η], hs.2⟩ _ (hI i s u hu),
      hχ0 i s (Or.inr (by linarith [hs.1, min_le_right δ η])), zero_add, mul_assoc]
  · obtain ⟨j, t, c, k, hc, hk, hk1, hF⟩ := h.exists_end_zero i
    refine ⟨j, t, c * μ, k, mul_pos hc hμ, hk, hk1, fun s hs u hu => ?_⟩
    rw [hF s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩ _ (hI i s u hu),
      hχ0 i s (Or.inl (hs.2.trans (min_le_right _ _))), zero_add, mul_assoc]

/-- **The page cut along arcs moved sideways.**  The open strips are open in the closed page. -/
theorem exists_isPageCut_slide [T2Space M] [Finite κ] (h : IsStripSystem π T δ F)
    (hO : ∀ i, ∃ O, IsOpen O ∧ O ∩ ((⋃ i, range (L i)) ∪ {q | π q = -1}) =
      F i '' (Icc 0 1 ×ˢ Ioo (-1) 1)) {Q : ℂ → M} {a : κ × Bool → ℝ → ℂ}
    (hQ : IsPageCut (⋃ i, range (L i)) π Q a fun i σ => F i ((σ + 1) / 2, 0))
    (hχ : ∀ i, Continuous (χ i)) (hχ1 : ∀ i s, |χ i s| ≤ 1 / 2) :
    ∃ Q', IsPageCut (⋃ i, range (L i)) π Q' a fun i σ => F i ((σ + 1) / 2, χ i ((σ + 1) / 2)) := by
  classical
  set P := (⋃ i, range (L i)) ∪ {q | π q = -1} with hP
  set K : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc (-1) 1 with hK
  have hKc : IsCompact K := isCompact_Icc.prod isCompact_Icc
  -- the strip moves within itself
  let θ : κ → ℝ × ℝ → ℝ × ℝ := fun i p => (p.1, p.2 + χ i p.1 * (1 - p.2 ^ 2))
  have hθ : ∀ i, Continuous (θ i) := fun i => continuous_fst.prodMk (continuous_snd.add
    (((hχ i).comp continuous_fst).mul (continuous_const.sub (continuous_snd.pow 2))))
  have hθK : ∀ i, BijOn (θ i) K K := fun i => ⟨fun p hp => ⟨hp.1, (bijOn_slide (hχ1 i _)).1 hp.2⟩,
    fun p hp q hq hpq => by
      obtain ⟨s, u⟩ := p
      obtain ⟨t, v⟩ := q
      obtain ⟨h1, h2⟩ := Prod.mk.inj hpq
      obtain rfl : s = t := h1
      exact Prod.ext rfl ((bijOn_slide (hχ1 i s)).injOn hp.2 hq.2 h2), fun p hp => by
      obtain ⟨u, hu, hup⟩ := (bijOn_slide (hχ1 i p.1)).surjOn hp.2
      exact ⟨(p.1, u), ⟨hp.1, hu⟩, Prod.ext rfl hup⟩⟩
  let Θ : M → M := fun x => if h : ∃ z : κ × (ℝ × ℝ), z.2 ∈ K ∧ F z.1 z.2 = x then
    F h.choose.1 (θ h.choose.1 h.choose.2) else x
  have hΘ : ∀ i, ∀ p ∈ K, Θ (F i p) = F i (θ i p) := fun i p hp => by
    have h0 : ∃ z : κ × (ℝ × ℝ), z.2 ∈ K ∧ F z.1 z.2 = F i p := ⟨(i, p), hp, rfl⟩
    obtain ⟨h1, h2⟩ := h.eq_of_apply_eq h0.choose_spec.1 hp h0.choose_spec.2
    simp only [Θ, dif_pos h0, h1, h2]
  have hΘ' : ∀ x, (∀ i, ∀ p ∈ K, F i p ≠ x) → Θ x = x := fun x hx =>
    dif_neg fun ⟨z, hz, hzx⟩ => hx z.1 z.2 hz hzx
  have hin : ∀ x, (∃ i, ∃ p ∈ K, F i p = x) ∨ ∀ i, ∀ p ∈ K, F i p ≠ x := fun x => by
    by_contra! h0
    obtain ⟨h1, i, p, hp, hx⟩ := h0
    exact h1 i p hp hx
  have hinj : Injective Θ := fun x y hxy => by
    rcases hin x with ⟨i, p, hp, rfl⟩ | hx <;> rcases hin y with ⟨j, q, hq, rfl⟩ | hy
    · rw [hΘ i p hp, hΘ j q hq] at hxy
      obtain ⟨rfl, h2⟩ := h.eq_of_apply_eq ((hθK i).mapsTo hp) ((hθK j).mapsTo hq) hxy
      rw [(hθK i).injOn hp hq h2]
    · rw [hΘ i p hp, hΘ' y hy] at hxy
      exact absurd hxy (hy i _ ((hθK i).mapsTo hp))
    · rw [hΘ j q hq, hΘ' x hx] at hxy
      exact absurd hxy.symm (hx j _ ((hθK j).mapsTo hq))
    · rwa [hΘ' x hx, hΘ' y hy] at hxy
  -- the binding and the closed page are kept
  have hB : ∀ x, Θ x ∈ ⋃ i, range (L i) ↔ x ∈ ⋃ i, range (L i) := fun x => by
    rcases hin x with ⟨i, p, hp, rfl⟩ | hx
    · rw [hΘ i p hp, h.mem_binding_iff i hp, h.mem_binding_iff i ((hθK i).mapsTo hp)]
    · rw [hΘ' x hx]
  have hPΘ : Θ '' P = P := by
    refine Subset.antisymm ?_ fun x hxP => ?_
    · rintro _ ⟨x, hxP, rfl⟩
      rcases hin x with ⟨i, p, hp, rfl⟩ | hx
      · rw [hΘ i p hp]
        exact h.mem_closedPage i ((hθK i).mapsTo hp)
      · rwa [hΘ' x hx]
    · rcases hin x with ⟨i, p, hp, rfl⟩ | hx
      · obtain ⟨q, hq, rfl⟩ := (hθK i).surjOn hp
        exact ⟨F i q, h.mem_closedPage i hq, hΘ i q hq⟩
      · exact ⟨x, hxP, hΘ' x hx⟩
  have hc : ContinuousOn Θ P := by
    have hPc : IsClosed P := by
      rw [← show Q '' closedBall 0 1 = P from hQ.image_eq]
      exact ((isCompact_closedBall 0 1).image_of_continuousOn hQ.continuousOn).isClosed
    choose O hO hOF using hO
    have h1 : ContinuousOn Θ (P \ ⋃ i, O i) := by
      refine continuousOn_id.congr fun x hx => ?_
      rcases hin x with ⟨i, p, hp, rfl⟩ | h0
      · have h2 : p.2 ^ 2 = 1 := by
          by_contra h2
          have h3 : p.2 ∈ Ioo (-1 : ℝ) 1 :=
            ⟨lt_of_le_of_ne hp.2.1 fun h3 => h2 (by rw [← h3]; norm_num),
              lt_of_le_of_ne hp.2.2 fun h3 => h2 (by rw [h3]; norm_num)⟩
          exact hx.2 (mem_iUnion.2 ⟨i, ((hOF i).ge ⟨p, ⟨hp.1, h3⟩, rfl⟩).1⟩)
        rw [hΘ i p hp]
        simp only [θ, h2, sub_self, mul_zero, add_zero, id]
      · exact hΘ' x h0
    have h2 : ∀ i, ContinuousOn Θ (F i '' K) := fun i => by
      have := isCompact_iff_compactSpace.1 hKc
      have h3 : IsClosedEmbedding (K.domRestrict (F i)) := Continuous.isClosedEmbedding
        (continuousOn_iff_continuous_domRestrict.1 (h.continuousOn i)) (h.injOn i).injective
      rw [← range_domRestrict, ← image_univ, h3.isInducing.continuousOn_image_iff,
        continuousOn_univ]
      have h4 := (continuousOn_iff_continuous_domRestrict.1
        ((h.continuousOn i).comp (hθ i).continuousOn (hθK i).mapsTo))
      exact h4.congr fun p => (hΘ i p p.2).symm
    refine (h1.union_of_isClosed ((locallyFinite_of_finite _).continuousOn_iUnion (fun i =>
      (hKc.image_of_continuousOn (h.continuousOn i)).isClosed) h2)
      (hPc.sdiff (isOpen_iUnion hO)) (isClosed_iUnion_of_finite fun i =>
        (hKc.image_of_continuousOn (h.continuousOn i)).isClosed)).mono fun x hx => ?_
    by_cases hxO : x ∈ ⋃ i, O i
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hxO
      obtain ⟨p, hp, rfl⟩ := (hOF i).le ⟨hi, hx⟩
      exact Or.inr (mem_iUnion.2 ⟨i, p, ⟨hp.1, Ioo_subset_Icc_self hp.2⟩, rfl⟩)
    · exact Or.inl ⟨hx, hxO⟩
  have hQP : MapsTo Q (closedBall 0 1) P := fun x hx => hQ.image_eq.le (mem_image_of_mem Q hx)
  refine ⟨Θ ∘ Q,
    { continuousOn := hc.comp hQ.continuousOn hQP
      image_eq := by rw [image_comp, hQ.image_eq, hPΘ]
      continuousOn_side := hQ.continuousOn_side
      injOn_side := hQ.injOn_side
      norm_side := hQ.norm_side
      disjoint_side := hQ.disjoint_side
      apply_side := fun i b s hs => ?_
      eq_or_of_apply_eq := fun hx hy he => hQ.eq_or_of_apply_eq hx hy (hinj he)
      mem_iff := fun {x} hx => (hB (Q x)).trans (hQ.mem_iff hx) }⟩
  rw [comp_apply, hQ.apply_side i b s hs, hΘ i _ ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩,
    by norm_num⟩]
  simp [θ]

end IsStripSystem

end FarFloer.Contact
