/-
Apart from its vertices a drawn web consists of edges.
-/
import Canon.Lemmas.Skein.Spider.Drawing.Charts
import Canon.Lemmas.Skein.Spider.Drawing.EdgePoints
import Canon.Lemmas.Skein.Spider.Drawing.Slabs
import Canon.Lemmas.Skein.Spider.Drawing.View

/-!
# The edges of a drawn web

Near a point that is no vertex a drawn web is an arc, or the end of an arc, and one sees its colour
forwards and the dual colour backwards. At a cup and at a cap the strand turns upside down.

## Main results

* `Skein.PlanarWebSignature.isEdgePoint`: the points that are no vertices belong to edges.
-/

open Complex Set Topology Filter

namespace Skein.PlanarWebSignature

open WebDrawing

variable {S : PlanarWebSignature} {t : List S.Colour}

/-- A point where a strand turns upside down belongs to an edge. -/
theorem isEdgePoint_of_bend (d : S.Web [] t) {z₀ : ℂ} {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (c : S.Colour)
    (hD : ∀ᶠ z in 𝓝 z₀, z ∈ drawing d.1 ↔ z.im = z₀.im + ε * (2 * |z.re - z₀.re|))
    (hV : ∀ᶠ w in 𝓝[drawing d.1] z₀, view d.1 z₀ w =
      {a | z₀.re < w.re ∧ a = .inl c ∨ w.re < z₀.re ∧ a = .inl (S.dual c)}) :
    IsEdgePoint S.dual (drawing d.1) (view d.1) z₀ := by
  refine ⟨re, fun s => ⟨s, z₀.im + ε * (2 * |s - z₀.re|)⟩, univ, c, continuous_re,
    equivRealProdCLM.symm.continuous.comp (f := fun s : ℝ => (s, z₀.im + ε * (2 * |s - z₀.re|)))
      (by fun_prop), fun _ => rfl, isLowerSet_univ, ?_, ?_⟩
  · filter_upwards [hD] with z hz
    rw [hz]
    exact ⟨fun h => ⟨trivial, Complex.ext rfl h.symm⟩, fun h => (congrArg im h.2).symm⟩
  have hD' : ∀ᶠ z in 𝓝[drawing d.1] z₀, z.im = z₀.im + ε * (2 * |z.re - z₀.re|) := by
    filter_upwards [nhdsWithin_le_nhds hD, self_mem_nhdsWithin] with z hz hz' using hz.1 hz'
  filter_upwards [eventually_exists_mem_strands d z₀, eventually_inl_mem_view_iff d z₀, hD', hV,
    eventually_eventually_nhdsWithin.2 hD'] with z hz hzi hzD hzV hD'
  by_cases hne : z = z₀
  · rwa [hne]
  obtain ⟨hp, T, hT, -, hz⟩ := hz.resolve_left hne
  obtain ⟨-, L, hL, i, hcL, hs⟩ := exists_strandSet_of_mem_strands d hT hz
  have hi := hzi L hL i _ hcL hs
  rw [hzV] at hi
  have hre : z.re ≠ z₀.re := fun e => hne (Complex.ext e (by
    rw [hzD, e, sub_self, abs_zero, mul_zero, mul_zero, add_zero]))
  -- the colour of the strand and the side to which it goes up
  obtain ⟨hc, hw⟩ | ⟨hc, hw⟩ :
      (T.2.2 = c ∧ ∀ᶠ w in 𝓝[drawing d.1] z, w.im - z.im = 2 * (w.re - z.re)) ∨
        (T.2.2 = S.dual c ∧ ∀ᶠ w in 𝓝[drawing d.1] z, w.im - z.im = 2 * (z.re - w.re)) := by
    rcases hre.lt_or_gt with h | h
    · have hlt := (continuous_re.continuousAt.eventually_lt_const h).filter_mono
        (nhdsWithin_le_nhds (s := drawing d.1))
      have hc := (hi (S.dual c)).1 (.inr ⟨h, rfl⟩)
      rw [abs_of_neg (by linarith)] at hzD
      rcases hε with rfl | rfl
      · refine .inr ⟨(hc.resolve_right fun h => by linarith [h.1]).2.symm, ?_⟩
        filter_upwards [hD', hlt] with w hwD h₄
        rw [hwD, hzD, abs_of_neg (by linarith)]
        ring
      · refine .inl ⟨?_, ?_⟩
        · rw [← S.dual_dual T.2.2, ← (hc.resolve_left fun h => by linarith [h.1]).2, S.dual_dual]
        filter_upwards [hD', hlt] with w hwD h₄
        rw [hwD, hzD, abs_of_neg (by linarith)]
        ring
    · have hlt := (continuous_re.continuousAt.eventually_const_lt h).filter_mono
        (nhdsWithin_le_nhds (s := drawing d.1))
      have hc := (hi c).1 (.inl ⟨h, rfl⟩)
      rw [abs_of_pos (by linarith)] at hzD
      rcases hε with rfl | rfl
      · refine .inl ⟨(hc.resolve_right fun h => by linarith [h.1]).2.symm, ?_⟩
        filter_upwards [hD', hlt] with w hwD h₄
        rw [hwD, hzD, abs_of_pos (by linarith)]
        ring
      · refine .inr ⟨?_, ?_⟩
        · rw [← S.dual_dual T.2.2, ← (hc.resolve_left fun h => by linarith [h.1]).2]
        filter_upwards [hD', hlt] with w hwD h₄
        rw [hwD, hzD, abs_of_pos (by linarith)]
        ring
  all_goals filter_upwards [eventually_view_eq d hp hL hcL hs, hw] with w hV hw
  · have k₁ : z.im < w.im ↔ z.re < w.re := by constructor <;> intro h <;> linarith
    have k₂ : w.im < z.im ↔ w.re < z.re := by constructor <;> intro h <;> linarith
    rw [hV, hc, k₁, k₂]
  · have k₁ : z.im < w.im ↔ w.re < z.re := by constructor <;> intro h <;> linarith
    have k₂ : w.im < z.im ↔ z.re < w.re := by constructor <;> intro h <;> linarith
    rw [hV, hc, k₁, k₂, S.dual_dual]
    exact Set.ext fun a => or_comm

/-- From a point that is no vertex one sees no label at the point itself. -/
theorem view_self (d : S.Web [] t) {z : ℂ} (hz : z ∉ nodes d.1) : view d.1 z z = ∅ := by
  refine eq_empty_of_forall_notMem fun a => ?_
  rintro (⟨T, -, -, -, ⟨h, -⟩ | ⟨h, -⟩⟩ | ⟨T, hT, h, -⟩)
  · exact lt_irrefl _ h
  · exact lt_irrefl _ h
  · obtain ⟨j, x, hx, hv, e⟩ := (mem_labels_iff d).1 hT
    exact hz ((mem_nodes_iff d).2 ⟨j, x, T.2, hx, hv, h.trans e⟩)

/-- **Apart from the vertices a drawn web consists of edges.** -/
theorem isEdgePoint (d : S.Web [] t) {z₀ : ℂ} (hz₀ : z₀ ∈ drawing d.1) (hn : z₀ ∉ nodes d.1) :
    IsEdgePoint S.dual (drawing d.1) (view d.1) z₀ := by
  by_cases h : ∀ j < d.1.length, z₀ ≠ (numbers d).point j
  · obtain ⟨f, hf, hD⟩ := Numbers.exists_eventually_iff (drawing_eq d ▸ hz₀) h
    obtain ⟨j, hj, e⟩ | ⟨T, hT, hzT⟩ := exists_mem_strands d hz₀
    · exact absurd e (h j hj)
    obtain ⟨-, L, hL, i, hc, hs⟩ := exists_strandSet_of_mem_strands d hT hzT
    refine ⟨im, fun s => ⟨f s, s⟩, Iic 0, T.2.2, continuous_im,
      equivRealProdCLM.symm.continuous.comp (f.continuous.prodMk continuous_id), fun _ => rfl,
      isLowerSet_Iic 0, ?_, ?_⟩
    · filter_upwards [hD] with z hz
      rw [drawing_eq]
      constructor
      · intro hzD
        have h₁ := im_nonpos_of_mem_drawing (drawing_eq d ▸ hzD)
        exact ⟨h₁, Complex.ext ((hz h₁).1 hzD).symm rfl⟩
      · exact fun ⟨h₁, h₂⟩ => (hz h₁).2 (congrArg re h₂).symm
    · filter_upwards [eventually_exists_mem_strands d z₀] with z hz
      rcases hz with rfl | ⟨hp, T', hT', hz₀', hz⟩
      · exact eventually_view_eq d h hL hc hs
      · obtain ⟨-, L', hL', i', hc', hs'⟩ := exists_strandSet_of_mem_strands d hT' hz
        obtain ⟨-, L₁, hL₁, i₁, hc₁, hs₁⟩ := exists_strandSet_of_mem_strands d hT' hz₀'
        rw [← eq_of_mem_strandSet d hL₁ hL hc₁ hc h hs₁ hs]
        exact eventually_view_eq d hp hL' hc' hs'
  push Not at h
  obtain ⟨j, hj, rfl⟩ := h
  have hx := List.getElem?_eq_getElem hj
  rcases hp : d.1[j].2.1 with c | c | v
  · refine isEdgePoint_of_bend d (.inl rfl) (S.dual c) ?_ ?_
    · simpa only [drawing_eq, one_mul] using Numbers.eventually_cup (W := numbers d) hj
        (by simp [numbers, hj, hp, Piece.dom]) (by simp [numbers, hj, hp, Piece.cod])
    · filter_upwards [eventually_view_cup d hx hp] with w hw
      rcases hw with rfl | ⟨-, ⟨h, e⟩ | ⟨h, e⟩⟩
      · simp [view_self d hn]
      · ext a
        simp [e, h, h.not_gt, S.dual_dual]
      · ext a
        simp [e, h, h.not_gt]
  · refine isEdgePoint_of_bend d (.inr rfl) c ?_ ?_
    · simpa only [drawing_eq, neg_mul, one_mul, ← sub_eq_add_neg] using
        Numbers.eventually_cap (W := numbers d) hj
          (by simp [numbers, hj, hp, Piece.dom]) (by simp [numbers, hj, hp, Piece.cod])
    · filter_upwards [eventually_view_cap d hx hp] with w hw
      rcases hw with rfl | ⟨-, ⟨h, e⟩ | ⟨h, e⟩⟩
      · simp [view_self d hn]
      · ext a
        simp [e, h, h.not_gt]
      · ext a
        simp [e, h, h.not_gt]
  · exact absurd ((mem_nodes_iff d).2 ⟨j, _, v, hx, hp, rfl⟩) hn

end Skein.PlanarWebSignature
