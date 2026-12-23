/-
Thin slabs round a level with two nodes of a member of a family of tangles keep their
morphism.
-/
import Canon.Lemmas.Tangle.InterchangeWord
import Canon.Lemmas.Tangle.MarkMove
import Canon.Lemmas.Tangle.MorseEvents
import Canon.Lemmas.Tangle.MorseWordStable
import Canon.Lemmas.Tangle.Ribbon.EventRelations

/-!
# The slab of a level with two nodes

In a smooth family of tangles, let a level of the member at the time `e` carry two nodes side by
side, and strands. At the nearby times in Morse position the two nodes lie at different heights,
in one of the two orders; the two words of a thin slab round the level differ by an interchange
of distant slabs, so that the slab keeps its morphism (`TangleB.IsBandStable`).

* `TangleB.exists_isBandStable_of_isNode_isNode`: thin slabs round a level with two nodes keep
  their morphism.
-/

open Set Filter CategoryTheory Autonomous.WordCat
open scoped Topology

namespace TangleB

variable {a c : ℕ}

/-- Thin slabs round a level with two nodes keep their morphism: if a level of the member at
the time `e`, strictly inside the box and without marks, carries two nodes side by side and
strands, then every slab round the level that is thin enough keeps its morphism near the
time `e`. -/
theorem exists_isBandStable_of_isNode_isNode {G : ℝ → TangleB a c} (hG : IsSmoothFamily G)
    {e : ℝ} {x y : ℝ × ℝ} (hxy : x.1 < y.1) (hy : y.2 = x.2)
    (hz : 0 < x.2 ∧ x.2 < (G e).height) {g g' : Gen RibbonCat.sig} {L K R : List Bool}
    (hg : (G e).IsNode x g) (hg' : (G e).IsNode y g') (hL : (G e).IsStrandWord 0 x.1 x.2 L)
    (hK : (G e).IsStrandWord x.1 y.1 x.2 K) (hR : (G e).IsStrandWord y.1 (G e).width x.2 R)
    {M : List (Mark a c)} (hM : ∀ m ∈ M, m.height (G e) ≠ x.2) :
    ∃ δ > 0, ∀ p q : ℝ, x.2 - δ < p → p < x.2 → x.2 < q → q < x.2 + δ →
      IsBandStable G e (fun _ => M) p q := by
  obtain ⟨δ₁, hδ₁, hE⟩ :=
    exists_isWordIn_width_of_isNode_isNode hG hg hg' hxy hy.symm hL hK hR hz
  -- the marks stay away from the level
  obtain ⟨δ₂, hδ₂, hMδ⟩ : ∃ δ₂ > 0, ∀ z : ℝ, dist z x.2 < δ₂ →
      ∀ m ∈ M, m.height (G e) ≠ z := by
    have h : ∀ᶠ z in 𝓝 x.2, ∀ m ∈ M, m.height (G e) ≠ z :=
      M.finite_toSet.eventually_all.mpr fun m hm =>
        (isOpen_compl_singleton.eventually_mem (hM m hm).symm).mono fun z hz => Ne.symm hz
    exact Metric.eventually_nhds_iff.1 h
  refine ⟨min δ₁ (min δ₂ (min x.2 ((G e).height - x.2))),
    lt_min hδ₁ (lt_min hδ₂ (lt_min hz.1 (sub_pos.2 hz.2))), fun p q hp1 hp2 hq1 hq2 => ?_⟩
  have hd1 := min_le_left δ₁ (min δ₂ (min x.2 ((G e).height - x.2)))
  have hd2 := (min_le_right δ₁ (min δ₂ (min x.2 ((G e).height - x.2)))).trans
    (min_le_left _ _)
  have hd3 := (min_le_right δ₁ (min δ₂ (min x.2 ((G e).height - x.2)))).trans
    ((min_le_right _ _).trans (min_le_left _ _))
  have hd4 := (min_le_right δ₁ (min δ₂ (min x.2 ((G e).height - x.2)))).trans
    ((min_le_right _ _).trans (min_le_right _ _))
  have hp0 : 0 ≤ p := by linarith
  have hqh : q ≤ (G e).height := by linarith
  have hpq : p ≤ q := (hp2.trans hq1).le
  obtain ⟨hreg, hev⟩ := hE p q (by linarith) hp2 hq1 (by linarith)
  obtain ⟨lp, hlp⟩ := hreg p (left_mem_Icc.2 hpq) hp2.ne
  obtain ⟨lq, hlq⟩ := hreg q (right_mem_Icc.2 hpq) hq1.ne'
  -- the two levels stay regular, and the marks stay outside the slab
  have ev1 : ∀ᶠ u in 𝓝 e, (G u).IsLevelWord 0 (G e).width p lp := by
    have ht : Tendsto (fun u : ℝ => (u, p)) (𝓝 e) (𝓝 (e, p)) :=
      continuousAt_id.prodMk continuousAt_const
    exact (ht.eventually (hlp.eventually hG)).mono fun u hu => hu ⟨hp0, hpq.trans hqh⟩
  have ev2 : ∀ᶠ u in 𝓝 e, (G u).IsLevelWord 0 (G e).width q lq := by
    have ht : Tendsto (fun u : ℝ => (u, q)) (𝓝 e) (𝓝 (e, q)) :=
      continuousAt_id.prodMk continuousAt_const
    exact (ht.eventually (hlq.eventually hG)).mono fun u hu => hu ⟨hp0.trans hpq, hqh⟩
  have ev3 : ∀ᶠ u in 𝓝 e, ∀ m ∈ M, m.height (G u) ∉ Icc p q := by
    refine M.finite_toSet.eventually_all.mpr fun m hm => ?_
    have hne : m.height (G e) ∈ (Icc p q)ᶜ := by
      intro hmem
      refine hMδ (m.height (G e)) ?_ m hm rfl
      rw [Real.dist_eq, abs_lt]
      constructor
      · linarith [hmem.1]
      · linarith [hmem.2]
    exact (m.continuous_height hG).continuousAt.eventually
      (isClosed_Icc.isOpen_compl.mem_nhds hne)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (ev1.and (ev2.and (ev3.and hev)))
  refine ⟨ε, hε, fun u v hu hv hmu hmv => ?_⟩
  obtain ⟨hu1, hu2, hu3, hu4⟩ := hball (show dist u e < ε by rwa [Real.dist_eq])
  obtain ⟨hv1, hv2, hv3, hv4⟩ := hball (show dist v e < ε by rwa [Real.dist_eq])
  have hwu : (G u).width = (G e).width := (hG.1 u).trans (hG.1 e).symm
  have hwv : (G v).width = (G e).width := (hG.1 v).trans (hG.1 e).symm
  have hhu : (G u).height = (G e).height := (hG.2.1 u).trans (hG.2.1 e).symm
  have hhv : (G v).height = (G e).height := (hG.2.1 v).trans (hG.2.1 e).symm
  rw [← hwu] at hu1 hu2
  rw [← hwv] at hv1 hv2
  have hWu : ∀ w, (G u).IsWordIn 0 (G u).width p q [] w →
      (G u).IsWordIn 0 (G u).width p q M w := fun w h =>
    (IsWordIn.congr_marks hu3).2 h
  have hWv : ∀ w, (G v).IsWordIn 0 (G v).width p q [] w →
      (G v).IsWordIn 0 (G v).width p q M w := fun w h =>
    (IsWordIn.congr_marks hv3).2 h
  have hPu : ∀ w, (G u).IsWordIn 0 (G u).width p q M w → IsPath lp w lq := fun w h =>
    h.isPath hpq hp0 (hqh.trans hhu.ge) hu1 hu2
  have hPv : ∀ w, (G v).IsWordIn 0 (G v).width p q M w → IsPath lp w lq := fun w h =>
    h.isPath hpq hp0 (hqh.trans hhv.ge) hv1 hv2
  rcases hu4 hmu with h1 | h1 <;> rcases hv4 hmv with h2 | h2
  · exact ⟨lp, lq, _, _, hPu _ (hWu _ h1), hPv _ (hWv _ h2), hu1, hu2, hv1, hv2, hWu _ h1,
      hWv _ h2, rfl⟩
  · exact ⟨lp, lq, _, _, hPu _ (hWu _ h1), hPv _ (hWv _ h2), hu1, hu2, hv1, hv2, hWu _ h1,
      hWv _ h2, RibbonCat.ofWord_interchange L K R g g' _ _⟩
  · exact ⟨lp, lq, _, _, hPu _ (hWu _ h1), hPv _ (hWv _ h2), hu1, hu2, hv1, hv2, hWu _ h1,
      hWv _ h2, (RibbonCat.ofWord_interchange L K R g g' _ _).symm⟩
  · exact ⟨lp, lq, _, _, hPu _ (hWu _ h1), hPv _ (hWv _ h2), hu1, hu2, hv1, hv2, hWu _ h1,
      hWv _ h2, rfl⟩

end TangleB
