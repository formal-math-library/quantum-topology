import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.Slide.Faces
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.StepOne.OneFace

/-!
# The map after a band slide

At a site whose bridge runs between the edges of two darts of a system of polygons, the slid
system has the map of `SquareMap.slide`, base points and all, and its regions are again polygons.

## Main results

* `Canon.Floer.Heegaard.CurveSystem.SlideSite.nonempty_iso_slide`;
* `Canon.Floer.Heegaard.CurveSystem.SlideSite.hasPolygonRegions_slidSystem`.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace Canon.Floer.Heegaard.CurveSystem.SlideSite

open Slide Nice

attribute [local implicit_reducible] CurveFrame.toSquareMap

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] [CompactSpace S] {m k : ℕ} {H : CurveSystem S m k}
  {o : ManifoldOrientation (𝓡 2) S} {site : H.SlideSite o} {F : H.CurveFrame o} {t e : H.Dart}
  (hte : site.AreEnds F t e) (h : F.toSquareMap.CanSlide t e) (hpoly : H.HasPolygonRegions o)
  (hw : ∀ l, H.base l ∈ H.complement)

omit [T2Space S] [CompactSpace S] in
/-- No base point is in the strips. -/
theorem base_notMem_stripSet (l : Fin k) : H.base l ∉ site.stripSet := fun ⟨q, hq, he⟩ =>
  site.base_notMem l ⟨q, pantsInterior_subset site.width_pos site.width_le 0 hq, he⟩

include hte h hpoly hw in
/-- The region of the start of a shortened edge has a base point exactly when the old region of
its dart has one. -/
theorem marked_slideStart (x : H.Dart) :
    (site.slidFrame F).toSquareMap.marked (site.slideStart hte.hasFootBands x) ↔
      F.toSquareMap.marked x := by
  have hf := hte.hasFootBands
  constructor
  · rintro ⟨l, hl⟩
    change H.base l ∈ _ at hl
    refine ⟨l, ?_⟩
    by_cases hx : dartRegion F.isTransverse x = dartRegion F.isTransverse (H.flipDart false t)
    · rcases site.regionSet_subset_of_belowBridge_mem F
        ((regionSet_slideStart hte h hpoly x).1 hx)
        (site.belowBridge_mem_regionSet hf (hte.onEdge_betaEnd true true)) hl with (h' | h') | h'
      · rw [hx]
        exact h'
      · exact absurd h' (base_notMem_stripSet l)
      · exact absurd (hw l) fun hc => hc (Or.inr (mem_iUnion.2 ⟨_, h'⟩))
    · exact ((regionSet_slideStart hte h hpoly x).2 hx).2.1 hl
  · rintro ⟨l, hl⟩
    have hmk : F.toSquareMap.marked x := ⟨l, hl⟩
    have hbel : ∀ d, site.IsBelow F d →
        dartRegion F.isTransverse d ≠ dartRegion F.isTransverse x := fun d hd he =>
      h.not_marked_side d ((mem_side_iff hte).2 hd) ⟨l, he ▸ hl⟩
    have hsub : H.regionSet (dartRegion F.isTransverse x) ⊆ site.slidSystem.complement := by
      intro z hz
      have hzc := regionSet_subset_complement _ hz
      refine site.mem_complement_slidSystem.2 ⟨fun hh => hzc (Or.inl hh), fun hL => ?_,
        fun i _ hi => hzc (Or.inr (mem_iUnion.2 ⟨i, hi⟩))⟩
      obtain ⟨q, hq, rfl⟩ := site.slidCircle_subset hL
      obtain ⟨n, s, hs⟩ := (site.mem_slidCircle_iff hq).1 hL
      have hy := loopY_mem_Icc site.width s
      rw [show loopY site.width s = q.2 from congrArg Prod.snd hs] at hy
      rcases hy.1.eq_or_lt with h0 | h0
      · exact hzc (Or.inr (mem_iUnion.2 ⟨site.src, by
          rw [show q = (q.1, 0) from Prod.ext rfl h0.symm]; exact site.map_mem_beta_src⟩))
      have hcol : (∃ n : ℤ, |q.1 - n| < site.width) ∨ 2 < q.2 :=
        (site.column_or_high_of_mem_slidCircle hq hL).imp_right fun hor =>
          hor.resolve_left h0.ne'
      obtain ⟨d, hd, hdq⟩ := site.exists_below_of_mem F hf (by
          obtain ⟨-, u, σ, -, -, hu⟩ := hte.onEdge_over
          exact ⟨u, hu.mem_times⟩) h0 (by linarith [hy.2]) hcol hzc
      exact hbel d hd (eq_of_mem_regionSet hdq hz)
    obtain ⟨z, hz, hz'⟩ := site.exists_mem_regionSet_oldDart hf x
    refine ⟨l, ?_⟩
    rw [slideStart, dif_neg fun hb => hbel x hb rfl]
    refine subset_regionSet_of_isPreconnected ?_ hsub hz hz' hl
    rw [regionSet_eq_connectedComponentIn hz]
    exact isPreconnected_connectedComponentIn

include hte h hpoly hw in
/-- The slid system has the map after the slide. -/
theorem nonempty_iso_slide :
    Nonempty ((F.toSquareMap.slide t e h).Iso (site.slidFrame F).toSquareMap) := by
  refine ⟨⟨site.slideEquiv hte, slideEquiv_sA hte h, slideEquiv_sB hte h, slideEquiv_fA hte h,
    slideEquiv_fB hte h, fun X => ?_⟩⟩
  set M := F.toSquareMap
  set N := (site.slidFrame F).toSquareMap
  have hf := hte.hasFootBands
  -- the darts below
  have hband : ∀ x, site.IsBelow F x →
      (N.marked (site.oldDart F x) ↔ (x = e ∨ x = M.sB e) ∧ M.marked (M.fB t)) := by
    intro x hx
    have hmk : ∀ D D', (site.slidFrame F).SameFace D D' → (N.marked D ↔ N.marked D') :=
      fun D D' hDD => by
        show (∃ l, _) ↔ ∃ l, _
        rw [hDD.dartRegion_eq]
    have hfb : N.marked (site.oldDart F (H.flipDart false t)) ↔ M.marked (M.fB t) := by
      have e1 := slideStart_betaEnd hte h true true
      have e2 := marked_slideStart hte h hpoly hw
        (SquareMap.betaEnd (M := F.toSquareMap) t (true, true))
      rw [e1] at e2
      exact e2
    by_cases h12 : x = e ∨ x = M.sB e
    · rw [and_iff_right h12, ← hfb]
      rcases h12 with rfl | rfl
      exacts [hmk _ _ (sameFace_band hte h).2.1, hmk _ _ (sameFace_band hte h).2.2]
    · rw [iff_false_intro (fun hc : (x = e ∨ x = M.sB e) ∧ M.marked (M.fB t) => h12 hc.1),
        iff_false]
      push Not at h12
      rintro ⟨l, hl⟩
      exact base_notMem_stripSet l ((regionSet_strip hte hx h12.1 h12.2).1 hl)
  rcases X with x | ⟨⟨x, hx⟩, _ | _⟩
  · show N.marked (site.oldDart F x) ↔ ((x = e ∨ x = M.sB e) ∧ M.marked (M.fB t)) ∨ M.marked x
    by_cases hb : site.IsBelow F x
    · rw [hband x hb]
      exact (or_iff_left (h.not_marked_side x ((mem_side_iff hte).2 hb))).symm
    · have hne : ¬ (x = e ∨ x = M.sB e) := fun hc => hb ((mem_side_iff hte).1 (by
        rcases hc with rfl | rfl
        exacts [SquareMap.self_mem_side (M := M) _,
          (SquareMap.sB_mem_side (M := M) e).2 (SquareMap.self_mem_side (M := M) e)]))
      have := marked_slideStart hte h hpoly hw x
      rw [slideStart, dif_neg hb] at this
      rw [this]
      exact (or_iff_right fun hc => hne hc.1).symm
  · show N.marked (site.topDart hf x ((mem_side_iff hte).1 hx).fst_eq) ↔ False
    have := marked_slideStart hte h hpoly hw x
    rw [slideStart, dif_pos ((mem_side_iff hte).1 hx)] at this
    exact this.trans (iff_false_intro (h.not_marked_side x hx))
  · have hb := (mem_side_iff hte).1 hx
    show N.marked (site.slideEquiv hte (.inr (⟨x, hx⟩, true))) ↔
      (x = e ∨ x = M.sB e) ∧ M.marked (M.fB t)
    rw [← SquareMap.slide_sA_inl h hx, slideEquiv_sA hte h, ← hband x hb]
    exact N.marked_sA _

include hte h hpoly in
/-- After the slide the regions are polygons. -/
theorem hasPolygonRegions_slidSystem [Finite H.Region] (hdense : closure H.complement = univ)
    {g : ℕ} (hS : IsSurfaceOfType g 0 S) (hmk : m + 1 = g + k) (hm : 0 < m)
    (hbase : ∀ z ∉ H.alphaUnion, ∃ l, H.base l ∈ connectedComponentIn H.alphaUnionᶜ z) :
    site.slidSystem.HasPolygonRegions o := by
  have hf := hte.hasFootBands
  have hne := CurveFrame.times_nonempty (F := F) hpoly hdense
  refine CurveFrame.hasPolygonRegions_of_sameFace (F := site.slidFrame F) hS hmk hm hbase
    (fun a i => ?_) fun D D' hDD => sameFace_of_dartRegion_eq hte h hpoly hDD
  cases a
  · by_cases hi : i = site.src
    · subst hi
      obtain ⟨u, hu⟩ := hne false (site.foot false)
      have hu' : u + ((-⌊u⌋ : ℤ) : ℝ) ∈ F.times false (site.foot false) :=
        (F.times_add_int _).2 hu
      rw [Int.cast_neg, ← sub_eq_add_neg, Int.self_sub_floor] at hu'
      exact ⟨_, (site.slidTime_mem_times F (site.fract_mem_Ioo hf hu)
        ((site.mem_times_foot hf false _).1 hu')).1⟩
    · obtain ⟨u, hu⟩ := hne false i
      refine ⟨u, ?_⟩
      show (site.slidFrame F).core false i u ∈ site.slidSystem.crossings
      rw [site.slidFrame_core_of_ne F hi]
      exact (site.crossings_slidSystem _).2 (Or.inl hu)
  · obtain ⟨u, hu⟩ := hne true i
    exact ⟨u, site.mem_times_slidFrame_true.2 (Or.inl hu)⟩

end Canon.Floer.Heegaard.CurveSystem.SlideSite

end
