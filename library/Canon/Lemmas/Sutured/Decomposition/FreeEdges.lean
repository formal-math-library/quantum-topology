/-
A part of a nice domain near the frontier of the doubled region.
-/
import Canon.Lemmas.FloerAnalysis.NICE.PolygonLocal
import Canon.Lemmas.Sutured.Decomposition.NearValue

/-!
# Free edges

A part of colour `b` of a domain vanishes on the regions, inside or outside, that reach a point of
the frontier of the region on an added curve of colour `b`.  Away from the crossings this is the
vanishing at the free edges.  At a crossing of the added curve with an old one the quarters on the
two sides of the added curve have one value and those on the two sides of the old curve are inside
together, so some quarter inside has the same value.

## Main results

* `FloerAnalysis.Cells.CurvePair.Refinement.IsBounded.apply_eq_zero_of_frontier`
-/

noncomputable section

open Set Filter Metric Topology HeegaardFloer

namespace FloerAnalysis.Cells.CurvePair

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d n : ℕ}
  {P : CurvePair S n}

/-- Near a crossing the points off the curves lie in its quarters. -/
theorem eventually_exists_mem_quarter (p : P.Crossing) :
    ∀ᶠ r in 𝓝 (p : S), r ∈ P.off → ∃ j, r ∈ P.quarter (p, j) := by
  set F := P.frame p
  have hps : (p : S) ∈ F.chart.source :=
    mem_of_eq_of_mem F.symm_zero.symm (F.chart.map_target (F.target_eq ▸ mem_ball_self one_pos))
  filter_upwards [F.chart.open_source.mem_nhds hps] with r hr hro
  have hz : F.chart r ∈ ball (0 : ℂ) 1 := F.target_eq ▸ F.chart.map_source hr
  obtain ⟨h1, h2⟩ := F.mem_union_iff _ hz
  rw [F.chart.left_inv hr] at h1 h2
  obtain ⟨j, hj⟩ := Manifold3.exists_mem_sector (mem_ball_zero_iff.1 hz)
    (fun h => P.mem_off_iff.1 hro true (h2.2 h)) fun h => P.mem_off_iff.1 hro false (h1.2 h)
  exact ⟨j, _, hj, F.chart.left_inv hr⟩

namespace Refinement.IsBounded

variable {P₀ : CurvePair S d} {W Reg : Set S} {R : Refinement P₀ P W} (hR : R.IsBounded Reg)
include hR

/-- A quarter whose curve is old has the quarter beside it on the same side of the region. -/
theorem mem_iff_sub_one {e : P.Dart} (he : ¬ R.IsExtra e) :
    P.cornerPoint e ∈ Reg ↔ P.cornerPoint (e.1, e.2 - 1) ∈ Reg := by
  rw [hR.mem_iff_of_cornerRegion_eq (P.cornerRegion_sub_one e)]
  refine ⟨fun h => by_contra fun h' => he (hR.isExtra_of_border h h'),
    fun h => by_contra fun h' => he ?_⟩
  exact (hR.layout.extra_flip e).1 (hR.isExtra_of_border h ((P.flipDart_flipDart e).symm ▸ h'))

/-- Some quarter at a point of the region is inside. -/
theorem exists_mem_cornerPoint {p : P.Crossing} (hp : (p : S) ∈ Reg) :
    ∃ j, P.cornerPoint (p, j) ∈ Reg := by
  obtain ⟨s, hs, hsq⟩ := ((mem_closure_iff_frequently.1 (hR.subset_closure_interior hp)
    ).and_eventually (P.eventually_exists_mem_quarter p).eventually_nhds).exists
  obtain ⟨r, hro, hr, hri⟩ := ((mem_closure_iff_frequently.1 (P.dense_off s)).and_eventually
    (hsq.and (isOpen_interior.mem_nhds hs))).exists
  obtain ⟨j, hj⟩ := hr hro
  exact ⟨j, (hR.mem_iff_of_mem_regionOf (P.cornerPoint_mem_off _)
    (P.quarter_subset_cornerRegion _ hj)).1 (interior_subset hri)⟩

/-- **Zero at the free edges from both sides.**  A part of colour `b` vanishes on every region
with, in its closure, a point of the frontier on an added curve of colour `b`. -/
theorem apply_eq_zero_of_frontier {f : S → ℤ} (hf : P₀.IsRegionConstant f) {b : Bool}
    (hpart : hR.layout.IsPart b (hR.layout.restrict (P.dartValue f))) (hfW : ∀ q ∈ W, f q = 0)
    {r q : S} (hr : r ∈ P.off) (hq : q ∈ frontier Reg) (hqr : q ∈ closure (P.regionOf r))
    (hqb : q ∈ P.union b) (hqb₀ : q ∉ P₀.union b) : f r = 0 := by
  by_cases hrin : r ∈ Reg
  · exact hR.apply_eq_zero_of_closure hf hpart hfW hr hrin hqr hqb hqb₀
  by_cases hoff : q ∈ P₀.off
  · obtain ⟨s, hs, hsn⟩ := ((mem_closure_iff_frequently.1 hqr).and_eventually
      ((P₀.isOpen_regionOf q).mem_nhds (mem_connectedComponentIn hoff))).exists
    rw [← (R.isRegionConstant hf) r hr s hs, hf q hoff s hsn]
    exact hR.apply_eq_zero_of_free hf hpart hfW hq hoff hqb
  have hc : q ∈ P₀.union (!b) := by
    by_contra h
    refine hoff (P₀.mem_off_iff.2 fun c hc => ?_)
    by_cases hcb : c = b
    · exact hqb₀ (hcb ▸ hc)
    · exact h (Bool.eq_not.2 hcb ▸ hc)
  have hX : q ∈ P.crossings := by
    cases b
    exacts [⟨hqb, R.union_subset _ hc⟩, ⟨R.union_subset _ hc, hqb⟩]
  set p : P.Crossing := ⟨q, hX⟩
  -- at the crossing the curve of the family `b` is added and the other is old
  have hext : ∀ j, R.IsExtra (p, j) ↔ P.family (p, j) = b := fun j => by
    have hpath : P.path (P.family (p, j)) (P.curveIndex (p, j)) (P.angleOf (p, j)) = q :=
      P.path_angleOf (p, j)
    refine ⟨fun h => by_contra fun hne => R.notMem_union_of_notMem_range h
      (P.angleOf (p, j)) ?_, fun hj => ?_⟩
    · rw [hpath, Bool.eq_not.2 hne]; exact hc
    · rintro ⟨i, hi⟩
      rw [← hj] at hqb₀
      exact hqb₀ (mem_iUnion.2 ⟨i, by rw [← R.curve_eq, hi]; exact ⟨_, hpath⟩⟩)
  -- a quarter with the value at `r`
  obtain ⟨s, hs, hsq⟩ := ((mem_closure_iff_frequently.1 hqr).and_eventually
    (P.eventually_exists_mem_quarter p)).exists
  obtain ⟨j, hj⟩ := hsq (connectedComponentIn_subset _ _ hs)
  have hval : P.dartValue f (p, j) = f r := by
    rw [dartValue, ← (R.isRegionConstant hf) r hr s hs]
    exact ((R.isRegionConstant hf) _ (P.cornerPoint_mem_off _) s
      (P.quarter_subset_cornerRegion _ hj)).symm
  -- one inside
  obtain ⟨k, hk, hin⟩ : ∃ k, P.dartValue f (p, k) = f r ∧ P.cornerPoint (p, k) ∈ Reg := by
    obtain ⟨i, hi⟩ := hR.exists_mem_cornerPoint (p := p) (hR.isClosed.frontier_subset hq)
    have hadd : ∀ l : ZMod 4, P.family (p, l) = b →
        P.dartValue f (p, l - 1) = P.dartValue f (p, l) := fun l hl =>
      R.dartValue_sub_one hf (e := (p, l)) ((hext l).2 hl)
    have hold : ∀ l : ZMod 4, P.family (p, l) ≠ b →
        (P.cornerPoint (p, l) ∈ Reg ↔ P.cornerPoint (p, l - 1) ∈ Reg) := fun l hl =>
      hR.mem_iff_sub_one fun h => hl ((hext l).1 h)
    have hfam : ∀ l : ZMod 4, P.family (p, l + 1) = !P.family (p, l) := fun l =>
      endFamily_add_one l
    have hcases : ∀ a l : ZMod 4, l = a ∨ l = a + 1 ∨ l = a - 1 ∨ l = a + 1 + 1 := by decide
    have htwo : ∀ a : ZMod 4, a + 1 + 1 = a - 1 - 1 := by decide
    have hstep : ∀ a : ZMod 4, i = a ∨ i = a + 1 ∨ i = a - 1 ∨ i = a + 1 + 1 := (hcases · i)
    by_cases hjb : P.family (p, j) = b
    · -- the curve before the quarter is added, the one after it old
      have h1 := hold (j + 1) (by rw [hfam, hjb]; cases b <;> simp)
      have h2 := hold (j - 1) (by
        have := hfam (j - 1); rw [sub_add_cancel, hjb] at this
        rw [this]; cases P.family (p, j - 1) <;> simp)
      simp only [add_sub_cancel_right] at h1
      rcases hstep j with rfl | rfl | rfl | h
      · exact ⟨_, hval, hi⟩
      · exact ⟨_, hval, h1.1 hi⟩
      · exact ⟨_, (hadd j hjb).trans hval, hi⟩
      · refine ⟨_, (hadd j hjb).trans hval, h2.2 ?_⟩
        rwa [h, htwo] at hi
    · have hb1 : P.family (p, j + 1) = b := by rw [hfam, Bool.eq_not.2 hjb, Bool.not_not]
      have ha := hadd (j + 1) hb1
      simp only [add_sub_cancel_right] at ha
      have h1 := hold j hjb
      have h2 := hold (j + 1 + 1) (by rw [hfam, hb1]; cases b <;> simp)
      simp only [add_sub_cancel_right] at h2
      rcases hstep j with rfl | rfl | rfl | rfl
      · exact ⟨_, hval, hi⟩
      · exact ⟨_, ha.symm.trans hval, hi⟩
      · exact ⟨_, hval, h1.2 hi⟩
      · exact ⟨_, ha.symm.trans hval, h2.1 hi⟩
  rw [← hk]
  exact hR.apply_eq_zero_of_closure hf hpart hfW (P.cornerPoint_mem_off _) hin
    (P.mem_closure_cornerRegion (p, k)) hqb hqb₀

end Refinement.IsBounded

end FloerAnalysis.Cells.CurvePair
