/-
The values at the corners of a crossing under a holomorphic sheet.
-/
import Canon.Lemmas.FloerAnalysis.NICE.CellsDomain
import Canon.Lemmas.Sutured.Decomposition.SheetEuler

/-!
# Corners under a sheet

The values at the four corners of a crossing can be read in every frame there, not only in the
chosen one.  A holomorphic partial homeomorphism that carries the curves of one pair to those of
another along their parametrisations pulls a frame back to a frame.  So the corners of a crossing
on a sheet of the decomposed surface have the values of the crossing below, end by end, and the
two have the same point measure.

## Main results

* `FloerAnalysis.Cells.CurvePair.Frame.dartValue_eq`: the values in any frame.
* `FloerAnalysis.Sheet.exists_frame`: the pulled back frame.
* `FloerAnalysis.Sheet.dartValue_eq`: the values at the corners on a sheet.
-/

noncomputable section

open Set Filter Metric Topology HeegaardFloer HeegaardFloer.CurveFamily
open scoped Manifold ContDiff

namespace FloerAnalysis.Cells.CurvePair

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {P : CurvePair S d}

namespace Frame

variable {p : S} (F : P.Frame p)

omit [RiemannSurface S] in
/-- The quarters of a frame are off the curves. -/
theorem sector_subset_off (j : ZMod 4) : F.chart.symm '' sector j ⊆ P.off := by
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨h1, h2⟩ := F.mem_union_iff z (Manifold3.sector_subset_ball j hz)
  rw [P.mem_off_iff, Bool.forall_bool, h1, h2]
  exact ⟨Manifold3.im_ne_zero_of_mem_sector hz, Manifold3.re_ne_zero_of_mem_sector hz⟩

omit [RiemannSurface S] in
/-- A function constant on regions has one value on each quarter of a frame. -/
theorem apply_eq_middle {f : S → ℤ} (hf : P.IsRegionConstant f) {j : ZMod 4} {z : ℂ}
    (hz : z ∈ sector j) :
    f (F.chart.symm z) = f (F.chart.symm ((1 + Complex.I) / 2 * dir j)) := by
  have hm : (1 + Complex.I) / 2 * dir j ∈ sector j := CornerChart.middle_mem_sector j
  have hpre : IsPreconnected (F.chart.symm '' sector j) :=
    (Manifold3.convex_sector j).isPreconnected.image _
      (F.chart.continuousOn_symm.mono (F.target_eq ▸ Manifold3.sector_subset_ball j))
  exact hf _ (F.sector_subset_off j ⟨_, hm, rfl⟩) _ (hpre.subset_connectedComponentIn
    ⟨_, hm, rfl⟩ (F.sector_subset_off j) ⟨z, hz, rfl⟩)

/-- **The corners in any frame.**  The value at a corner of a crossing is the value at the middle
of the quarter with its number in any frame there. -/
theorem dartValue_eq {f : S → ℤ} (hf : P.IsRegionConstant f) {p : P.Crossing}
    (F : P.Frame (p : S)) (j : ZMod 4) :
    P.dartValue f (p, j) = f (F.chart.symm ((1 + Complex.I) / 2 * dir j)) := by
  have key : ∀ i : ZMod 4, endFamily i = false → ∀ v,
      P.dartValue f (if v = P.forward (p, i) then (p, i) else (p, i - 1)) =
        f (F.chart.symm ((1 + Complex.I) / 2 *
          dir (if v = endForward F.sign i then i else i - 1))) := by
    intro i hi v
    have hv : P.forward (p, i) = endForward F.sign i := by
      rcases Manifold3.quarter_cases i with rfl | rfl | rfl | rfl <;>
        first | rfl | simp [endFamily] at hi
    have hfam : P.family (p, i) = false := hi
    have hP := P.path_angleOf (p, i)
    rw [hfam] at hP
    obtain ⟨hidx, hexp⟩ := P.eq_of_path_eq (hP.trans (F.path_angle false).symm)
    obtain ⟨u, h1, hu⟩ := ((hf.eventually_sidePoint (p, i) v).and
      (Ioo_mem_nhdsGT F.radius_pos)).exists
    obtain ⟨ε, h3, h4⟩ := (h1.and (F.eventually_mem_sector i hu v)).exists
    rw [hfam, hidx, hv] at h3
    rw [hi] at h4
    obtain ⟨z, hz, hzq⟩ := h4
    rw [hv, ← h3, ← F.apply_eq_middle hf hz, hzq]
    simp only [sidePoint, Circle.exp_add, hexp]
  have h0 := key 0 rfl
  have h2 := key 2 rfl
  have e1 : (2 : ZMod 4) ≠ 0 := by decide
  rcases Manifold3.quarter_cases j with rfl | rfl | rfl | rfl
  · simpa [forward, endForward] using h0 true
  · simpa [forward, endForward, e1, show (2 : ZMod 4) - 1 = 1 from rfl] using h2 true
  · simpa [forward, endForward, e1] using h2 false
  · simpa [forward, endForward, show (0 : ZMod 4) - 1 = 3 from rfl] using h0 false

end Frame

end FloerAnalysis.Cells.CurvePair

namespace FloerAnalysis.Sheet

open FloerAnalysis.Cells FloerAnalysis.Cells.CurvePair

variable {S S' : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] {d d' : ℕ}
  {P : CurvePair S d} {P' : CurvePair S' d'}

/-- A holomorphic sheet: it and its inverse are differentiable in the holomorphic charts. -/
def IsHolomorphic (h : OpenPartialHomeomorph S' S) : Prop :=
  ∀ q ∈ h.source, ∃ k : ℂ, k ≠ 0 ∧
    HasDerivAt (chartAt ℂ (h q) ∘ h ∘ (chartAt ℂ q).symm) k (chartAt ℂ q q)

omit [RiemannSurface S] [RiemannSurface S'] in
/-- A sheet followed by a positive chart is a positive chart. -/
theorem IsHolomorphic.isPositive_trans {h : OpenPartialHomeomorph S' S} (hh : IsHolomorphic h)
    {χ : OpenPartialHomeomorph S ℂ} (hχ : IsPositive χ) : IsPositive (h.trans χ) := by
  intro q hq
  simp only [OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage] at hq
  obtain ⟨k, hk, hkd⟩ := hh q hq.1
  obtain ⟨L, hL, hLpos⟩ := hχ (h q) hq.2
  set κ := chartAt ℂ q
  set κ' := chartAt ℂ (h q)
  refine ⟨L.comp ((ContinuousLinearMap.toSpanSingleton ℂ k).restrictScalars ℝ), ?_, ?_⟩
  · have hcomp := HasFDerivAt.comp (κ q) (g := χ ∘ κ'.symm) (f := κ' ∘ h ∘ κ.symm)
      (g' := L) (by simpa [κ.left_inv (mem_chart_source ℂ q)] using hL)
      (hkd.hasFDerivAt.restrictScalars ℝ)
    refine hcomp.congr_of_eventuallyEq ?_
    have hev : ∀ᶠ z in 𝓝 (κ q), κ.symm z ∈ h.source ∧ h (κ.symm z) ∈ κ'.source := by
      have hc : ContinuousAt κ.symm (κ q) :=
        κ.continuousAt_symm (κ.map_source (mem_chart_source ℂ q))
      have hq0 : κ.symm (κ q) = q := κ.left_inv (mem_chart_source ℂ q)
      refine Filter.Eventually.and
        (hc.preimage_mem_nhds (h.open_source.mem_nhds (by rw [hq0]; exact hq.1))) ?_
      refine (ContinuousAt.comp (g := h) ?_ hc).preimage_mem_nhds
        (κ'.open_source.mem_nhds (by
          show h (κ.symm (κ q)) ∈ κ'.source
          rw [hq0]; exact mem_chart_source ℂ _))
      rw [hq0]
      exact h.continuousAt hq.1
    filter_upwards [hev] with z hz
    simp only [OpenPartialHomeomorph.coe_trans, Function.comp_apply]
    rw [κ'.left_inv hz.2]
  · rw [area_comp]
    exact mul_pos hLpos (area_mul_pos hk)

variable {h : OpenPartialHomeomorph S' S} (hh : IsHolomorphic h)
  (hc : CarriesCurves h (P.circles false) (P.circles true) (P'.circles false) (P'.circles true))
  {ι : Bool → Fin d → Fin d'}
  (hpath : ∀ c i θ, P.path c i θ ∈ h.target → h.symm (P.path c i θ) = P'.path c (ι c i) θ)
include hh hc hpath

omit [RiemannSurface S] [RiemannSurface S'] in
/-- **The pulled back frame.**  A frame at the image of a point of the source gives one at the
point, the shrunk chart followed by the sheet. -/
theorem exists_frame {q : S'} (hq : q ∈ h.source) (F : P.Frame (h q)) :
    ∃ F' : P'.Frame q, ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ z ∈ ball (0 : ℂ) 1,
      F'.chart.symm z ∈ h.source ∧ h (F'.chart.symm z) = F.chart.symm ((r : ℂ) * z) := by
  set Θ := h.trans F.chart
  have h0 : (0 : ℂ) ∈ Θ.target := by
    simp only [Θ, OpenPartialHomeomorph.trans_target, mem_inter_iff, mem_preimage]
    refine ⟨by rw [F.target_eq]; exact mem_ball_self one_pos, ?_⟩
    rw [F.symm_zero]
    exact h.map_source hq
  obtain ⟨ρ, hρ, hρ1, χ, hχ, htgt, -, hmap⟩ :=
    (hh.isPositive_trans F.isPositive).exists_unit h0 (N := univ) univ_mem one_pos
  have hval : ∀ z ∈ ball (0 : ℂ) 1, χ.symm z ∈ h.source ∧
      h (χ.symm z) = F.chart.symm ((ρ : ℂ) * z) ∧
      χ.symm z = h.symm (F.chart.symm ((ρ : ℂ) * z)) ∧ (ρ : ℂ) * z ∈ ball (0 : ℂ) 1 := by
    intro z hz
    obtain ⟨ht, he⟩ := hmap z hz
    simp only [OpenPartialHomeomorph.trans_target, mem_inter_iff, mem_preimage] at ht
    rw [F.target_eq] at ht
    rw [he]
    exact ⟨h.map_target ht.2, h.right_inv ht.2, rfl, ht.1⟩
  refine ⟨{
    index := fun c => ι c (F.index c)
    angle := F.angle
    chart := χ
    radius := F.radius * ρ
    sign := F.sign
    radius_pos := mul_pos F.radius_pos hρ
    radius_lt_one := lt_of_le_of_lt (mul_le_of_le_one_right F.radius_pos.le hρ1) F.radius_lt_one
    isPositive := hχ
    target_eq := htgt
    symm_zero := ?_
    path_angle := fun c => ?_
    symm_dir := fun j s hs => ?_
    mem_union_iff := fun z hz => ?_ }, ρ, hρ, hρ1, fun z hz => ⟨(hval z hz).1, (hval z hz).2.1⟩⟩
  · rw [(hval 0 (mem_ball_self one_pos)).2.2.1, mul_zero, F.symm_zero, h.left_inv hq]
  · rw [← hpath, F.path_angle, h.left_inv hq]
    rw [F.path_angle]
    exact h.map_source hq
  · have hz : (s : ℂ) * dir j ∈ ball (0 : ℂ) 1 := by
      simpa [dir] using hs
    obtain ⟨hsrc, heq, hsym, hb⟩ := hval _ hz
    have hs' : |ρ * s| < 1 := by
      rw [abs_mul, abs_of_pos hρ]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg s) hρ1) hs
    have hFs : F.chart.symm ((ρ : ℂ) * ((s : ℂ) * dir j)) = P.path (endFamily j)
        (F.index (endFamily j))
        (F.angle (endFamily j) + F.radius * (sgn (endForward F.sign j) * (ρ * s))) := by
      rw [← mul_assoc, ← Complex.ofReal_mul, F.symm_dir j _ hs']
    rw [hsym, hFs, hpath _ _ _ (by rw [← hFs, ← heq]; exact h.map_source hsrc)]
    congr 1
    ring
  · obtain ⟨hsrc, heq, -, hb⟩ := hval z hz
    obtain ⟨h1, h2⟩ := F.mem_union_iff _ hb
    refine ⟨(hc.fst _ hsrc).trans ?_, (hc.snd _ hsrc).trans ?_⟩ <;> rw [heq]
    · exact h1.trans (by simp [hρ.ne'])
    · exact h2.trans (by simp [hρ.ne'])

/-- **The corners on a sheet.**  At a crossing in the source a function that is the pullback on
the source has at each corner the value of the function at the corner below. -/
theorem dartValue_eq {f : S → ℤ} {f' : S' → ℤ} (hf : P.IsRegionConstant f)
    (hf' : P'.IsRegionConstant f') {p' : P'.Crossing} (hp : (p' : S') ∈ h.source) {p : P.Crossing}
    (hpp : h (p' : S') = (p : S)) (heq : ∀ q ∈ h.source ∩ P'.off, f' q = f (h q)) (j : ZMod 4) :
    P'.dartValue f' (p', j) = P.dartValue f (p, j) := by
  obtain ⟨F', r, hr, hr1, hF'⟩ := exists_frame hh hc hpath hp (hpp ▸ P.frame p)
  have hm : (1 + Complex.I) / 2 * dir j ∈ sector j := CornerChart.middle_mem_sector j
  obtain ⟨hs, he⟩ := hF' _ (Manifold3.sector_subset_ball j hm)
  rw [F'.dartValue_eq hf' j, heq _ ⟨hs, F'.sector_subset_off j ⟨_, hm, rfl⟩⟩, he]
  rw [(hpp ▸ P.frame p : P.Frame (h (p' : S'))).apply_eq_middle hf
    (Manifold3.smul_mem_sector hm hr hr1)]
  have key : ∀ (q : S) (hq : q = (p : S)) (G : P.Frame q),
      P.dartValue f (p, j) = f (G.chart.symm ((1 + Complex.I) / 2 * dir j)) := by
    rintro q rfl G
    exact G.dartValue_eq hf j
  exact (key _ hpp _).symm

/-- The point measure at a crossing on a sheet is that below. -/
theorem pointMeasureAt_eq {f : S → ℤ} {f' : S' → ℤ} (hf : P.IsRegionConstant f)
    (hf' : P'.IsRegionConstant f') {p' : P'.Crossing} (hp : (p' : S') ∈ h.source) {p : P.Crossing}
    (hpp : h (p' : S') = (p : S)) (heq : ∀ q ∈ h.source ∩ P'.off, f' q = f (h q)) :
    pointMeasureAt (P'.circles false) (P'.circles true) f' (p' : S') =
      pointMeasureAt (P.circles false) (P.circles true) f (p : S) := by
  rw [CurvePair.pointMeasureAt_eq hf', CurvePair.pointMeasureAt_eq hf,
    Finset.sum_congr rfl fun j _ => dartValue_eq hh hc hpath hf hf' hp hpp heq j]

end FloerAnalysis.Sheet
