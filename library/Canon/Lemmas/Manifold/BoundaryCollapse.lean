import Mathlib.Analysis.Convex.Gauge
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Pushing a neighbourhood of the boundary into the boundary

A compact manifold with corners has a homotopy from the identity that fixes the boundary and
carries a neighbourhood of it into the boundary.

## Main results

* `Manifold.exists_boundary_collapse`: the homotopy.
-/

open Set Topology
open scoped Manifold

noncomputable section

namespace Manifold

section Convex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E}

/-- Near a boundary point of a closed convex set the points can be pushed into the boundary, away
from an interior point. -/
theorem exists_push_frontier (hC : Convex ℝ C) (hCc : IsClosed C) (hCi : (interior C).Nonempty)
    {p : E} (hp : p ∈ frontier C) {r : ℝ} (hr : 0 < r) :
    ∃ h : unitInterval × E → E, Continuous h ∧ (∀ v ∈ C, h (0, v) = v) ∧
      (∀ t, ∀ v ∈ C, h (t, v) ∈ C) ∧ (∀ t, ∀ v ∈ frontier C, h (t, v) = v) ∧
      (∀ t, ∀ v ∈ C, r ≤ dist v p → h (t, v) = v) ∧
      (∀ t, ∀ v ∈ C, dist v p < r → dist (h (t, v)) p < 2 * r) ∧
      ∃ U ∈ 𝓝 p, ∀ v ∈ U ∩ C, h (1, v) ∈ frontier C := by
  obtain ⟨q, hq⟩ := hCi
  let K : Set E := Homeomorph.addRight q ⁻¹' C
  have hK : Convex ℝ K := hC.translate_preimage_left q
  have hK0 : K ∈ 𝓝 0 := (Homeomorph.addRight q).continuous.continuousAt.preimage_mem_nhds
    (by simpa using mem_interior_iff_mem_nhds.1 hq)
  let g : E → ℝ := fun v => gauge K (v - q)
  have hg : Continuous g := (continuous_gauge hK hK0).comp (continuous_id.sub continuous_const)
  have hgC : ∀ v, g v ≤ 1 ↔ v ∈ C := fun v => by
    rw [gauge_le_one_iff_mem_closure hK hK0,
      (hCc.preimage (Homeomorph.addRight q).continuous).closure_eq]
    simp
  have hgF : ∀ v, g v = 1 ↔ v ∈ frontier C := fun v => by
    rw [gauge_eq_one_iff_mem_frontier hK hK0, ← Homeomorph.preimage_frontier]
    simp
  have hd : 0 < dist p q + r := by positivity
  let χ : E → ℝ := fun v => r / (dist p q + r) * max 0 (1 - dist v p / r)
  have hχ : Continuous χ := continuous_const.mul (continuous_const.max
    (continuous_const.sub ((continuous_id.dist continuous_const).div_const r)))
  have hχ0 : ∀ v, 0 ≤ χ v := fun v => mul_nonneg (by positivity) (le_max_left _ _)
  have hχr : ∀ v, r ≤ dist v p → χ v = 0 := fun v hv => by
    have : 1 - dist v p / r ≤ 0 := sub_nonpos.2 ((one_le_div hr).2 hv)
    simp [χ, max_eq_left this]
  have hχd : ∀ v, χ v ≤ r / (dist p q + r) := fun v =>
    mul_le_of_le_one_right (by positivity) (max_le zero_le_one (sub_le_self _ (by positivity)))
  let m : unitInterval × E → ℝ := fun z => 1 + z.1 * χ z.2
  have hm : Continuous m := continuous_const.add
    ((continuous_subtype_val.comp continuous_fst).mul (hχ.comp continuous_snd))
  have hm1 : ∀ z, 1 ≤ m z := fun z => le_add_of_nonneg_right (mul_nonneg z.1.2.1 (hχ0 _))
  let c : unitInterval × E → ℝ := fun z => m z / max 1 (m z * g z.2)
  have hc : Continuous c := hm.div (continuous_const.max (hm.mul (hg.comp continuous_snd)))
    fun z => (zero_lt_one.trans_le (le_max_left _ _)).ne'
  have hc1 : ∀ t, ∀ v ∈ C, 1 ≤ c (t, v) := fun t v hv => (one_le_div (by positivity)).2
    (max_le (hm1 _) (mul_le_of_le_one_right (by linarith [hm1 (t, v)]) ((hgC v).2 hv)))
  have hcm : ∀ z, c z ≤ m z := fun z => div_le_self (by linarith [hm1 z]) (le_max_left _ _)
  have hc0 : ∀ z, 0 ≤ c z := fun z => div_nonneg (by linarith [hm1 z]) (by positivity)
  have hgc : ∀ z : unitInterval × E,
      g (q + c z • (z.2 - q)) = m z * g z.2 / max 1 (m z * g z.2) := fun z => by
    show gauge K _ = _
    rw [add_sub_cancel_left, gauge_smul_of_nonneg (hc0 _), smul_eq_mul, div_mul_eq_mul_div]
  have hfix : ∀ z : unitInterval × E, c z = 1 → q + c z • (z.2 - q) = z.2 := fun z hz => by
    rw [hz, one_smul, add_sub_cancel]
  refine ⟨fun z => q + c z • (z.2 - q), continuous_const.add (hc.smul
    (continuous_snd.sub continuous_const)), fun v hv => hfix _ ?_, fun t v hv => ?_,
    fun t v hv => hfix _ ?_, fun t v hv hvr => hfix _ ?_, fun t v hv hvr => ?_, ?_⟩
  · simp [c, m, (hgC v).2 hv]
  · exact (hgC _).1 ((hgc _).trans_le ((div_le_one (by positivity)).2 (le_max_right _ _)))
  · simp only [c, (hgF v).2 hv, mul_one, max_eq_right (hm1 _)]
    exact div_self (by linarith [hm1 (t, v)])
  · simp [c, m, hχr v hvr, (hgC v).2 hv]
  · have h1 : dist (q + c (t, v) • (v - q)) v = (c (t, v) - 1) * dist v q := by
      rw [dist_eq_norm, dist_eq_norm, show q + c (t, v) • (v - q) - v = (c (t, v) - 1) • (v - q) by
        rw [sub_smul, one_smul]; abel, norm_smul, Real.norm_of_nonneg (by linarith [hc1 t v hv])]
    have h2 : c (t, v) - 1 ≤ r / (dist p q + r) := (sub_le_iff_le_add'.2 (hcm _)).trans
      ((mul_le_of_le_one_left (hχ0 v) t.2.2).trans (hχd v))
    have h3 : (c (t, v) - 1) * dist v q ≤ r / (dist p q + r) * (dist p q + r) :=
      mul_le_mul h2 (by linarith [dist_triangle v p q]) dist_nonneg (by positivity)
    rw [div_mul_cancel₀ _ hd.ne'] at h3
    linarith [dist_triangle (q + c (t, v) • (v - q)) v p]
  · refine ⟨{v | 1 < m (1, v) * g v}, (isOpen_lt continuous_const ((hm.comp
      (continuous_const.prodMk continuous_id)).mul hg)).mem_nhds ?_, fun v hv => (hgF _).1 ?_⟩
    · have h1 : 0 < χ p := by simp [χ]; positivity
      simpa [m, (hgF p).2 hp] using h1
    · have h1 : 1 < m (1, v) * g v := hv.1
      rw [hgc, max_eq_right h1.le]
      exact div_self (by linarith)

end Convex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold J 1 M]

/-- A point is a boundary point exactly when a chart carries it to the boundary of the model. -/
theorem isBoundaryPoint_iff_extChartAt {p x : M} (hx : x ∈ (extChartAt J p).source) :
    J.IsBoundaryPoint x ↔ extChartAt J p x ∈ frontier (range J) := by
  have hx' : x ∈ (chartAt H p).source := extChartAt_source J p ▸ hx
  have hr : extChartAt J p x ∈ range J := mem_range_self _
  rw [J.isBoundaryPoint_iff_not_isInteriorPoint,
    J.isInteriorPoint_iff_of_mem_atlas one_ne_zero (chart_mem_atlas H p) hx',
    J.isClosed_range.frontier_eq, Set.mem_sdiff, and_iff_right hr, not_iff_not]
  exact ⟨fun h => (chartAt H p).interior_extend_target_subset_interior_range h,
    fun h => (chartAt H p).mem_interior_extend_target ((chartAt H p).map_source hx') h⟩

variable [FiniteDimensional ℝ E] [T2Space M]

/-- Near a boundary point a homotopy that fixes the boundary carries all points into the
boundary. -/
theorem exists_local_boundary_collapse {p : M} (hp : p ∈ J.boundary M) :
    ∃ G : C(unitInterval × M, M), (∀ x, G (0, x) = x) ∧ (∀ t, ∀ x ∈ J.boundary M, G (t, x) = x) ∧
      ∃ U ∈ 𝓝 p, ∀ x ∈ U, G (1, x) ∈ J.boundary M := by
  classical
  let φ := extChartAt J p
  have hφ : ∀ x, φ x ∈ range J := fun x => mem_range_self _
  obtain ⟨ε, hε, hεt⟩ := Metric.mem_nhdsWithin_iff.1 (extChartAt_target_mem_nhdsWithin (I := J) p)
  obtain ⟨h, hc, h0, hC, hF, hr, h2r, V, hV, hVF⟩ := exists_push_frontier J.convex_range
    J.isClosed_range J.nonempty_interior ((isBoundaryPoint_iff_extChartAt
      (mem_extChartAt_source p)).1 hp) (half_pos hε)
  have hmem : ∀ t, ∀ x ∈ φ.source, h (t, φ x) ∈ φ.target := fun t x hx => by
    rcases lt_or_ge (dist (φ x) (φ p)) (ε / 2) with h1 | h1
    · exact hεt ⟨(h2r t _ (hφ x) h1).trans_eq (mul_div_cancel₀ _ two_ne_zero), hC t _ (hφ x)⟩
    · exact (hr t _ (hφ x) h1).symm ▸ φ.map_source hx
  let G : unitInterval × M → M := fun z => if z.2 ∈ φ.source then φ.symm (h (z.1, φ z.2)) else z.2
  have hGs : ∀ t, ∀ x ∈ φ.source, G (t, x) = φ.symm (h (t, φ x)) := fun t x hx => if_pos hx
  have hGn : ∀ t, ∀ x ∉ φ.source, G (t, x) = x := fun t x hx => if_neg hx
  have hG : Continuous G := continuous_iff_continuousAt.2 fun ⟨t, x⟩ => by
    by_cases hx : x ∈ φ.source
    · have hs : univ ×ˢ φ.source ∈ 𝓝 (t, x) :=
        prod_mem_nhds Filter.univ_mem ((isOpen_extChartAt_source p).mem_nhds hx)
      have h1 : ContinuousOn (fun z : unitInterval × M => φ.symm (h (z.1, φ z.2)))
          (univ ×ˢ φ.source) := (continuousOn_extChartAt_symm p).comp
        (hc.comp_continuousOn (continuousOn_fst.prodMk
          ((continuousOn_extChartAt p).comp continuousOn_snd fun z hz => hz.2)))
        fun z hz => hmem z.1 z.2 hz.2
      exact (h1.continuousAt hs).congr (Filter.eventually_of_mem hs fun z hz =>
        (hGs z.1 z.2 hz.2).symm)
    · have hA : IsCompact (φ.symm '' (Metric.closedBall (φ p) (ε / 2) ∩ range J)) :=
        ((isCompact_closedBall _ _).inter_right J.isClosed_range).image_of_continuousOn
          ((continuousOn_extChartAt_symm p).mono fun v hv => hεt
            ⟨(Metric.mem_closedBall.1 hv.1).trans_lt (half_lt_self hε), hv.2⟩)
      have hxA : x ∉ φ.symm '' (Metric.closedBall (φ p) (ε / 2) ∩ range J) := by
        rintro ⟨v, hv, rfl⟩
        exact hx (φ.map_target (hεt
          ⟨(Metric.mem_closedBall.1 hv.1).trans_lt (half_lt_self hε), hv.2⟩))
      refine continuousAt_snd.congr (Filter.eventually_of_mem (prod_mem_nhds Filter.univ_mem
        (hA.isClosed.isOpen_compl.mem_nhds hxA)) fun z hz => ?_)
      by_cases hz' : z.2 ∈ φ.source
      · have h1 : ε / 2 ≤ dist (φ z.2) (φ p) := le_of_not_ge fun h1 =>
          hz.2 ⟨φ z.2, ⟨h1, hφ _⟩, φ.left_inv hz'⟩
        exact ((hGs z.1 z.2 hz').trans ((congrArg φ.symm (hr _ _ (hφ _) h1)).trans
          (φ.left_inv hz'))).symm
      · exact (hGn z.1 z.2 hz').symm
  refine ⟨⟨G, hG⟩, fun x => ?_, fun t x hx => ?_, φ.source ∩ φ ⁻¹' V, ?_, fun x hx => ?_⟩
  · by_cases hx : x ∈ φ.source
    · exact (hGs 0 x hx).trans ((congrArg φ.symm (h0 _ (hφ x))).trans (φ.left_inv hx))
    · exact hGn 0 x hx
  · by_cases hx' : x ∈ φ.source
    · exact (hGs t x hx').trans ((congrArg φ.symm (hF t _ ((isBoundaryPoint_iff_extChartAt hx').1
        hx))).trans (φ.left_inv hx'))
    · exact hGn t x hx'
  · exact Filter.inter_mem (extChartAt_source_mem_nhds p)
      ((continuousAt_extChartAt p).preimage_mem_nhds hV)
  · refine (isBoundaryPoint_iff_extChartAt (p := p) ?_).2 ?_
    · show G (1, x) ∈ φ.source
      exact hGs 1 x hx.1 ▸ φ.map_target (hmem 1 x hx.1)
    · show φ (G (1, x)) ∈ _
      rw [hGs 1 x hx.1, φ.right_inv (hmem 1 x hx.1)]
      exact hVF _ ⟨hx.2, hφ x⟩

/-- **A neighbourhood of the boundary of a compact manifold with corners can be pushed into the
boundary**, by a homotopy from the identity that fixes the boundary. -/
theorem exists_boundary_collapse [CompactSpace M] :
    ∃ G : C(unitInterval × M, M), (∀ x, G (0, x) = x) ∧ (∀ t, ∀ x ∈ J.boundary M, G (t, x) = x) ∧
      ∃ N, IsOpen N ∧ J.boundary M ⊆ N ∧ ∀ x ∈ N, G (1, x) ∈ J.boundary M := by
  have key := (J.isClosed_boundary (M := M) (n := 1) one_ne_zero).isCompact.induction_on
    (p := fun S => ∃ G : C(unitInterval × M, M), (∀ x, G (0, x) = x) ∧
      (∀ t, ∀ x ∈ J.boundary M, G (t, x) = x) ∧
      ∃ N, IsOpen N ∧ S ∩ J.boundary M ⊆ N ∧ ∀ x ∈ N, G (1, x) ∈ J.boundary M)
    ⟨.snd, fun _ => rfl, fun _ _ _ => rfl, ∅, isOpen_empty, by simp, by simp⟩ ?_ ?_ ?_
  · simpa using key
  · rintro S T hST ⟨G, h0, hG, N, hN, hTN, h1⟩
    exact ⟨G, h0, hG, N, hN, (inter_subset_inter_left _ hST).trans hTN, h1⟩
  · rintro S T ⟨G, h0, hG, N, hN, hSN, h1⟩ ⟨G', h0', hG', N', hN', hTN, h1'⟩
    refine ⟨G'.comp (.prodMk .fst G), fun x => ?_, fun t x hx => ?_,
      N ∪ (fun x => G (1, x)) ⁻¹' N', hN.union (hN'.preimage (by fun_prop)), ?_, ?_⟩
    · exact (congrArg (fun y => G' (0, y)) (h0 x)).trans (h0' x)
    · exact (congrArg (fun y => G' (t, y)) (hG t x hx)).trans (hG' t x hx)
    · rintro x ⟨hx | hx, hxb⟩
      · exact Or.inl (hSN ⟨hx, hxb⟩)
      · exact Or.inr (show G (1, x) ∈ N' from (hG 1 x hxb).symm ▸ hTN ⟨hx, hxb⟩)
    · rintro x (hx | hx)
      · exact (hG' 1 _ (h1 x hx)).symm ▸ h1 x hx
      · exact h1' _ hx
  · intro x hx
    obtain ⟨G, h0, hG, U, hU, h1⟩ := exists_local_boundary_collapse (J := J) hx
    exact ⟨interior U, mem_nhdsWithin_of_mem_nhds (interior_mem_nhds.2 hU), G, h0, hG, interior U,
      isOpen_interior, inter_subset_left, fun y hy => h1 y (interior_subset hy)⟩

end Manifold
