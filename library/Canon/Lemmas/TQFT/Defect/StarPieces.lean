/-
Connected pieces of the book in a star chart.
-/
import Canon.Lemmas.TQFT.Defect.Book
import Canon.Lemmas.TQFT.Defect.ChartTransitions

/-!
# Connected pieces of a star chart

* `IsPositiveChart.exists_piece`: a chart centred on the axis has small connected pieces over
  every interval of angles.
* `IsPositiveChart.frequently_polar`: every direction is met near an axis point.
* `Book.subset_inWedge`: a connected set in separated wedges lies in one of them.
* `IsStarChart` lemmas: strata in terms of the pages `m : ℤ` and the sectors between them.
-/

open Set Filter Topology TopologicalSpace SignedModel Metric Complex
open scoped Real

noncomputable section

universe u

namespace OrientedStratified.Stratification

namespace Book

theorem norm_rot_polar (c : ℝ) {r : ℝ} (hr : 0 ≤ r) (s z : ℝ) :
    ‖rot c (polar r (c + s) z)‖ = r := by
  refine (pow_left_inj₀ (norm_nonneg _) hr two_ne_zero).1 ?_
  rw [rot_polar, Complex.sq_norm, Complex.normSq_apply]
  linear_combination r ^ 2 * Real.sin_sq_add_cos_sq s

theorem polar_two (r φ z : ℝ) : polar r φ z 2 = z := rfl

theorem continuous_polar : Continuous fun q : ℝ × ℝ × ℝ => polar q.1 q.2.1 q.2.2 := by
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp [polar] <;> fun_prop

theorem rot_eq_zero {c : ℝ} {v : Fin 3 → ℝ} (h : v 0 = 0 ∧ v 1 = 0) : rot c v = 0 := by
  apply Complex.ext <;> simp [rot, h.1, h.2]

theorem InWedge.off_axis {p : ℕ} {c : ℝ} {v : Fin 3 → ℝ} (h : InWedge p c v) :
    ¬(v 0 = 0 ∧ v 1 = 0) := fun h0 => h.1 (rot_eq_zero h0)

theorem InWedge.eq_polar {p : ℕ} {c : ℝ} {v : Fin 3 → ℝ} (h : InWedge p c v) :
    ∃ r > 0, ∃ s ∈ Ioo (-(π / p)) (π / p), v = polar r (c + s) (v 2) :=
  ⟨_, norm_pos_iff.2 h.1, _, abs_lt.1 h.2, Book.eq_polar c v⟩

/-- A connected set in the separated wedges around `c + 2πk/p` lies in one of them. -/
theorem subset_inWedge {p : ℕ} {c : ℝ} {K : Set (Fin 3 → ℝ)} (hK : IsPreconnected K) {k : ℤ}
    {v : Fin 3 → ℝ} (hv : v ∈ K) (hvk : InWedge p (c + pageAt p k) v)
    (hsub : ∀ w ∈ K, ∃ j, InWedge p (c + pageAt p j) w) :
    ∀ w ∈ K, InWedge p (c + pageAt p k) w := by
  let U := {w | InWedge p (c + pageAt p k) w}
  let V := ⋃ j ∈ {j : ℤ | ¬(p : ℤ) ∣ j - k}, {w | InWedge p (c + pageAt p j) w}
  have hd : Disjoint U V := disjoint_left.2 fun w hw hw' => by
    obtain ⟨j, hj, hw'⟩ := mem_iUnion₂.1 hw'
    exact hj (dvd_of_inWedge hw hw' (by rw [add_assoc, ← pageAt_add, add_sub_cancel]))
  refine hK.subset_left_of_subset_union (isOpen_inWedge p _)
    (isOpen_biUnion fun j _ => isOpen_inWedge p _) hd (fun w hw => ?_) ⟨v, hv, hvk⟩
  obtain ⟨j, hj⟩ := hsub w hw
  by_cases hjk : (p : ℤ) ∣ j - k
  · refine Or.inl ?_
    have e : rot (c + pageAt p j) w = rot (c + pageAt p k) w := by
      have := inWedge_of_dvd (c := c + pageAt p k) (v := w) hjk
      rwa [add_assoc, ← pageAt_add, add_sub_cancel] at this
    exact ⟨e ▸ hj.1, e ▸ hj.2⟩
  · exact Or.inr (mem_iUnion₂.2 ⟨j, hjk, hj⟩)

end Book

open Book

variable {X : Type u} [TopologicalSpace X] {S : Stratification halfSpace 3 X}
  {e : OpenPartialHomeomorph X (SignedModel (halfSpace 3))} {x : X}

/-- In a positive chart the coordinates determine the point. -/
theorem IsPositiveChart.eq_of_coords (h : S.IsPositiveChart x e) {y z : X} (hy : y ∈ e.source)
    (hz : z ∈ e.source) (heq : coords e y = coords e z) : y = z :=
  e.injOn hy hz (Prod.ext ((h.2.2 y hy).trans (h.2.2 z hz).symm) (Subtype.ext heq))

/-- Small connected pieces over intervals of angles around an axis point. -/
theorem IsPositiveChart.exists_piece (h : S.IsPositiveChart x e)
    (hax : coords e x 0 = 0 ∧ coords e x 1 = 0) {W : Set X} (hW : W ∈ 𝓝 x) (c : ℝ) {I : Set ℝ}
    (hI : IsPreconnected I) :
    ∃ A : Set X, IsPreconnected A ∧
      (∀ a ∈ A, a ∈ W ∧ a ∈ e.source ∧
        ∃ r > 0, ∃ s ∈ I, coords e a = polar r (c + s) (coords e a 2)) ∧
      ∀ᶠ y in 𝓝 x, ∀ r > 0, ∀ s ∈ I, coords e y = polar r (c + s) (coords e y 2) → y ∈ A := by
  obtain ⟨δ, hδ, l, hl, hle, hev⟩ := h.exists_lift
  have hlx : l (coords e x) = x := hev.self_of_nhds.2
  have hlW : ∀ᶠ v in 𝓝[ball (coords e x) δ ∩ halfSpace 3] (coords e x), l v ∈ W :=
    (hl _ hev.self_of_nhds.1).eventually (by rwa [hlx])
  obtain ⟨η, hη, hsub⟩ := Metric.mem_nhdsWithin_iff.1 hlW
  set d := min δ η with hd
  have hd0 : 0 < d := lt_min hδ hη
  let J := Ioo (coords e x 2 - d) (coords e x 2 + d) ∩ Ici 0
  let f : ℝ × ℝ × ℝ → Fin 3 → ℝ := fun q => polar q.1 (c + q.2.1) q.2.2
  have hf : Continuous f := continuous_polar.comp
    (g := fun q : ℝ × ℝ × ℝ => polar q.1 q.2.1 q.2.2)
    (f := fun q : ℝ × ℝ × ℝ => (q.1, c + q.2.1, q.2.2)) (by fun_prop)
  have hball : ∀ q ∈ Ioo (0 : ℝ) d ×ˢ I ×ˢ J, f q ∈ ball (coords e x) d ∩ halfSpace 3 := by
    rintro ⟨r, s, z⟩ ⟨⟨hr, hrd⟩, -, ⟨hz1, hz2⟩, hz0⟩
    refine ⟨(dist_pi_lt_iff hd0).2 fun i => ?_, hz0⟩
    rw [Real.dist_eq]
    fin_cases i
    · simp only [f, polar, Fin.mk_zero, Matrix.cons_val_zero, hax.1, sub_zero, abs_mul,
        abs_of_pos hr]
      exact (mul_le_of_le_one_right hr.le (Real.abs_cos_le_one _)).trans_lt hrd
    · simp only [f, polar, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, hax.2, sub_zero,
        abs_mul, abs_of_pos hr]
      exact (mul_le_of_le_one_right hr.le (Real.abs_sin_le_one _)).trans_lt hrd
    · simp only [f, polar, Fin.reduceFinMk, Matrix.cons_val]
      exact abs_lt.2 ⟨by linarith, by linarith⟩
  have hmem : ∀ q ∈ Ioo (0 : ℝ) d ×ˢ I ×ˢ J, f q ∈ ball (coords e x) δ ∩ halfSpace 3 := fun q hq =>
    inter_subset_inter_left _ (ball_subset_ball (min_le_left _ _)) (hball q hq)
  refine ⟨l '' (f '' (Ioo (0 : ℝ) d ×ˢ I ×ˢ J)), ?_, ?_, ?_⟩
  · refine (((isPreconnected_Ioo.prod (hI.prod ?_))).image f hf.continuousOn).image l
      (hl.mono (image_subset_iff.2 hmem))
    exact (convex_Ioo (𝕜 := ℝ) _ _).inter (convex_Ici (𝕜 := ℝ) _) |>.isPreconnected
  · rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    obtain ⟨h1, h2⟩ := hle _ (hmem q hq)
    refine ⟨hsub ⟨ball_subset_ball (min_le_right _ _) (hball q hq).1, hmem q hq⟩, h1, q.1, hq.1.1,
      q.2.1, hq.2.1, ?_⟩
    rw [h2]
    simp [f, polar_two]
  · have hsum : ∀ᶠ y in 𝓝 x, |coords e y 0| + |coords e y 1| < d ∧
        |coords e y 2 - coords e x 2| < d := by
      have hc := continuousAt_coords h.2.1
      refine ((hc.eventually ((isOpen_lt (by fun_prop) continuous_const).inter
        (isOpen_lt (by fun_prop) continuous_const) |>.mem_nhds
          (show coords e x ∈ {v : Fin 3 → ℝ | |v 0| + |v 1| < d} ∩
            {v | |v 2 - coords e x 2| < d} from ⟨by simp [hax.1, hax.2, hd0], by simp [hd0]⟩))))
    filter_upwards [hev, hsum] with y hy hyd r hr s hs heq
    refine ⟨coords e y, ⟨(r, s, coords e y 2), ⟨⟨hr, ?_⟩, hs, ?_, coords_nonneg y⟩, heq.symm⟩,
      hy.2⟩
    · have h0 := congrFun heq 0
      have h1 := congrFun heq 1
      simp only [polar, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
      have hr' : r = coords e y 0 * Real.cos (c + s) + coords e y 1 * Real.sin (c + s) := by
        rw [h0, h1]
        linear_combination -r * Real.sin_sq_add_cos_sq (c + s)
      calc r ≤ |coords e y 0 * Real.cos (c + s)| + |coords e y 1 * Real.sin (c + s)| :=
            hr'.le.trans (add_le_add (le_abs_self _) (le_abs_self _))
        _ ≤ |coords e y 0| + |coords e y 1| := by
            rw [abs_mul, abs_mul]
            exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
              (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _))
        _ < d := hyd.1
    · obtain ⟨h1, h2⟩ := abs_lt.1 hyd.2
      exact ⟨by linarith, by linarith⟩

/-- Near an axis point every direction is met, above height zero. -/
theorem IsPositiveChart.frequently_polar (h : S.IsPositiveChart x e)
    (hax : coords e x 0 = 0 ∧ coords e x 1 = 0) (φ : ℝ) {P : (Fin 3 → ℝ) → Prop}
    (hP : ∀ r > 0, ∀ z > 0, P (polar r φ z)) :
    ∃ᶠ y in 𝓝 x, y ∈ e.source ∧ 0 < coords e y 2 ∧ P (coords e y) := by
  let f : ℝ → Fin 3 → ℝ := fun t => polar t φ (coords e x 2 + t)
  have hz : 0 ≤ coords e x 2 := coords_nonneg x
  have hf : Tendsto f (𝓝[>] 0) (𝓝[halfSpace 3] (coords e x)) :=
    tendsto_nhdsWithin_iff.2 ⟨((show Continuous f from continuous_polar.comp
      (g := fun q : ℝ × ℝ × ℝ => polar q.1 q.2.1 q.2.2)
      (f := fun t : ℝ => (t, φ, coords e x 2 + t)) (by fun_prop)).tendsto' 0 _ (by
        ext i
        fin_cases i <;> simp [f, polar, hax.1, hax.2])).mono_left nhdsWithin_le_nhds, by
      filter_upwards [self_mem_nhdsWithin] with t ht
      show 0 ≤ coords e x 2 + t
      linarith [show (0 : ℝ) < t from ht]⟩
  have h1 : ∃ᶠ v in 𝓝[halfSpace 3] (coords e x), 0 < v 2 ∧ P v := by
    refine hf.frequently (Eventually.frequently ?_)
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht : (0 : ℝ) < t := ht
    exact ⟨by simp [f, polar_two]; linarith, hP t ht _ (by linarith)⟩
  rw [← map_coords h.2.1, frequently_map] at h1
  exact (h1.and_eventually (e.open_source.mem_nhds h.2.1)).mono fun y hy => ⟨hy.2, hy.1⟩

variable {p : ℕ} {ε : Fin p → ℤˣ} {η : ℤˣ} {y : X}

theorem IsStarChart.mem_source (h : S.IsStarChart ε η x e) : x ∈ e.source :=
  h.positive.2.1

theorem IsStarChart.move (h : S.IsStarChart ε η x e) (hy : y ∈ e.source)
    (hy1 : y ∈ S.stratum 1) : S.IsStarChart ε η y e :=
  { h with positive := ⟨h.positive.1, hy, h.positive.2.2⟩, mem_axis := (h.line_iff y hy).1 hy1 }

theorem IsStarChart.mem_stratum_one (h : S.IsStarChart ε η x e) : x ∈ S.stratum 1 :=
  (h.line_iff x h.mem_source).2 h.mem_axis

theorem IsStarChart.sheet_iff_page (h : S.IsStarChart ε η x e) (hy : y ∈ e.source) :
    y ∈ S.stratum 2 ↔ 0 < p ∧ ∃ m, OnPageAt p m (coords e y) := by
  rw [h.sheet_iff y hy]
  exact ⟨fun ⟨α, hα⟩ => ⟨Nat.zero_lt_of_lt α.2, _, (onPage_iff α _).1 hα⟩,
    fun ⟨hp, m, hm⟩ => ⟨_, hm.onPage hp⟩⟩

theorem IsStarChart.bulk_iff_page (h : S.IsStarChart ε η x e) (hy : y ∈ e.source) :
    y ∈ S.stratum 3 ↔
      ¬(coords e y 0 = 0 ∧ coords e y 1 = 0) ∧ (0 < p → ∀ m, ¬ OnPageAt p m (coords e y)) := by
  rw [h.bulk_iff y hy]
  refine and_congr_right fun _ => ⟨fun ha hp m hm => ha _ (hm.onPage hp), fun ha α hα => ?_⟩
  exact ha (Nat.zero_lt_of_lt α.2) _ ((onPage_iff α _).1 hα)

theorem IsStarChart.bulk_of_inWedge (h : S.IsStarChart ε η x e) (hy : y ∈ e.source) {k : ℤ}
    (hk : InWedge p (sectorAt p k) (coords e y)) : y ∈ S.stratum 3 :=
  (h.bulk_iff_page hy).2 ⟨hk.off_axis, fun _ _ => not_onPageAt_of_inWedge hk⟩

theorem IsStarChart.frequently_page (h : S.IsStarChart ε η x e) (hp : 0 < p) (m : ℤ) :
    ∃ᶠ y in 𝓝 x, y ∈ e.source ∧ 0 < coords e y 2 ∧ OnPageAt p m (coords e y) :=
  h.positive.frequently_polar h.mem_axis _ fun _ hr z _ => onPageAt_polar hp m hr z

theorem IsStarChart.frequently_sector (h : S.IsStarChart ε η x e) (hp : 0 < p) (k : ℤ) :
    ∃ᶠ y in 𝓝 x, y ∈ e.source ∧ 0 < coords e y 2 ∧ InWedge p (sectorAt p k) (coords e y) :=
  h.positive.frequently_polar h.mem_axis _ fun _ hr z _ => by
    simpa using inWedge_polar (s := 0) (z := z) (c := sectorAt p k) hr (by rw [abs_zero]; positivity)

/-- Every line has interior points next to each of its points. -/
theorem IsStarChart.frequently_axis (h : S.IsStarChart ε η x e) :
    ∃ᶠ y in 𝓝 x, y ∈ e.source ∧ y ∈ S.stratum 1 ∧ 0 < coords e y 2 := by
  let f : ℝ → Fin 3 → ℝ := fun t => coords e x + Pi.single 2 t
  have hz : 0 ≤ coords e x 2 := coords_nonneg x
  have hf : Tendsto f (𝓝[>] 0) (𝓝[halfSpace 3] (coords e x)) :=
    tendsto_nhdsWithin_iff.2 ⟨((show Continuous f from
      continuous_const.add (continuous_single (A := fun _ : Fin 3 => ℝ) 2)).tendsto' 0 _ (by simp [f])).mono_left
      nhdsWithin_le_nhds, by
        filter_upwards [self_mem_nhdsWithin] with t ht
        show 0 ≤ f t 2
        simp [f]
        linarith [show (0 : ℝ) < t from ht]⟩
  have h1 : ∃ᶠ v in 𝓝[halfSpace 3] (coords e x), (v 0 = 0 ∧ v 1 = 0) ∧ 0 < v 2 := by
    refine hf.frequently (Eventually.frequently ?_)
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact ⟨by simp [f, h.mem_axis.1, h.mem_axis.2],
      by simp [f]; linarith [show (0 : ℝ) < t from ht]⟩
  rw [← map_coords h.mem_source, frequently_map] at h1
  exact (h1.and_eventually (e.open_source.mem_nhds h.mem_source)).mono fun y hy =>
    ⟨hy.2, (h.line_iff y hy.2).2 hy.1.1, hy.1.2⟩

end OrientedStratified.Stratification
