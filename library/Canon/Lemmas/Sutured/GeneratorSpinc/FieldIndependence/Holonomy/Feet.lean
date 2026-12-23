/-
The feet of the orbits from a low level to the zeros of a side flow.
-/
import Canon.Lemmas.Sutured.DiagramOfField.Reach
import Canon.Lemmas.Sutured.Slides.SideRetraction

/-!
# The feet on a low level

Below all zeros of a side flow an orbit through a low level climbs to the middle level or ends at a
zero.  The points of the low level of the second kind, the feet, are finitely many.  Near a point
between the levels which never descends to the low one the crossing points are near the feet.

## Main results

* `Sutured.Slides.IsSideFlow.exists_time_zero_or`, `exists_time_iff_not_mem_range`.
* `Sutured.Slides.IsSideFlow.finite_feet`.
* `Sutured.Slides.IsSideFlow.eventually_levelPoint_mem_bottom`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Topology

noncomputable section

namespace Sutured.Slides.IsSideFlow

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M]
  {v : ∀ q : M, TangentSpace (𝓡∂ 3) q} {g : M → ℝ} {Θ : ℝ → M → M}
  {S : Type*} [TopologicalSpace S] {d : ℕ} {ι : S → M} {C : Fin d → Circle → S} {a : Fin d → M}

omit [T2Space M] [CompactSpace M] in
/-- Between a low level and the middle one only the zeros vanish. -/
theorem field_ne_zero_of_lt (H : IsSideFlow ι C a v g Θ) {q : M} (h1 : -1 < g q) (h0 : g q ≤ 0)
    (hq : ∀ i, g q ≠ g (a i)) : v q ≠ 0 := fun hv => by
  obtain ⟨i, rfl⟩ := H.mem_range q hv h1 h0
  exact hq i rfl

omit [T2Space M] [CompactSpace M] in
/-- The middle level has no zeros. -/
theorem field_ne_zero_of_eq_zero (H : IsSideFlow ι C a v g Θ) {q : M} (hq : g q = 0) : v q ≠ 0 :=
  H.field_ne_zero_of_lt (by rw [hq]; norm_num) hq.le fun i => by
    rw [hq]; exact (H.height_neg i).ne'

variable {c : ℝ}

omit [CompactSpace M] in
/-- A point between the levels whose orbit meets the low one is not a zero. -/
theorem field_ne_zero_of_exists_time (H : IsSideFlow ι C a v g Θ) (hc : -1 < c)
    (hca : ∀ i, c < g (a i)) {q : M} (h0 : g q ≤ 0) (hr : ∃ t, g (Θ t q) = c) : v q ≠ 0 := by
  intro hv
  obtain ⟨t, ht⟩ := hr
  rw [H.flow.flow_of_eq_zero hv] at ht
  exact H.field_ne_zero_of_lt (by rw [ht]; exact hc) h0 (fun i => by rw [ht]; exact (hca i).ne) hv

/-- A point of the middle level descends to the low level or to a zero. -/
theorem exists_time_level_or (H : IsSideFlow ι C a v g Θ) (hc : -1 < c) (hc0 : c ≤ 0) {q : M}
    (hq : g q = 0) : (∃ t, g (Θ t q) = c) ∨ ∃ i, Tendsto (fun t => Θ t q) atBot (𝓝 (a i)) := by
  refine (H.flow.exists_time_or_tendsto_atBot (H.field_ne_zero_of_eq_zero hq) (hc0.trans_eq hq.symm)
    ((finite_range a).subset fun p hp => H.mem_range p hp.1 (hc.trans_le hp.2.1)
      (hp.2.2.trans_eq hq))).imp id ?_
  rintro ⟨p, hp0, hpg, hlim⟩
  obtain ⟨i, rfl⟩ := H.mem_range p hp0 (hc.trans_le hpg.1) (hpg.2.trans_eq hq)
  exact ⟨i, hlim⟩

/-- The crossing points of the orbits on the middle level descend exactly off the circles. -/
theorem exists_time_iff_not_mem_range (H : IsSideFlow ι C a v g Θ) (hc : -1 < c)
    (hc0 : c ≤ 0) (hca : ∀ i, c < g (a i)) (z : S) :
    (∃ t, g (Θ t (ι z)) = c) ↔ ∀ i, z ∉ range (C i) := by
  obtain ⟨hzi, hz0⟩ := H.range_eq.subset (mem_range_self z)
  constructor
  · rintro ⟨t, ht⟩ i hi
    have hlim := ((H.image_range i).subset (mem_image_of_mem ι hi)).2.2
    have := (H.flow.monotone_height (ι z)).le_of_tendsto
      ((H.flow.contMDiff_height.continuous.tendsto _).comp hlim) t
    linarith [hca i, ht]
  · intro hz
    refine (H.exists_time_level_or hc hc0 hz0).resolve_right fun ⟨i, hi⟩ => ?_
    obtain ⟨w, hw, he⟩ := (H.image_range i).symm.subset ⟨hzi, hz0, hi⟩
    exact hz i (H.isEmbedding.injective he ▸ hw)

/-- A point between the levels climbs to the middle level or to a zero. -/
theorem exists_time_zero_or (H : IsSideFlow ι C a v g Θ) {q : M} (hv : v q ≠ 0) (h1 : -1 < g q)
    (h0 : g q ≤ 0) :
    (∃ t, g (Θ t q) = 0) ∨ ∃ i, Tendsto (fun t => Θ t q) atTop (𝓝 (a i)) := by
  rcases H.flow.neg.exists_time_or_tendsto_atBot (c := 0) (q := q) (neg_ne_zero.2 hv)
    (neg_nonneg.2 h0) ((finite_range a).subset fun p hp => H.mem_range p (neg_eq_zero.1 hp.1)
      (by linarith [hp.2.2]) (neg_nonneg.1 hp.2.1)) with ⟨t, ht⟩ | ⟨p, hp0, hpg, hlim⟩
  · exact Or.inl ⟨-t, neg_eq_zero.1 ht⟩
  · obtain ⟨i, rfl⟩ := H.mem_range p (neg_eq_zero.1 hp0) (by linarith [hpg.2])
      (neg_nonneg.1 hpg.1)
    exact Or.inr ⟨i, by simpa [comp_def] using hlim.comp tendsto_neg_atTop_atBot⟩

omit [T2Space M] [CompactSpace M] in
/-- A point whose orbit climbs to a zero is interior. -/
theorem mem_interior_of_tendsto (H : IsSideFlow ι C a v g Θ) {q : M} {i : Fin d}
    (hq : Tendsto (fun t => Θ t q) atTop (𝓝 (a i))) : q ∈ (𝓡∂ 3).interior M :=
  let ⟨t, ht⟩ := (hq.eventually
    ((Brouwer.isOpen_manifoldInterior (𝓡∂ 3)).mem_nhds (H.mem_interior i))).exists
  (H.flow.mem_interior_iff t q).1 ht

omit [CompactSpace M] in
/-- A point whose orbit climbs to a zero never reaches the middle level. -/
theorem not_exists_time_zero_of_tendsto (H : IsSideFlow ι C a v g Θ) {q : M} {i : Fin d}
    (hq : Tendsto (fun t => Θ t q) atTop (𝓝 (a i))) : ¬∃ t, g (Θ t q) = 0 := by
  rintro ⟨t, ht⟩
  have := (H.flow.monotone_height q).ge_of_tendsto
    ((H.flow.contMDiff_height.continuous.tendsto _).comp hq) t
  linarith [H.height_neg i, ht]

/-- **The feet are finitely many.** -/
theorem finite_feet (H : IsSideFlow ι C a v g Θ) (hc : -1 < c) (hc0 : c ≤ 0)
    (hca : ∀ i, c < g (a i)) (hsad : ∀ i, ∃ k Φ, IsSaddleChart v (a i) k Φ) :
    {q | g q = c ∧ ¬∃ t, g (Θ t q) = 0}.Finite := by
  refine ((finite_iUnion fun i => ?_) : (⋃ i, {q | v q ≠ 0 ∧ g q = c ∧
    Tendsto (fun t => Θ t q) atTop (𝓝 (a i))}).Finite).subset fun q ⟨hq, hno⟩ => ?_
  · obtain ⟨k, Φ, hΦ⟩ := hsad i
    have hx : saddleFlow k 0 0 = (0 : EuclideanSpace ℝ (Fin 3)) := saddleFlow_zero k 0
    have hvi : v (a i) = 0 := by
      have hd := hΦ.hasMFDerivAt_symm_saddleFlow (x := 0) (t := 0) (hx.symm ▸ hΦ.zero_mem_target)
      have hconst : (fun s => Φ.symm (saddleFlow k s 0)) = fun _ => a i := funext fun s => by
        rw [saddleFlow_eq_smul_of_axis (fun _ _ => rfl), smul_zero, hΦ.symm_zero]
      rw [hconst, hx, hΦ.symm_zero] at hd
      exact (one_smul ℝ (v (a i))).symm.trans (DFunLike.congr_fun
        (hasMFDerivAt_unique hd (hasMFDerivAt_const (a i) 0)) (1 : ℝ))
    exact (hΦ.finite_descending_level H.flow hvi c).1
  · have hv : v q ≠ 0 := H.field_ne_zero_of_lt (hc.trans_eq hq.symm) (hq.trans_le hc0) fun i => by
      rw [hq]; exact (hca i).ne
    obtain ⟨i, hi⟩ :=
      (H.exists_time_zero_or hv (hc.trans_eq hq.symm) (hq.trans_le hc0)).resolve_left hno
    exact mem_iUnion.2 ⟨i, hv, hq, hi⟩

/-- Near a point between the levels which never descends to the low one, the crossing points of
the low level are near the feet. -/
theorem eventually_levelPoint_mem_bottom (H : IsSideFlow ι C a v g Θ) (hc : -1 < c) (hc0 : c ≤ 0)
    (hca : ∀ i, c < g (a i)) {y₀ : M} (hno : ¬∃ t, g (Θ t y₀) = c) {O : Set M} (hO : IsOpen O)
    (hfeet : {q | q ∈ (𝓡∂ 3).interior M ∧ g q = c ∧ ¬∃ t, g (Θ t q) = 0} ⊆ O) :
    ∀ᶠ y in 𝓝[{q | c ≤ g q ∧ g q ≤ 0}] y₀, (∃ t, g (Θ t y) = c) → levelPoint g Θ c y ∈ O := by
  have h := H.flow
  have hgc := h.contMDiff_height.continuous
  by_contra hnot
  obtain ⟨U, hU⟩ := @Ultrafilter.exists_le _
    (𝓝[{q | c ≤ g q ∧ g q ≤ 0}] y₀ ⊓
      𝓟 {y | ¬((∃ t, g (Θ t y) = c) → levelPoint g Θ c y ∈ O)})
    (frequently_mem_iff_neBot.1 (not_eventually.1 hnot))
  have hUy : Tendsto id (↑U) (𝓝 y₀) := hU.trans (inf_le_left.trans nhdsWithin_le_nhds)
  have hUY : ∀ᶠ y in (↑U : Filter M), c ≤ g y ∧ g y ≤ 0 :=
    (hU.trans inf_le_left) (eventually_mem_nhdsWithin.mono fun _ hy => hy)
  have hUb : ∀ᶠ y in (↑U : Filter M), (∃ t, g (Θ t y) = c) ∧ levelPoint g Θ c y ∈ Oᶜ :=
    (hU.trans inf_le_right) ((eventually_principal.2 fun y hy => Classical.not_imp.1 hy))
  obtain ⟨q, hqO, hq⟩ := hO.isClosed_compl.isCompact.ultrafilter_le_nhds
    (U.map (levelPoint g Θ c)) (le_principal_iff.2 (hUb.mono fun _ hy => hy.2))
  replace hq : Tendsto (levelPoint g Θ c) (↑U) (𝓝 q) := hq
  have hqc : g q = c := tendsto_nhds_unique ((hgc.tendsto q).comp hq)
    (tendsto_const_nhds.congr' (hUb.mono fun y hy => (IsHeightFlow.apply_levelTime hy.1).symm))
  have hvq : v q ≠ 0 := H.field_ne_zero_of_lt (hc.trans_eq hqc.symm) (hqc.trans_le hc0) fun i => by
    rw [hqc]; exact (hca i).ne
  rcases H.exists_time_zero_or hvq (hc.trans_eq hqc.symm) (hqc.trans_le hc0) with ⟨s, hs⟩ | ⟨i, hi⟩
  · -- the crossing times are bounded, so the point itself descends
    have hup : 0 < g (Θ (s + 1) q) := hs ▸ h.strictMono_height hvq (lt_add_one s)
    have hsb : ∀ᶠ y in (↑U : Filter M), levelTime g Θ c y ∈ Icc (-(s + 1)) 0 := by
      filter_upwards [(((hgc.comp (h.continuous_time (s + 1))).tendsto q).comp hq).eventually
        (eventually_gt_nhds hup), hUb, hUY] with y hy hyb hyY
      have hvy : v y ≠ 0 := H.field_ne_zero_of_exists_time hc hca hyY.2 hyb.1
      have hy' : g (Θ 0 y) < g (Θ (s + 1 + levelTime g Θ c y) y) := by
        rw [h.map_add, h.map_zero]
        exact hyY.2.trans_lt hy
      have h1 := (h.strictMono_height hvy).lt_iff_lt.1 hy'
      have h2 : levelTime g Θ c y ≤ 0 := (h.strictMono_height hvy).le_iff_le.1
        (show g (Θ (levelTime g Θ c y) y) ≤ g (Θ 0 y) by
          rw [IsHeightFlow.apply_levelTime hyb.1, h.map_zero]; exact hyY.1)
      exact ⟨by linarith, h2⟩
    obtain ⟨τ, -, hτ⟩ := isCompact_Icc.ultrafilter_le_nhds (U.map (levelTime g Θ c))
      (le_principal_iff.2 hsb)
    have hlim : Tendsto (fun y => Θ (levelTime g Θ c y) y) (↑U) (𝓝 (Θ τ y₀)) :=
      (h.continuous_flow.tendsto (τ, y₀)).comp (Tendsto.prodMk_nhds hτ hUy)
    exact hno ⟨τ, (congrArg g (tendsto_nhds_unique hlim hq)).trans hqc⟩
  · exact hqO (hfeet ⟨H.mem_interior_of_tendsto hi, hqc, H.not_exists_time_zero_of_tendsto hi⟩)

/-- An orbit from the low level which reaches the middle one crosses it off the circles. -/
theorem exists_crossing (H : IsSideFlow ι C a v g Θ) (hc : -1 < c) (hc0 : c ≤ 0)
    (hca : ∀ i, c < g (a i)) {q : M} (hqi : q ∈ (𝓡∂ 3).interior M) (hqc : g q = c)
    (hr : ∃ t, g (Θ t q) = 0) :
    ∃ w, (∀ i, w ∉ range (C i)) ∧ ι w = levelPoint g Θ 0 q ∧
      levelPoint g Θ c (ι w) = q := by
  have h := H.flow
  have hq0 : ∃ t, g (Θ t q) = c := ⟨0, by rw [h.map_zero, hqc]⟩
  have hv : v q ≠ 0 := H.field_ne_zero_of_exists_time hc hca (hqc.trans_le hc0) hq0
  obtain ⟨w, hw⟩ := H.range_eq.symm.subset
    (show levelPoint g Θ 0 q ∈ {p | p ∈ (𝓡∂ 3).interior M ∧ g p = 0} from
      ⟨h.levelPoint_mem_interior hqi, IsHeightFlow.height_levelPoint hr⟩)
  refine ⟨w, (H.exists_time_iff_not_mem_range hc hc0 hca w).1 ⟨-levelTime g Θ 0 q, ?_⟩, hw, ?_⟩
  · rw [hw, levelPoint, h.flow_neg_flow, hqc]
  · rw [hw, h.levelPoint_levelPoint hv hq0, h.levelPoint_self hv hqc]

/-- The point below a point of the middle level off the circles. -/
theorem levelPoint_low (H : IsSideFlow ι C a v g Θ) (hc : -1 < c) (hc0 : c ≤ 0)
    (hca : ∀ i, c < g (a i)) {w : S} (hw : ∀ i, w ∉ range (C i)) :
    levelPoint g Θ c (ι w) ∈ (𝓡∂ 3).interior M ∧ g (levelPoint g Θ c (ι w)) = c ∧
      (∃ t, g (Θ t (levelPoint g Θ c (ι w))) = 0) ∧
      levelPoint g Θ 0 (levelPoint g Θ c (ι w)) = ι w := by
  obtain ⟨hwi, hw0⟩ := H.range_eq.subset (mem_range_self w)
  have h := H.flow
  have hv := H.field_ne_zero_of_eq_zero hw0
  have hex : ∃ t, g (Θ t (ι w)) = c := (H.exists_time_iff_not_mem_range hc hc0 hca w).2 hw
  have h0 : ∃ t, g (Θ t (ι w)) = 0 := ⟨0, by rw [h.map_zero, hw0]⟩
  refine ⟨h.levelPoint_mem_interior hwi, IsHeightFlow.height_levelPoint hex,
    ⟨-levelTime g Θ c (ι w), ?_⟩, ?_⟩
  · rw [levelPoint, h.flow_neg_flow, hw0]
  · rw [h.levelPoint_levelPoint hv h0, h.levelPoint_self hv hw0]

end Sutured.Slides.IsSideFlow

end
