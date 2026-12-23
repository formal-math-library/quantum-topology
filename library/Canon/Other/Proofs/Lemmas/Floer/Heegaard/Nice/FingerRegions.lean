import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.CutDisc
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.Darts
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.FingerColumn
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.FingerMove

/-!
# The regions of a fingered system

The regions of a system fingered in a chart are the tip of the finger and, up to a homeomorphism
which moves only points of the chart, the components of the old complement less the segment across
the strip. So regions stay open discs.

## Main results

* `Canon.Floer.Heegaard.CurveSystem.FingerChart.IsFingered.exists_regionsHomeomorph`;
* `Canon.Floer.Heegaard.CurveSystem.FingerChart.IsFingered.nonempty_homeomorph_ball_regionSet`.
-/

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace Canon.Floer.Heegaard

open Examples (E2)

namespace CurveSystem

variable {S : Type*} [TopologicalSpace S] {m k : ℕ} {H : CurveSystem S m k}

/-- The set of a region is the component of the complement through each of its points. -/
theorem regionSet_eq_connectedComponentIn {z : S} {R : H.Region} (hz : z ∈ H.regionSet R) :
    H.regionSet R = connectedComponentIn H.complement z := by
  obtain ⟨h, rfl⟩ := mem_regionSet.1 hz
  refine Subset.antisymm ?_ (subset_regionSet_of_isPreconnected isPreconnected_connectedComponentIn
    (connectedComponentIn_subset _ _) (mem_connectedComponentIn h) hz)
  rintro y hy
  obtain ⟨hy', he⟩ := mem_regionSet.1 hy
  rw [connectedComponentIn_eq_image h]
  exact ⟨⟨y, hy'⟩, ConnectedComponents.coe_eq_coe'.1 he, rfl⟩

namespace FingerChart

variable [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
  {o : ManifoldOrientation (𝓡 2) S} (c : H.FingerChart o)

/-- The segment across the strip along which the finger runs. -/
def cut : Set S := c.chart.symm '' {v | v 0 = 0 ∧ v 1 ∈ Ioo 0 1}

/-- The tip of the finger in the surface. -/
def tip : Set S := c.chart.symm '' fingerTip

theorem cut_subset_source : c.cut ⊆ c.chart.source := by
  rintro _ ⟨v, -, rfl⟩
  exact c.symm_mem_source v

theorem tip_subset_source : c.tip ⊆ c.chart.source := by
  rintro _ ⟨v, -, rfl⟩
  exact c.symm_mem_source v

theorem mem_image_symm_iff {z : S} (hz : z ∈ c.chart.source) (A : Set E2) :
    z ∈ c.chart.symm '' A ↔ c.chart z ∈ A :=
  ⟨fun ⟨v, hv, e⟩ => e ▸ (c.apply_symm v).symm ▸ hv, fun h => ⟨_, h, c.chart.left_inv hz⟩⟩

theorem mem_complement_iff' {z : S} (hz : z ∈ c.chart.source) :
    z ∈ H.complement ↔ c.chart z 1 ≠ 0 ∧ c.chart z 1 ≠ 1 := by
  rw [complement, mem_compl_iff, mem_union, c.alpha_iff z hz, c.beta_iff z hz, not_or, and_comm]

theorem mem_complement_diff_cut_iff {z : S} (hz : z ∈ c.chart.source) :
    z ∈ H.complement \ c.cut ↔ c.chart z ∈ fingerDomain := by
  rw [Set.mem_sdiff, c.mem_complement_iff' hz, cut, c.mem_image_symm_iff hz]
  exact ⟨fun h => ⟨h.1.1, h.1.2, h.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩⟩

variable {c} {H' : CurveSystem S m k}

theorem IsFingered.mem_complement_iff (hf : c.IsFingered H') {z : S} (hz : z ∈ c.chart.source) :
    z ∈ H'.complement ↔ c.chart z 1 ≠ 1 ∧ c.chart z 1 ≠ fingerProfile (c.chart z 0) := by
  rw [complement, mem_compl_iff, mem_union, hf.alphaUnion_eq, c.alpha_iff z hz, hf.beta_iff z hz,
    not_or]

theorem IsFingered.mem_complement_iff_of_notMem (hf : c.IsFingered H') {z : S}
    (hz : z ∉ c.chart.source) : z ∈ H'.complement ↔ z ∈ H.complement := by
  simp only [complement, mem_compl_iff, mem_union, hf.alphaUnion_eq,
    (hf.eventually_betaUnion_iff hz).self_of_nhds]

theorem IsFingered.mem_complement_diff_tip_iff (hf : c.IsFingered H') {z : S}
    (hz : z ∈ c.chart.source) : z ∈ H'.complement \ c.tip ↔ c.chart z ∈ fingerImage := by
  rw [Set.mem_sdiff, hf.mem_complement_iff hz, tip, c.mem_image_symm_iff hz]
  exact Iff.rfl

variable [T2Space S]

/-- The old complement less the cut is homeomorphic to the new one less the tip, by a map which
is, in the chart, the map of the pieces around the finger and which fixes the other points. -/
theorem IsFingered.exists_regionsHomeomorph (hf : c.IsFingered H') (ho : IsOpen H.complement)
    (ho' : IsOpen H'.complement) :
    ∃ E : OpenPartialHomeomorph S S,
      E.source = H.complement \ c.cut ∧ E.target = H'.complement \ c.tip ∧
      (∀ z ∉ c.chart.source, ∀ᶠ y in 𝓝 z, y ∈ E.source → E y = y) ∧
      ∀ v ∈ fingerDomain, ∃ w, E (c.chart.symm v) = c.chart.symm w ∧
        (v 1 < 0 → w 1 < 1 ∧ w 1 < fingerProfile (w 0)) ∧
        (1 < v 1 → 1 < w 1 ∧ fingerProfile (w 0) < w 1) ∧
        (v 1 ∈ Ioo 0 1 → fingerProfile (w 0) < w 1 ∧ w 1 < 1 ∧ 0 < v 0 * w 0) := by
  classical
  obtain ⟨e, hes, het, hlow, hhigh, hmid, C, hC, hout⟩ := exists_fingerColumn
  set W := c.chart.source
  set K := c.chart.symm '' C
  have hK : IsClosed K := (hC.image c.continuous_symm).isClosed
  have hKW : K ⊆ W := by
    rintro _ ⟨v, -, rfl⟩
    exact c.symm_mem_source v
  have heq : ∀ z ∈ W, z ∉ K → (c.chart z ∈ fingerDomain ↔ c.chart z ∈ fingerImage) ∧
      (c.chart z ∈ fingerDomain → e (c.chart z) = c.chart z) ∧
      (c.chart z ∈ fingerImage → e.symm (c.chart z) = c.chart z) := fun z hz hzK => by
    obtain ⟨h1, h2⟩ := hout (c.chart z) fun h => hzK ⟨_, h, c.chart.left_inv hz⟩
    refine ⟨h1, h2, fun h => ?_⟩
    have hd := h1.2 h
    conv_lhs => rw [← h2 hd]
    exact e.left_inv (hes.symm ▸ hd)
  have hagree : ∀ z, z ∉ W → (z ∈ H.complement \ c.cut ↔ z ∈ H'.complement \ c.tip) :=
      fun z hz => by
    have h1 : z ∉ c.cut := fun h => hz (c.cut_subset_source h)
    have h2 : z ∉ c.tip := fun h => hz (c.tip_subset_source h)
    simp [h1, h2, hf.mem_complement_iff_of_notMem hz]
  set fwd : S → S := fun z => if z ∈ W then c.chart.symm (e (c.chart z)) else z with hfwd
  set inv : S → S := fun z => if z ∈ W then c.chart.symm (e.symm (c.chart z)) else z with hinv
  have hcut : H.complement \ c.cut =
      H.complement \ c.chart.symm '' {v | v 0 = 0 ∧ v 1 ∈ Icc 0 1} := by
    refine Subset.antisymm (fun z ⟨hz, hzc⟩ => ⟨hz, ?_⟩)
      (sdiff_subset_sdiff_right (image_mono fun v hv => ⟨hv.1, Ioo_subset_Icc_self hv.2⟩))
    rintro ⟨v, ⟨h0, h1, h2⟩, rfl⟩
    obtain ⟨hne0, hne1⟩ := (c.mem_complement_iff' (c.symm_mem_source v)).1 hz
    rw [c.apply_symm] at hne0 hne1
    exact hzc ⟨v, ⟨h0, lt_of_le_of_ne h1 hne0.symm, lt_of_le_of_ne h2 hne1⟩, rfl⟩
  have htip : H'.complement \ c.tip =
      H'.complement \ c.chart.symm '' {v | 1 ≤ v 1 ∧ v 1 ≤ fingerProfile (v 0)} := by
    refine Subset.antisymm (fun z ⟨hz, hzc⟩ => ⟨hz, ?_⟩)
      (sdiff_subset_sdiff_right (image_mono fun v hv => ⟨hv.1.le, hv.2.le⟩))
    rintro ⟨v, ⟨h1, h2⟩, rfl⟩
    obtain ⟨hne1, hne2⟩ := (hf.mem_complement_iff (c.symm_mem_source v)).1 hz
    rw [c.apply_symm] at hne1 hne2
    exact hzc ⟨v, ⟨lt_of_le_of_ne h1 hne1.symm, lt_of_le_of_ne h2 hne2⟩, rfl⟩
  have hbox : ∀ A : Set E2, IsClosed A → (∀ v ∈ A, |v 0| ≤ 2 ∧ |v 1| ≤ 2) → IsCompact A := by
    refine fun A hA hb => isCompact_of_isClosed_isBounded hA
      ((isBounded_closedBall (x := (0 : E2)) (r := 4)).subset fun v hv => ?_)
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two,
      Real.sqrt_le_left (by norm_num), Real.norm_eq_abs, Real.norm_eq_abs]
    obtain ⟨h0, h1⟩ := hb v hv
    nlinarith [abs_nonneg (v 0), abs_nonneg (v 1)]
  have hopenA : IsOpen (H.complement \ c.cut) := by
    rw [hcut]
    refine ho.sdiff ((hbox _ ((isClosed_eq (PiLp.continuous_apply 2 _ 0) continuous_const).inter
      (isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 1))) fun v hv => ?_).image
        c.continuous_symm).isClosed
    obtain ⟨h0, h1, h2⟩ := hv
    rw [h0, abs_of_nonneg h1]
    exact ⟨by simp, by linarith⟩
  have hopenB : IsOpen (H'.complement \ c.tip) := by
    rw [htip]
    refine ho'.sdiff ((hbox _ ((isClosed_le continuous_const (PiLp.continuous_apply 2 _ 1)).inter
      (isClosed_le (PiLp.continuous_apply 2 _ 1)
        (continuous_fingerProfile.comp (PiLp.continuous_apply 2 _ 0)))) fun v hv => ?_).image
          c.continuous_symm).isClosed
    obtain ⟨h1, h2⟩ : 1 ≤ v 1 ∧ v 1 ≤ fingerProfile (v 0) := hv
    have h3 := (le_trans h1 h2).trans (fingerProfile_mem_Icc (v 0)).2
    rw [le_max_iff] at h3
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ v 1), abs_le]
    refine ⟨⟨?_, ?_⟩, (h2.trans (fingerProfile_le_two _))⟩ <;>
      rcases h3 with h3 | h3 <;> nlinarith
  have hcont : ∀ (f : OpenPartialHomeomorph E2 E2) (A : Set S),
      (∀ z ∈ W, z ∈ A → c.chart z ∈ f.source) →
      (∀ z ∈ W, z ∉ K → z ∈ A → f (c.chart z) = c.chart z) → IsOpen A →
      ContinuousOn (fun z => if z ∈ W then c.chart.symm (f (c.chart z)) else z) A := by
    intro f A hs hfix hA
    refine ((ContinuousOn.union_of_isOpen (?_ : ContinuousOn _ (A ∩ W))
      (?_ : ContinuousOn _ (A ∩ Kᶜ)) (hA.inter c.chart.open_source)
      (hA.inter hK.isOpen_compl)).mono fun z hz => ?_)
    · refine (c.continuous_symm.comp_continuousOn ((f.continuousOn.comp
        (c.chart.continuousOn.mono inter_subset_right) fun z hz => hs z hz.2 hz.1))).congr
          fun z hz => ?_
      exact if_pos hz.2
    · refine continuousOn_id.congr fun z hz => ?_
      by_cases hzW : z ∈ W
      · simp [hzW, hfix z hzW hz.2 hz.1, c.chart.left_inv hzW]
      · simp [hzW]
    · by_cases hzW : z ∈ W
      · exact Or.inl ⟨hz, hzW⟩
      · exact Or.inr ⟨hz, fun h => hzW (hKW h)⟩
  let E : OpenPartialHomeomorph S S :=
    { toFun := fwd
      invFun := inv
      source := H.complement \ c.cut
      target := H'.complement \ c.tip
      map_source' := fun z hz => by
        by_cases hzW : z ∈ W
        · simp only [hfwd, if_pos hzW]
          rw [hf.mem_complement_diff_tip_iff (c.symm_mem_source _), c.apply_symm, ← het]
          exact e.map_source (hes.symm ▸ (c.mem_complement_diff_cut_iff hzW).1 hz)
        · simp only [hfwd, if_neg hzW]
          exact (hagree z hzW).1 hz
      map_target' := fun z hz => by
        by_cases hzW : z ∈ W
        · simp only [hinv, if_pos hzW]
          rw [c.mem_complement_diff_cut_iff (c.symm_mem_source _), c.apply_symm, ← hes]
          exact e.map_target (het.symm ▸ (hf.mem_complement_diff_tip_iff hzW).1 hz)
        · simp only [hinv, if_neg hzW]
          exact (hagree z hzW).2 hz
      left_inv' := fun z hz => by
        by_cases hzW : z ∈ W
        · simp only [hfwd, hinv, if_pos hzW,
              if_pos (show c.chart.symm _ ∈ W from c.symm_mem_source _), c.apply_symm]
          rw [e.left_inv (hes.symm ▸ (c.mem_complement_diff_cut_iff hzW).1 hz),
            c.chart.left_inv hzW]
        · simp only [hfwd, hinv, if_neg hzW]
      right_inv' := fun z hz => by
        by_cases hzW : z ∈ W
        · simp only [hfwd, hinv, if_pos hzW,
              if_pos (show c.chart.symm _ ∈ W from c.symm_mem_source _), c.apply_symm]
          rw [e.right_inv (het.symm ▸ (hf.mem_complement_diff_tip_iff hzW).1 hz),
            c.chart.left_inv hzW]
        · simp only [hfwd, hinv, if_neg hzW]
      open_source := hopenA
      open_target := hopenB
      continuousOn_toFun := hcont e _
        (fun z hz hzA => hes.symm ▸ (c.mem_complement_diff_cut_iff hz).1 hzA)
        (fun z hz hzK hzA => (heq z hz hzK).2.1 ((c.mem_complement_diff_cut_iff hz).1 hzA)) hopenA
      continuousOn_invFun := hcont e.symm _
        (fun z hz hzB => show c.chart z ∈ e.target from
          het.symm ▸ (hf.mem_complement_diff_tip_iff hz).1 hzB)
        (fun z hz hzK hzB => (heq z hz hzK).2.2 ((hf.mem_complement_diff_tip_iff hz).1 hzB))
        hopenB }
  refine ⟨E, rfl, rfl, fun z hz => ?_, fun v hv =>
    ⟨e v, ?_, hlow v hv, hhigh v hv, hmid v hv⟩⟩
  · filter_upwards [hK.isOpen_compl.mem_nhds fun h => hz (hKW h)] with y hy hys
    show fwd y = y
    by_cases hyW : y ∈ W
    · simp only [hfwd, if_pos hyW]
      rw [(heq y hyW hy).2.1 ((c.mem_complement_diff_cut_iff hyW).1 hys), c.chart.left_inv hyW]
    · simp [hfwd, hyW]
  · show fwd _ = _
    simp only [hfwd, if_pos (show c.chart.symm v ∈ W from c.symm_mem_source v), c.apply_symm]

omit [T2Space S] in
theorem half_mem_complement (c : H.FingerChart o) :
    c.chart.symm !₂[0, 1 / 2] ∈ H.complement :=
  (c.mem_complement_iff' (c.symm_mem_source _)).2 (by rw [c.apply_symm]; norm_num)

/-- The region of the strip of the chart. -/
def stripRegion (c : H.FingerChart o) : H.Region :=
  ConnectedComponents.mk ⟨_, c.half_mem_complement⟩

omit [T2Space S] in
/-- The strip of the chart lies in its region. -/
theorem symm_mem_stripRegion (c : H.FingerChart o) {v : E2} (hv : v 1 ∈ Ioo 0 1) :
    c.chart.symm v ∈ H.regionSet c.stripRegion := by
  have hconv : Convex ℝ {w : E2 | w 1 ∈ Ioo 0 1} := (convex_Ioo (0 : ℝ) 1).linear_preimage
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) 1).toLinearMap
  refine subset_regionSet_of_isPreconnected
    (hconv.isPreconnected.image _ c.continuous_symm.continuousOn) ?_
    ⟨_, show (!₂[(0 : ℝ), 1 / 2] : E2) 1 ∈ Ioo (0 : ℝ) 1 by norm_num, rfl⟩
    (mem_regionSet.2 ⟨c.half_mem_complement, rfl⟩) ⟨v, hv, rfl⟩
  rintro _ ⟨w, ⟨h0, h1⟩, rfl⟩
  exact (c.mem_complement_iff' (c.symm_mem_source _)).2
    (by rw [c.apply_symm]; exact ⟨h0.ne', h1.ne⟩)

omit [T2Space S] in
theorem cut_subset_stripRegion (c : H.FingerChart o) : c.cut ⊆ H.regionSet c.stripRegion := by
  rintro _ ⟨v, hv, rfl⟩
  exact c.symm_mem_stripRegion hv.2

omit [T2Space S] in
theorem IsFingered.tip_subset_complement (hf : c.IsFingered H') : c.tip ⊆ H'.complement := by
  rintro _ ⟨v, ⟨h1, h2⟩, rfl⟩
  exact (hf.mem_complement_iff (c.symm_mem_source _)).2
      (by rw [c.apply_symm]; exact ⟨h1.ne', h2.ne⟩)

omit [T2Space S] in
theorem isPreconnected_cut (c : H.FingerChart o) : IsPreconnected c.cut := by
  have hconv : Convex ℝ {w : E2 | w 0 = 0 ∧ w 1 ∈ Ioo 0 1} :=
    (((convex_singleton (0 : ℝ))).linear_preimage
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) 0).toLinearMap).inter
      ((convex_Ioo (0 : ℝ) 1).linear_preimage
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) 1).toLinearMap)
  exact hconv.isPreconnected.image _ c.continuous_symm.continuousOn

omit [T2Space S] in
theorem not_isCompact_cut (c : H.FingerChart o) : ¬ IsCompact c.cut := fun h => by
  have hc := c.isOpenEmbedding_symm.isEmbedding.isCompact_iff.2 h
  have hi : IsCompact ((fun v : E2 => v 1) '' {v | v 0 = 0 ∧ v 1 ∈ Ioo 0 1}) :=
    hc.image (PiLp.continuous_apply 2 _ 1)
  have e : (fun v : E2 => v 1) '' {v | v 0 = 0 ∧ v 1 ∈ Ioo 0 1} = Ioo (0 : ℝ) 1 :=
    Subset.antisymm (image_subset_iff.2 fun v hv => hv.2) fun t ht =>
      ⟨!₂[0, t], ⟨by simp, by simpa using ht⟩, by simp⟩
  rw [e] at hi
  have := hi.isClosed.closure_eq
  rw [closure_Ioo zero_ne_one] at this
  exact (this ▸ left_mem_Icc.2 zero_le_one : (0 : ℝ) ∈ Ioo (0 : ℝ) 1).1.false

omit [T2Space S] in
/-- A component of the old complement less the cut is a component of a region less the cut. -/
theorem connectedComponentIn_diff_cut (c : H.FingerChart o) {z : S} {R : H.Region}
    (hz : z ∈ H.regionSet R) (hzc : z ∉ c.cut) :
    connectedComponentIn (H.complement \ c.cut) z =
      connectedComponentIn (H.regionSet R \ c.cut) z := by
  refine Subset.antisymm ?_
    (connectedComponentIn_mono z (sdiff_subset_sdiff_left (regionSet_subset_complement R)))
  refine isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn ⟨regionSet_subset_complement R hz, hzc⟩) fun y hy =>
      ⟨subset_regionSet_of_isPreconnected isPreconnected_connectedComponentIn
        ((connectedComponentIn_subset _ _).trans sdiff_subset)
        (mem_connectedComponentIn ⟨regionSet_subset_complement R hz, hzc⟩) hz hy,
      (connectedComponentIn_subset _ _ hy).2⟩

/-- If all regions are open discs, so are those of the fingered system. -/
theorem IsFingered.nonempty_homeomorph_ball_regionSet (hf : c.IsFingered H')
    (ho : IsOpen H.complement) (ho' : IsOpen H'.complement)
    (hdisc : ∀ R : H.Region, Nonempty (H.regionSet R ≃ₜ ball (0 : E2) 1)) (R' : H'.Region) :
    Nonempty (H'.regionSet R' ≃ₜ ball (0 : E2) 1) := by
  obtain ⟨z, hz⟩ : (H'.regionSet R').Nonempty := by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe R'
    exact ⟨x, mem_regionSet.2 ⟨x.2, rfl⟩⟩
  rw [regionSet_eq_connectedComponentIn hz]
  obtain ⟨E, hEs, hEt, -, -⟩ := hf.exists_regionsHomeomorph ho ho'
  obtain ⟨φ⟩ := nonempty_homeomorph_fingerTip
  have htipo : IsOpen c.tip := c.isOpenEmbedding_symm.isOpenMap _
    ((isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 1)).inter
      (isOpen_lt (PiLp.continuous_apply 2 _ 1)
        (continuous_fingerProfile.comp (PiLp.continuous_apply 2 _ 0))))
  have hzc := regionSet_subset_complement R' hz
  have hsub := connectedComponentIn_subset H'.complement z
  have hto : IsOpen (H'.complement \ c.tip) := hEt ▸ E.open_target
  have hcov : connectedComponentIn H'.complement z ⊆ c.tip ∪ (H'.complement \ c.tip) := fun y hy =>
    (em (y ∈ c.tip)).imp id fun h => ⟨hsub hy, h⟩
  have hdj : Disjoint c.tip (H'.complement \ c.tip) := disjoint_sdiff_right
  have hzm := mem_connectedComponentIn hzc
  by_cases ht : z ∈ c.tip
  · have he : connectedComponentIn H'.complement z = c.tip := by
      refine Subset.antisymm (isPreconnected_connectedComponentIn.subset_left_of_subset_union
        htipo hto hdj hcov ⟨z, hzm, ht⟩)
        (IsPreconnected.subset_connectedComponentIn ?_ ht hf.tip_subset_complement)
      have : PreconnectedSpace fingerTip :=
        have := Subtype.preconnectedSpace (isPreconnected_ball (x := (0 : E2)) (r := 1))
        φ.symm.surjective.denseRange.preconnectedSpace φ.symm.continuous
      exact (isPreconnected_iff_preconnectedSpace.2 this).image _ c.continuous_symm.continuousOn
    exact ⟨((Homeomorph.setCongr he).trans
      (c.isOpenEmbedding_symm.isEmbedding.homeomorphImage fingerTip).symm).trans φ⟩
  · have he : connectedComponentIn H'.complement z =
        connectedComponentIn (H'.complement \ c.tip) z :=
      Subset.antisymm (isPreconnected_connectedComponentIn.subset_connectedComponentIn hzm
        (isPreconnected_connectedComponentIn.subset_right_of_subset_union htipo hto hdj hcov
          ⟨z, hzm, hzc, ht⟩)) (connectedComponentIn_mono z sdiff_subset)
    rw [he, ← hEt]
    have hzt : z ∈ E.target := hEt.symm ▸ ⟨hzc, ht⟩
    set y := E.symm z
    have hys : y ∈ E.source := E.map_target hzt
    have hy : y ∈ H.complement \ c.cut := hEs ▸ hys
    obtain ⟨⟨hyc, hycut⟩, R, hR⟩ : y ∈ H.complement \ c.cut ∧ ∃ R, y ∈ H.regionSet R :=
      ⟨hy, _, mem_regionSet.2 ⟨hy.1, rfl⟩⟩
    have hemb : Topology.IsEmbedding (E.source.domRestrict E) := by
      exact Topology.IsEmbedding.subtypeVal.comp E.toHomeomorphSourceTarget.isEmbedding
    have hval : Subtype.val '' connectedComponentIn (univ : Set E.source) ⟨y, hys⟩ =
        connectedComponentIn E.source y := by
      rw [Topology.IsEmbedding.subtypeVal.image_connectedComponentIn (mem_univ _), image_univ,
        Subtype.range_coe]
    have himg : E.source.domRestrict E '' connectedComponentIn (univ : Set E.source) ⟨y, hys⟩ =
        connectedComponentIn E.target z := by
      rw [hemb.image_connectedComponentIn (mem_univ _), image_univ, range_domRestrict,
        E.image_source_eq_target]
      exact congrArg _ (E.right_inv hzt)
    refine Nonempty.map (fun h => ((Homeomorph.setCongr himg.symm).trans
      (hemb.homeomorphImage _).symm).trans
        (((Topology.IsEmbedding.subtypeVal.homeomorphImage _).trans
          (Homeomorph.setCongr hval)).trans h)) ?_
    rw [hEs, c.connectedComponentIn_diff_cut hR hycut]
    by_cases hRs : R = c.stripRegion
    · subst hRs
      refine nonempty_homeomorph_connectedComponentIn_cut (hdisc _) c.cut_subset_stripRegion
        c.isPreconnected_cut ?_ c.not_isCompact_cut ⟨hR, hycut⟩
      have hs : IsOpen (H.complement \ c.cut) := hEs ▸ E.open_source
      have : H.regionSet c.stripRegion \ c.cut =
          H.regionSet c.stripRegion ∩ (H.complement \ c.cut) :=
        Set.ext fun w => ⟨fun h => ⟨h.1, regionSet_subset_complement _ h.1, h.2⟩,
          fun h => ⟨h.1, h.2.2⟩⟩
      rw [this]
      have hRo : IsOpen (H.regionSet c.stripRegion) := by
        have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
        rw [regionSet_eq_connectedComponentIn hR]
        exact ho.connectedComponentIn
      exact hRo.inter hs
    · have : H.regionSet R \ c.cut = H.regionSet R := sdiff_eq_left.2
        (Set.disjoint_left.2 fun w hw hwc =>
          hRs (eq_of_mem_regionSet hw (c.cut_subset_stripRegion hwc)))
      have hc : connectedComponentIn (H.regionSet R \ c.cut) y = H.regionSet R := by
        rw [this]
        refine Subset.antisymm (connectedComponentIn_subset _ _)
          (IsPreconnected.subset_connectedComponentIn ?_ hR subset_rfl)
        rw [regionSet_eq_connectedComponentIn hR]
        exact isPreconnected_connectedComponentIn
      rw [hc]
      exact hdisc R

end FingerChart

end CurveSystem

end Canon.Floer.Heegaard

end
