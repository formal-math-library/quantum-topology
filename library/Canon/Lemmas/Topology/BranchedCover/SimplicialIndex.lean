import Canon.Lemmas.Triangulation.Realization
import Canon.Lemmas.Topology.BranchedCover.BranchingIndex
import Canon.Lemmas.Topology.BranchedCover.Restriction

/-!
# Indices of branching of simplicial maps

For a simplicial map that is injective on the faces, the index of branching at a point is the number
of sheets over the open star of the face which has the image of the point in its relative interior:
the open star, shrunk towards the image point, gives arbitrarily small neighbourhoods, and all of
them have the same number of sheets.
-/

open Set Topology unitInterval

namespace AbstractSimplicialComplex

noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {J : AbstractSimplicialComplex ι}
  {K : AbstractSimplicialComplex κ}

/-- The coordinates of a point of the realisation are not negative. -/
theorem coord_nonneg (x : J.stdRealization) (i : ι) : 0 ≤ (x : ι → ℝ) i :=
  (J.realization_subset_stdSimplex x.2).1 i

/-- Some closed face has both `x` and `w` as points, if each coordinate which is positive at `x` is
positive at `w`. -/
theorem exists_closedFace {x w : J.stdRealization}
    (h : ∀ i, 0 < (x : ι → ℝ) i → 0 < (w : ι → ℝ) i) :
    ∃ s ∈ J.faces, (x : ι → ℝ) ∈ closedFace s ∧ (w : ι → ℝ) ∈ closedFace s := by
  obtain ⟨s, hs, hw⟩ := mem_iUnion₂.mp w.2
  refine ⟨s, hs, ⟨J.realization_subset_stdSimplex x.2, fun i hi => ?_⟩, hw⟩
  exact ((coord_nonneg x i).eq_or_lt.resolve_right fun h0 => (h i h0).ne' (hw.2 i hi)).symm

/-- The segment between two such points stays in the realisation. -/
theorem segment_mem {x w : J.stdRealization} (h : ∀ i, 0 < (x : ι → ℝ) i → 0 < (w : ι → ℝ) i)
    (r : I) : (1 - (r : ℝ)) • (x : ι → ℝ) + (r : ℝ) • (w : ι → ℝ) ∈ J.stdRealization := by
  obtain ⟨s, hs, hx, hw⟩ := exists_closedFace h
  exact J.closedFace_subset_realization hs
    (convex_closedFace s hx hw (sub_nonneg.mpr r.2.2) r.2.1 (sub_add_cancel _ _))

/-- A set that contains `x` and the segments from `x` to its points is connected. -/
theorem isConnected_of_segment {x : J.stdRealization} {T : Set J.stdRealization} (hx : x ∈ T)
    (h : ∀ w ∈ T, ∃ hw, ∀ r, J.linePath x w hw r ∈ T) : IsConnected T := by
  refine ⟨⟨x, hx⟩, isPreconnected_of_forall x fun w hw => ?_⟩
  obtain ⟨hs, hr⟩ := h w hw
  exact ⟨range (J.linePath x w hs), range_subset_iff.2 hr, ⟨0, (J.linePath x w hs).source⟩,
    ⟨1, (J.linePath x w hs).target⟩, isPreconnected_range (J.linePath x w hs).continuous⟩

/-- The open star of the face that has `a` in its relative interior, shrunk towards `a` by the
factor `t`; for `t = 1` it is the open star. -/
def starAt (a : K.stdRealization) (t : ℝ) : Set K.stdRealization :=
  {y | ∀ k, 0 < (a : κ → ℝ) k → (1 - t) * (a : κ → ℝ) k < (y : κ → ℝ) k}

section star

variable {a : K.stdRealization} {t : ℝ}

/-- A shrunk star is open. -/
theorem isOpen_starAt : IsOpen (starAt a t) := by
  have h : starAt a t = ⋂ k, ⋂ _ : 0 < (a : κ → ℝ) k,
      {y : K.stdRealization | (1 - t) * (a : κ → ℝ) k < (y : κ → ℝ) k} := by
    ext y
    simp [starAt]
  rw [h]
  exact isOpen_iInter_of_finite fun k => isOpen_iInter_of_finite fun _ =>
    isOpen_lt continuous_const ((continuous_apply k).comp continuous_subtype_val)

/-- The point is in its star. -/
theorem self_mem_starAt (ht : 0 < t) : a ∈ starAt a t := fun k hk => by nlinarith

/-- The coordinates which are positive at `a` are positive on its star. -/
theorem pos_of_mem_starAt (ht : t ≤ 1) {y : K.stdRealization} (hy : y ∈ starAt a t) (k : κ)
    (hk : 0 < (a : κ → ℝ) k) : 0 < (y : κ → ℝ) k :=
  (mul_nonneg (sub_nonneg.2 ht) hk.le).trans_lt (hy k hk)

/-- A smaller factor gives a smaller star. -/
theorem starAt_mono {t' : ℝ} (h : t ≤ t') : starAt a t ⊆ starAt a t' := fun _ hy k hk =>
  (mul_le_mul_of_nonneg_right (sub_le_sub_left h 1) hk.le).trans_lt (hy k hk)

/-- The stars of `a` are arbitrarily small. -/
theorem exists_starAt_subset {W : Set K.stdRealization} (hW : W ∈ 𝓝 a) :
    ∃ t, 0 < t ∧ t ≤ 1 ∧ starAt a t ⊆ W := by
  obtain ⟨ε, hε, hW⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hW
  refine ⟨min ε 1, lt_min hε one_pos, min_le_right _ _, fun y hy => hW ?_⟩
  have ht : min ε 1 ≤ 1 := min_le_right _ _
  have hle : ∀ k, 0 ≤ (y : κ → ℝ) k - (1 - min ε 1) * (a : κ → ℝ) k := fun k => by
    rcases (coord_nonneg a k).eq_or_lt with h | h
    · rw [← h, mul_zero, sub_zero]
      exact coord_nonneg y k
    · exact (sub_pos.2 (hy k h)).le
  have hsum : ∑ k, ((y : κ → ℝ) k - (1 - min ε 1) * (a : κ → ℝ) k) = min ε 1 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, (K.realization_subset_stdSimplex y.2).2,
      (K.realization_subset_stdSimplex a.2).2]
    ring
  refine (dist_pi_le_iff hε.le).2 fun k => ?_
  have h1 := (Finset.single_le_sum (fun k _ => hle k) (Finset.mem_univ k)).trans_eq hsum
  have h2 := hle k
  have h3 : (a : κ → ℝ) k ≤ 1 := by
    rw [← (K.realization_subset_stdSimplex a.2).2]
    exact Finset.single_le_sum (fun k _ => coord_nonneg a k) (Finset.mem_univ k)
  have h4 : min ε 1 ≤ ε := min_le_left _ _
  have h5 := coord_nonneg a k
  have h6 : 0 < min ε 1 := lt_min hε one_pos
  rw [Real.dist_eq, abs_le]
  constructor <;> nlinarith

/-- The segment from `a` to a point of its star stays in the star. -/
theorem linePath_mem_starAt (ht : 0 < t) {y : K.stdRealization} (hy : y ∈ starAt a t) (h) (r : I) :
    K.linePath a y h r ∈ starAt a t := fun k hk => by
  rw [linePath_apply]
  have h1 := hy k hk
  have h2 := r.2.1
  have h3 := r.2.2
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rcases h2.eq_or_lt with h0 | h0
  · rw [← h0]
    nlinarith
  · nlinarith [mul_pos h0 (sub_pos.2 h1), mul_nonneg (sub_nonneg.2 h3) (mul_pos ht hk).le]

/-- Let `B` be a union of closed faces. A point of the open star of `a` off `B`, moved towards `a`,
is a point off `B` of a smaller star. -/
theorem linePath_mem_starAt_diff {F : Set (Finset κ)} {B : Set K.stdRealization}
    (hB : ∀ y, y ∈ B ↔ ∃ s ∈ F, (y : κ → ℝ) ∈ closedFace s) {y : K.stdRealization}
    (hy : y ∈ starAt a 1) (hyB : y ∉ B) {r : I} (hr : 0 < (r : ℝ)) (h) :
    K.linePath a y h r ∈ starAt a r \ B := by
  refine ⟨fun k hk => lt_add_of_pos_right _ (mul_pos hr (pos_of_mem_starAt le_rfl hy k hk)),
    fun h => hyB ?_⟩
  obtain ⟨s, hs, hys⟩ := (hB _).1 h
  refine (hB _).2 ⟨s, hs, K.realization_subset_stdSimplex y.2, fun k hk => ?_⟩
  have h0 : (1 - (r : ℝ)) * (a : κ → ℝ) k + r * (y : κ → ℝ) k = 0 := hys.2 k hk
  have h1 := mul_nonneg (sub_nonneg.2 r.2.2) (coord_nonneg a k)
  have h2 := mul_nonneg r.2.1 (coord_nonneg y k)
  exact (mul_eq_zero.1 (by linarith : (r : ℝ) * (y : κ → ℝ) k = 0)).resolve_left hr.ne'

end star

variable [DecidableEq κ] {φ : ι → κ} (hφ : ∀ s ∈ J.faces, s.image φ ∈ K.faces)

/-- The map of realisations given by the simplicial map `φ`: the vertex `i` goes to the vertex
`φ i`, and the map is affine on each face. -/
def simplicialMap (x : J.stdRealization) : K.stdRealization :=
  ⟨FunOnFinite.linearMap ℝ ℝ φ x, by
    obtain ⟨s, hs, hx⟩ := mem_iUnion₂.mp x.2
    refine K.closedFace_subset_realization (hφ s hs)
      ⟨stdSimplex.image_linearMap φ ⟨_, hx.1, rfl⟩, fun k hk => ?_⟩
    rw [FunOnFinite.linearMap_apply_apply]
    refine Finset.sum_eq_zero fun i hi => hx.2 i fun h => hk ?_
    rw [← (Finset.mem_filter.1 hi).2]
    exact Finset.mem_image_of_mem φ h⟩

/-- A simplicial map is continuous. -/
theorem continuous_simplicialMap : Continuous (simplicialMap hφ) :=
  ((FunOnFinite.continuous_linearMap ℝ ℝ φ).comp continuous_subtype_val).subtype_mk _

/-- A simplicial map sends a segment to the segment between the images. -/
theorem simplicialMap_linePath {x w : J.stdRealization} (h h') (r : I) :
    simplicialMap hφ (J.linePath x w h r) =
      K.linePath (simplicialMap hφ x) (simplicialMap hφ w) h' r :=
  Subtype.ext (by
    change FunOnFinite.linearMap ℝ ℝ φ (_ • _ + _ • _) = _
    rw [map_add, map_smul, map_smul]
    rfl)

/-- A coordinate of the image is positive when one of the coordinates over it is. -/
theorem simplicialMap_pos_iff (x : J.stdRealization) (k : κ) :
    0 < (simplicialMap hφ x : κ → ℝ) k ↔ ∃ i, φ i = k ∧ 0 < (x : ι → ℝ) i := by
  change 0 < FunOnFinite.linearMap ℝ ℝ φ (x : ι → ℝ) k ↔ _
  rw [FunOnFinite.linearMap_apply_apply, Finset.sum_pos_iff_of_nonneg fun i _ => coord_nonneg x i]
  simp

variable {hφ} (hinj : ∀ s ∈ J.faces, InjOn φ s)

include hinj

/-- On a closed face the coordinates are kept, if the map is injective on the faces. -/
theorem simplicialMap_apply {s : Finset ι} (hs : s ∈ J.faces) {w : J.stdRealization}
    (hw : (w : ι → ℝ) ∈ closedFace s) {i : ι} (hi : i ∈ s) :
    (simplicialMap hφ w : κ → ℝ) (φ i) = (w : ι → ℝ) i := by
  change FunOnFinite.linearMap ℝ ℝ φ (w : ι → ℝ) (φ i) = _
  rw [FunOnFinite.linearMap_apply_apply]
  refine Finset.sum_eq_single i (fun j hj hne => hw.2 j fun h => hne ?_) (by simp)
  exact hinj s hs h hi (Finset.mem_filter.1 hj).2

/-- The component of `x` over the star of its image: the part in the open star of the face with `x`
in its relative interior. -/
theorem connectedComponentIn_starAt (x : J.stdRealization) {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1) :
    connectedComponentIn (simplicialMap hφ ⁻¹' starAt (simplicialMap hφ x) t) x =
      starAt x 1 ∩ simplicialMap hφ ⁻¹' starAt (simplicialMap hφ x) t := by
  have hx : x ∈ simplicialMap hφ ⁻¹' starAt (simplicialMap hφ x) t := self_mem_starAt h0
  refine Subset.antisymm (subset_inter ?_ (connectedComponentIn_subset _ _)) ?_
  · refine isPreconnected_connectedComponentIn.subset_left_of_subset_union isOpen_starAt
      (v := ⋃ i, ⋃ j, ⋃ _ : 0 < (x : ι → ℝ) i ∧ j ≠ i ∧ φ j = φ i, {w | 0 < (w : ι → ℝ) j})
      (isOpen_iUnion fun i => isOpen_iUnion fun j => isOpen_iUnion fun _ =>
        J.isOpen_openStar j) ?_ ?_ ⟨x, mem_connectedComponentIn hx, self_mem_starAt one_pos⟩
    · refine disjoint_left.2 fun w hw hw' => ?_
      simp only [mem_iUnion] at hw'
      obtain ⟨i, j, ⟨hi, hne, hij⟩, hj⟩ := hw'
      obtain ⟨s, hs, hws⟩ := mem_iUnion₂.mp w.2
      exact hne (hinj s hs (mem_of_mem_closedFace_of_ne_zero hws hj.ne')
        (mem_of_mem_closedFace_of_ne_zero hws (pos_of_mem_starAt le_rfl hw i hi).ne') hij)
    · refine (connectedComponentIn_subset _ _).trans fun w hw => or_iff_not_imp_left.2 fun h => ?_
      simp only [starAt, sub_self, zero_mul, mem_ofPred_eq, not_forall] at h
      obtain ⟨i, hi, hwi⟩ := h
      obtain ⟨j, hj, hwj⟩ := (simplicialMap_pos_iff hφ w (φ i)).1
        (pos_of_mem_starAt h1 hw _ ((simplicialMap_pos_iff hφ x _).2 ⟨i, rfl, hi⟩))
      simp only [mem_iUnion]
      exact ⟨i, j, ⟨hi, fun h => hwi (h ▸ hwj), hj⟩, hwj⟩
  · have hc : IsConnected
        (starAt x 1 ∩ simplicialMap hφ ⁻¹' starAt (simplicialMap hφ x) t) := by
      refine isConnected_of_segment ⟨self_mem_starAt one_pos, hx⟩ fun w hw =>
        ⟨segment_mem (pos_of_mem_starAt le_rfl hw.1), fun r =>
          ⟨linePath_mem_starAt one_pos hw.1 _ r, ?_⟩⟩
      rw [mem_preimage, simplicialMap_linePath _ _ (segment_mem (pos_of_mem_starAt h1 hw.2))]
      exact linePath_mem_starAt h0 hw.2 _ r
    exact hc.isPreconnected.subset_connectedComponentIn ⟨self_mem_starAt one_pos, hx⟩
      inter_subset_right

/-- The points of this component over a point of the star. -/
theorem component_inter_fibre (x : J.stdRealization) {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1)
    {y : K.stdRealization} (hy : y ∈ starAt (simplicialMap hφ x) t) :
    connectedComponentIn (simplicialMap hφ ⁻¹' starAt (simplicialMap hφ x) t) x ∩
      simplicialMap hφ ⁻¹' {y} = starAt x 1 ∩ simplicialMap hφ ⁻¹' {y} := by
  rw [connectedComponentIn_starAt hinj x h0 h1, inter_assoc,
    inter_eq_right.2 (preimage_mono (singleton_subset_iff.2 hy))]

/-- Moving a point of the open star towards the image of `x` does not change the number of points
over it. -/
theorem ncard_fibre_linePath (x : J.stdRealization) {y : K.stdRealization}
    (hy : y ∈ starAt (simplicialMap hφ x) 1) {r : I} (hr : 0 < (r : ℝ)) (h) :
    (starAt x 1 ∩ simplicialMap hφ ⁻¹' {K.linePath (simplicialMap hφ x) y h r}).ncard =
      (starAt x 1 ∩ simplicialMap hφ ⁻¹' {y}).ncard := by
  symm
  refine ncard_congr (fun w hw => J.linePath x w (segment_mem (pos_of_mem_starAt le_rfl hw.1)) r)
    (fun w hw => ⟨linePath_mem_starAt one_pos hw.1 _ r, ?_⟩) (fun w w' hw hw' he => ?_)
    fun w' hw' => ?_
  · obtain ⟨hw, rfl⟩ := hw
    exact simplicialMap_linePath hφ _ h r
  · have := congrArg Subtype.val he
    rw [linePath_apply, linePath_apply, add_right_inj] at this
    exact Subtype.ext (smul_right_injective _ hr.ne' this)
  · obtain ⟨s, hs, hxs, hws⟩ := exists_closedFace (pos_of_mem_starAt le_rfl hw'.1)
    have he : FunOnFinite.linearMap ℝ ℝ φ (w' : ι → ℝ) = (1 - (r : ℝ)) •
        FunOnFinite.linearMap ℝ ℝ φ (x : ι → ℝ) + (r : ℝ) • (y : κ → ℝ) :=
      congrArg Subtype.val hw'.2
    have hv : ∀ i ∈ s, (w' : ι → ℝ) i - (1 - (r : ℝ)) * (x : ι → ℝ) i = r * (y : κ → ℝ) (φ i) :=
      fun i hi => by
        rw [← simplicialMap_apply (hφ := hφ) hinj hs hws hi,
          ← simplicialMap_apply (hφ := hφ) hinj hs hxs hi]
        exact sub_eq_of_eq_add' (congrFun he (φ i))
    have hmem : (r : ℝ)⁻¹ • ((w' : ι → ℝ) - (1 - (r : ℝ)) • (x : ι → ℝ)) ∈ closedFace s := by
      refine ⟨⟨fun i => ?_, ?_⟩, fun i hi => ?_⟩
      · simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        by_cases hi : i ∈ s
        · rw [hv i hi, inv_mul_cancel_left₀ hr.ne']
          exact coord_nonneg y _
        · simp [hws.2 i hi, hxs.2 i hi]
      · simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, hws.1.2, hxs.1.2]
        field_simp
        ring
      · simp [hws.2 i hi, hxs.2 i hi]
    refine ⟨⟨_, J.closedFace_subset_realization hs hmem⟩, ⟨fun i hi => ?_, ?_⟩, ?_⟩
    · have his := mem_of_mem_closedFace_of_ne_zero hxs hi.ne'
      simp only [sub_self, zero_mul, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      rw [hv i his, inv_mul_cancel_left₀ hr.ne']
      refine pos_of_mem_starAt le_rfl hy _ ?_
      rwa [simplicialMap_apply hinj hs hxs his]
    · refine Subtype.ext ?_
      change FunOnFinite.linearMap ℝ ℝ φ _ = _
      rw [map_smul, map_sub, map_smul, he, add_sub_cancel_left, inv_smul_smul₀ hr.ne']
    · refine Subtype.ext ?_
      rw [linePath_apply, smul_inv_smul₀ hr.ne', add_sub_cancel]

/-- The index of branching of a simplicial branched covering is the number of sheets over the open
star of the face with the image point in its relative interior. Here the branch set is a union of
closed faces. -/
theorem hasIndexOfBranching_simplicialMap_iff {F : Set (Finset κ)} {B : Set K.stdRealization}
    (hB : ∀ y, y ∈ B ↔ ∃ s ∈ F, (y : κ → ℝ) ∈ closedFace s)
    (hb : IsBranchedCovering (simplicialMap hφ) B) (x : J.stdRealization) (m : ℕ) :
    HasIndexOfBranching (simplicialMap hφ) B x m ↔
      0 < m ∧ simplicialMap hφ x ∈ B ∧ ∀ y ∈ starAt (simplicialMap hφ x) 1, y ∉ B →
        (connectedComponentIn (simplicialMap hφ ⁻¹' starAt (simplicialMap hφ x) 1) x ∩
          simplicialMap hφ ⁻¹' {y}).ncard = m := by
  refine and_congr_right fun _ => and_congr_right fun _ =>
    ⟨fun h y hy hyB => ?_, fun h W hW => ?_⟩
  · obtain ⟨V, O, hm, hVS, hV, hxV, rfl, -, -, hc⟩ :=
      h _ (isOpen_starAt.mem_nhds (self_mem_starAt one_pos))
    obtain ⟨t, h0, h1, ht⟩ := exists_starAt_subset (hV.mem_nhds hxV)
    have hs := segment_mem (pos_of_mem_starAt le_rfl hy)
    obtain ⟨hr, hrB⟩ := linePath_mem_starAt_diff hB hy hyB (r := ⟨t, h0.le, h1⟩) h0 hs
    rw [component_inter_fibre hinj x one_pos le_rfl hy,
      ← ncard_fibre_linePath hinj x hy (r := ⟨t, h0.le, h1⟩) h0 hs, ← hc _ (ht hr) hrB]
    congr 1
    refine Subset.antisymm ?_ ?_
    · rw [← component_inter_fibre hinj x h0 h1 hr]
      exact inter_subset_inter_left _ (connectedComponentIn_mono x (preimage_mono ht))
    · rw [← component_inter_fibre hinj x one_pos le_rfl (hVS (ht hr))]
      exact inter_subset_inter_left _ (connectedComponentIn_mono x (preimage_mono hVS))
  · obtain ⟨t, h0, h1, ht⟩ := exists_starAt_subset hW
    have hm : MapsTo (simplicialMap hφ) _ (starAt (simplicialMap hφ x) t) := fun w hw =>
      connectedComponentIn_subset (simplicialMap hφ ⁻¹' starAt (simplicialMap hφ x) t) x hw
    have hc : IsConnected (starAt (simplicialMap hφ x) t) :=
      isConnected_of_segment (self_mem_starAt h0) fun w hw =>
        ⟨segment_mem (pos_of_mem_starAt h1 hw), linePath_mem_starAt h0 hw _⟩
    refine ⟨_, _, hm, ht, isOpen_starAt, self_mem_starAt h0, rfl,
      hb.isOpen_connectedComponentIn x isOpen_starAt,
      hb.restrict_component (continuous_simplicialMap hφ).isProperMap isOpen_starAt
        hc.isPreconnected
        (self_mem_starAt h0) hm, fun v hv hvB => ?_⟩
    have hv1 := starAt_mono h1 hv
    rw [component_inter_fibre hinj x h0 h1 hv, ← component_inter_fibre hinj x one_pos le_rfl hv1]
    exact h v hv1 hvB

end

end AbstractSimplicialComplex
