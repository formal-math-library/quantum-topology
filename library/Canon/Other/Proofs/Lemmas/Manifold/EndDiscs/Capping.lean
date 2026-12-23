import Canon.Other.Proofs.Lemmas.Manifold.EndDiscs.Attach
import Canon.Other.Proofs.Lemmas.Manifold.Open.Gluing
import Canon.Other.Proofs.Manifold.StandardOrientation

/-!
# Capping the ends of a surface

Gluing the plane discs to the outer part of the surface along the bands gives a closed oriented
surface, in which the outer part with the bands is the complement of the centres of the discs.

## Main definitions

* `EndSystem.Capped`: the capped surface;
* `EndSystem.outer`: the embedding of the outer part with the bands;
* `EndSystem.centre`: the centres of the discs.

## Main results

* `EndSystem.compactSpace_capped`, `EndSystem.t2Space_capped`: it is a closed surface;
* `EndSystem.orientation`: it is oriented, compatibly with the surface;
* `EndSystem.range_outer`: the outer part is the complement of the centres.
-/

noncomputable section

open Set Metric Function Topology TopologicalSpace Filter
open scoped Manifold ContDiff

namespace Canon.EndSystem

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {ι : Type} [Fintype ι] [Nonempty ι] (D : EndSystem F ι)

/-- The surface with every end capped by a disc. -/
abbrev Capped : Type _ := OpenGluing (gluingMap D)

/-- The outer part with the bands, in the capped surface. -/
def outer : D.inner → D.Capped := OpenGluing.left (gluingMap D)

variable (ι) in
omit [Nonempty ι] in
lemma planeCoord_symm_mem {i : ι} {z : ℂ} (hz : ‖z‖ < 1) :
    planeCoord.symm (z + 3 * ((Fintype.equivFin ι i : ℕ) : ℂ)) ∈ discs ι :=
  mem_iUnion.2 ⟨i, by simpa [localCoord] using hz⟩

/-- The point with a given coordinate on the disc of an index. -/
def discPoint (i : ι) {z : ℂ} (hz : ‖z‖ < 1) : discs ι :=
  ⟨planeCoord.symm (z + 3 * ((Fintype.equivFin ι i : ℕ) : ℂ)), planeCoord_symm_mem ι hz⟩

omit [Nonempty ι] in
lemma index_discPoint (i : ι) {z : ℂ} (hz : ‖z‖ < 1) : index (discPoint i hz) = i :=
  index_eq (by simpa [localCoord, discPoint] using hz)

omit [Nonempty ι] in
lemma discCoord_discPoint (i : ι) {z : ℂ} (hz : ‖z‖ < 1) : discCoord (discPoint i hz) = z := by
  rw [discCoord, index_discPoint i hz]
  simp [localCoord, discPoint]

omit [Nonempty ι] in
lemma discPoint_discCoord (b : discs ι) :
    discPoint (index b) (norm_localCoord_index b) = b :=
  Subtype.ext (by simp [discPoint, localCoord])

omit [Nonempty ι] in
lemma norm_discCoord_lt (b : discs ι) : ‖discCoord b‖ < 1 := norm_localCoord_index b

/-- The centre of the disc of an index, in the capped surface. -/
def centre (i : ι) : D.Capped :=
  OpenGluing.right (gluingMap D) (discPoint i (z := 0) (by simp))

lemma discPoint_zero_notMem_source (i : ι) :
    discPoint i (z := 0) (by simp) ∉ (gluingMap D).source := by
  simp [gluingMap_source, discCoord_discPoint]

lemma centre_injective : Injective D.centre := fun i j h => by
  have := congrArg index (OpenGluing.right_injective h)
  rwa [index_discPoint, index_discPoint] at this

/-- The outer part with the bands is the complement of the centres. -/
theorem range_outer : range D.outer = (range D.centre)ᶜ := by
  ext x
  constructor
  · rintro ⟨a, rfl⟩ ⟨i, hi⟩
    exact D.discPoint_zero_notMem_source i (OpenGluing.left_eq_right_iff.1 hi.symm).1
  · intro hx
    obtain h | ⟨b, hb, rfl⟩ := OpenGluing.exists_left_or_right x
    · exact h
    · simp only [gluingMap_source, mem_ofPred_eq, not_not] at hb
      refine absurd ⟨index b, congrArg (OpenGluing.right _) ?_⟩ hx
      conv_rhs => rw [← discPoint_discCoord b]
      exact Subtype.ext (by simp [discPoint, ← hb, discCoord])

omit [Nonempty ι] in
lemma planeBandCoord_pos {z : ℂ} (hz : z ≠ 0) (h : ‖z‖ < 1) : 0 < (planeBandCoord z).2 :=
  div_pos (neg_pos.2 (Real.log_neg (norm_pos_iff.2 hz) h)) (by positivity)

omit [Nonempty ι] in
lemma norm_planeBandPoint_lt_one {x : ℝ × ℝ} (hx : 0 < x.2) : ‖planeBandPoint x‖ < 1 := by
  rw [norm_planeBandPoint, Real.exp_lt_one_iff]
  nlinarith [Real.pi_pos]

omit [Nonempty ι] in
lemma attach_discPoint (i : ι) {x : ℝ × ℝ} (hx : 0 < x.2) :
    (D.attach (discPoint i (norm_planeBandPoint_lt_one hx)) : F) = D.band i x := by
  show D.band (index (discPoint i (norm_planeBandPoint_lt_one hx)))
      (planeBandCoord (discCoord _)) = _
  rw [discCoord_discPoint, index_discPoint,
    (D.isEndBand i).isAnnularBand.comp_planeBandCoord_planeBandPoint]

lemma band_mem_target (i : ι) {x : ℝ × ℝ} (hx : 0 < x.2) :
    (⟨D.band i x, D.range_band_subset_inner i (mem_range_self x)⟩ : D.inner) ∈
      (gluingMap D).target := by
  refine ⟨discPoint i (norm_planeBandPoint_lt_one hx), ?_, Subtype.ext (D.attach_discPoint i hx)⟩
  simp [discCoord_discPoint, planeBandPoint_ne_zero]

/-- The capped surface is Hausdorff. -/
theorem t2Space_capped [T2Space F] : T2Space D.Capped := by
  refine OpenGluing.t2Space fun a ha b hb => ?_
  set i := index b
  have hb0 : discCoord b = 0 := not_not.1 hb
  have hW : {y : discs ι | index y = i ∧ ‖discCoord y‖ < Real.exp (-(2 * Real.pi))} ∈ 𝓝 b := by
    refine inter_mem (eventually_index_eq b) ?_
    exact ((continuous_discCoord.norm).isOpen_preimage _ isOpen_Iio).mem_nhds
      (by simp [hb0, Real.exp_pos])
  have hfar : ∀ y : discs ι, index y = i → ‖discCoord y‖ < Real.exp (-(2 * Real.pi)) →
      discCoord y ≠ 0 → 1 < (planeBandCoord (discCoord y)).2 := fun y _ hy h0 => by
    rw [planeBandCoord_snd, lt_div_iff₀ (by positivity), one_mul]
    have := Real.log_lt_log (norm_pos_iff.2 h0) hy
    rw [Real.log_exp] at this
    linarith
  by_cases haD : (a : F) ∈ endSet (D.coord i) (D.param i) (closedBall 0 1)
  · obtain ⟨x, hx⟩ : (a : F) ∈ range (D.band i) := by
      rcases a.2 with h | h
      · exact absurd (mem_iUnion_of_mem i haD) h
      · obtain ⟨j, hj⟩ := mem_iUnion.1 h
        rwa [D.eq_of_mem_range (D.endSet_subset_range i _ haD)
          ((D.isEndBand j).range_subset hj)]
    have hx0 : x.2 ≤ 0 := le_of_not_gt fun h => ha (by
      have := D.band_mem_target i h
      rwa [show (⟨D.band i x, D.range_band_subset_inner i (mem_range_self x)⟩ : D.inner) = a from
        Subtype.ext hx] at this)
    refine ⟨Subtype.val ⁻¹' (D.band i '' {x | x.2 < 1}), ?_, _, hW, fun y hy hys => ?_⟩
    · refine ((IsOpen.preimage continuous_subtype_val ?_).mem_nhds
        ⟨x, show x.2 < 1 by linarith, hx⟩)
      exact (isLocalDiffeomorph_of_bijective_mfderiv (D.isEndBand i).isAnnularBand.contMDiff
        (D.isEndBand i).isAnnularBand.bijective_mfderiv).isOpenMap _
          (isOpen_lt continuous_snd continuous_const)
    · rintro ⟨z, (hz : z.2 < 1), hzy⟩
      rw [coe_gluingMap] at hzy
      change D.band i z = D.band (index y) _ at hzy
      rw [hy.1] at hzy
      exact absurd ((D.isEndBand i).isAnnularBand.injective_mod _ _ hzy).1
        (ne_of_lt (hz.trans (hfar y hy.1 hy.2 hys)))
  · refine ⟨Subtype.val ⁻¹' (endSet (D.coord i) (D.param i) (closedBall 0 1))ᶜ,
      (((D.isEndBand i).isClosed_endSet (D.isEndCoordinate i)).isOpen_compl.preimage
        continuous_subtype_val).mem_nhds haD, _, hW, fun y hy hys h => h ?_⟩
    rw [coe_gluingMap]
    show D.band (index y) _ ∈ _
    rw [hy.1]
    exact (D.isEndBand i).upper_subset
      ⟨_, (zero_le_one' ℝ).trans (hfar y hy.1 hy.2 hys).le, rfl⟩

/-- The capped surface is compact. -/
theorem compactSpace_capped : CompactSpace D.Capped := by
  set K₁ : Set F := (⋃ i, endSet (D.coord i) (D.param i) (ball 0 1))ᶜ
  set K₂ : Set F := ⋃ i, D.band i '' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
  have hsub : K₁ ∪ K₂ ⊆ D.inner := by
    refine union_subset (fun x hx => ?_) (iUnion_subset fun i =>
      (image_subset_range _ _).trans (D.range_band_subset_inner i))
    by_cases h : ∃ i, x ∈ endSet (D.coord i) (D.param i) (closedBall 0 1)
    · obtain ⟨i, hi⟩ := h
      rw [IsEndBand.endSet_closedBall] at hi
      refine D.range_band_subset_inner i (image_subset_range _ _
        ((D.isEndBand i).image_core.ge (hi.resolve_left fun h => hx (mem_iUnion_of_mem i h))))
    · exact Or.inl (by simpa using h)
  have hK : IsCompact (Subtype.val ⁻¹' (K₁ ∪ K₂) : Set D.inner) :=
    IsInducing.subtypeVal.isCompact_preimage' (D.isCompact_core.union (isCompact_iUnion fun i =>
      (isCompact_Icc.prod isCompact_Icc).image (D.isEndBand i).isAnnularBand.contMDiff.continuous))
      (by simpa using hsub)
  have hK' : IsCompact {b : discs ι | ‖discCoord b‖ ≤ Real.exp (-(2 * Real.pi))} := by
    have hr : Real.exp (-(2 * Real.pi)) < 1 := Real.exp_lt_one_iff.2 (by simp [Real.pi_pos])
    refine IsInducing.subtypeVal.isCompact_iff.2 ?_
    have heq : (Subtype.val : discs ι → _) '' {b | ‖discCoord b‖ ≤ Real.exp (-(2 * Real.pi))} =
        ⋃ i : ι, (fun z => planeCoord.symm (z + 3 * ((Fintype.equivFin ι i : ℕ) : ℂ))) ''
          closedBall 0 (Real.exp (-(2 * Real.pi))) := by
      ext x
      constructor
      · rintro ⟨b, hb, rfl⟩
        exact mem_iUnion.2 ⟨index b, discCoord b, mem_closedBall_zero_iff.2 hb,
          congrArg Subtype.val (discPoint_discCoord b)⟩
      · intro hx
        obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.1 hx
        refine ⟨discPoint i ((mem_closedBall_zero_iff.1 hz).trans_lt hr), ?_, rfl⟩
        simpa [discCoord_discPoint] using hz
    erw [heq]
    exact isCompact_iUnion fun i => (isCompact_closedBall _ _).image (by fun_prop)
  refine OpenGluing.compactSpace hK hK' fun x => ?_
  have hband : ∀ a : D.inner, ∀ i z, 0 < z.2 → D.band i z = a →
      OpenGluing.left (gluingMap D) a ∈
        OpenGluing.left (gluingMap D) '' (Subtype.val ⁻¹' (K₁ ∪ K₂)) ∪
          OpenGluing.right (gluingMap D) ''
            {b | ‖discCoord b‖ ≤ Real.exp (-(2 * Real.pi))} := fun a i z hz hza => by
    rcases le_or_gt z.2 1 with hle | hgt
    · refine Or.inl ⟨a, Or.inr (mem_iUnion.2 ⟨i, (Int.fract z.1, z.2),
        ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, hz.le, hle⟩, ?_⟩), rfl⟩
      rw [← hza, ← (D.isEndBand i).isAnnularBand.apply_add_int (Int.fract z.1) z.2 ⌊z.1⌋,
        Int.fract_add_floor]
    · refine Or.inr ⟨discPoint i (norm_planeBandPoint_lt_one hz), ?_,
        (OpenGluing.left_eq_right_iff.2 ⟨?_, ?_⟩).symm⟩
      · show ‖discCoord _‖ ≤ _
        rw [discCoord_discPoint, norm_planeBandPoint, Real.exp_le_exp]
        nlinarith [Real.pi_pos]
      · simp [gluingMap_source, discCoord_discPoint, planeBandPoint_ne_zero]
      · exact Subtype.ext ((D.attach_discPoint i hz).trans hza)
  obtain ⟨a, rfl⟩ | ⟨b, hb, rfl⟩ := OpenGluing.exists_left_or_right x
  · by_cases hK₁ : (a : F) ∈ K₁
    · exact Or.inl ⟨a, Or.inl hK₁, rfl⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 (not_not.1 hK₁)
    obtain ⟨z, hz⟩ : (a : F) ∈ range (D.band i) := by
      rcases a.2 with h | h
      · exact absurd (mem_iUnion_of_mem i (image_mono (preimage_mono
          (image_mono ball_subset_closedBall)) hi)) h
      · obtain ⟨j, hj⟩ := mem_iUnion.1 h
        rwa [D.eq_of_mem_range (D.endSet_subset_range i _ hi) ((D.isEndBand j).range_subset hj)]
    rcases lt_trichotomy z.2 0 with h | h | h
    · exact absurd (image_mono (preimage_mono (image_mono ball_subset_closedBall)) hi)
        (disjoint_left.1 (D.isEndBand i).disjoint_lower ⟨z, h, hz⟩)
    · have hs : (a : F) ∈ endSet (D.coord i) (D.param i) (sphere 0 1) :=
        (D.isEndBand i).image_core.le ⟨z, h, hz⟩
      obtain ⟨u, ⟨v, hv, hvu⟩, hua⟩ := hi
      obtain ⟨u', ⟨v', hv', hvu'⟩, hua'⟩ := hs
      obtain rfl : u = u' := (D.isEndCoordinate i).isOpenEmbedding.injective (hua.trans hua'.symm)
      obtain rfl : v = v' := (D.isEndBand i).injOn (ball_subset_closedBall hv)
        (sphere_subset_closedBall hv') (hvu.trans hvu'.symm)
      exact absurd (mem_sphere_zero_iff_norm.1 hv') (mem_ball_zero_iff.1 hv).ne
    · exact hband a i z h hz
  · exact Or.inr ⟨b, by simp [show discCoord b = 0 from not_not.1 hb, Real.exp_nonneg], rfl⟩

section Orientation

omit [Nonempty ι] in
lemma isPreconnected_punctured_disc (i : ι) :
    IsPreconnected {b : discs ι | index b = i ∧ discCoord b ≠ 0} := by
  have hpre : IsPreconnected (ball (0 : ℂ) 1 \ {0}) := by
    have h : ball (0 : ℂ) 1 \ {0} =
        (fun p : ℝ × ℂ => p.1 • p.2) '' (Ioo (0 : ℝ) 1 ×ˢ sphere (0 : ℂ) 1) := by
      ext z
      constructor
      · rintro ⟨hz, h0 : z ≠ 0⟩
        refine ⟨(‖z‖, ‖z‖⁻¹ • z), ⟨⟨norm_pos_iff.2 h0, mem_ball_zero_iff.1 hz⟩, by
          simp [h0]⟩, smul_inv_smul₀ (norm_ne_zero_iff.2 h0) z⟩
      · rintro ⟨⟨r, v⟩, ⟨⟨hr, hr'⟩, hv⟩, rfl⟩
        have hn : ‖r • v‖ = r := by
          rw [norm_smul, mem_sphere_zero_iff_norm.1 hv, mul_one, Real.norm_of_nonneg hr.le]
        exact ⟨by rw [mem_ball_zero_iff, hn]; exact hr',
          fun h => hr.ne' (show r = 0 by rw [← hn, show r • v = 0 from h, norm_zero])⟩
    rw [h]
    exact (isPreconnected_Ioo.prod 
      (isPreconnected_sphere (by simp [Complex.rank_real_complex]) 0 1)).image _
      (by fun_prop)
  refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
  have heq : (Subtype.val : discs ι → _) '' {b | index b = i ∧ discCoord b ≠ 0} =
      (fun z => planeCoord.symm (z + 3 * ((Fintype.equivFin ι i : ℕ) : ℂ))) ''
        (ball 0 1 \ {0}) := by
    ext x
    constructor
    · rintro ⟨b, ⟨rfl, hb⟩, rfl⟩
      exact ⟨discCoord b, ⟨mem_ball_zero_iff.2 (norm_discCoord_lt b), hb⟩,
        congrArg Subtype.val (discPoint_discCoord b)⟩
    · rintro ⟨z, ⟨hz, hz0⟩, rfl⟩
      exact ⟨discPoint i (mem_ball_zero_iff.1 hz), ⟨index_discPoint i _,
        by rw [discCoord_discPoint]; exact hz0⟩, rfl⟩
  erw [heq]
  exact hpre.image _ (by fun_prop)

variable [IsManifold (𝓡 2) ∞ F] (o : ManifoldOrientation (𝓡 2) F)

/-- Whether the gluing map preserves the standard orientation on the disc of an index. -/
def IsPositiveDisc (i : ι) : Prop :=
  PreservesOrientationAt ((standardOrientation 2).restrict (discs ι)) (o.restrict D.inner)
    (gluingMap D) (discPoint i (z := 1 / 2) (by norm_num))

open Classical in
/-- The orientation of the discs for which the gluing map preserves orientations. -/
def discOrientation : ManifoldOrientation (𝓡 2) (discs ι) where
  orient b := if D.IsPositiveDisc o (index b) then
      ((standardOrientation 2).restrict (discs ι)).orient b
    else -((standardOrientation 2).restrict (discs ι)).orient b
  eventually_preserves x := by
    filter_upwards [((standardOrientation 2).restrict (discs ι)).eventually_preserves x,
      eventually_index_eq x] with y hy hi
    rw [hi]
    split_ifs
    exacts [hy, preservesOrientation_neg_iff.2 hy]

lemma preservesOrientationAt_gluingMap (b : discs ι) (hb : b ∈ (gluingMap D).source) :
    PreservesOrientationAt (D.discOrientation o) (o.restrict D.inner) (gluingMap D) b := by
  set std := (standardOrientation 2).restrict (discs ι)
  have hpt : discCoord (discPoint (index b) (z := 1 / 2) (by norm_num)) ≠ 0 := by
    simp [discCoord_discPoint]
  have hs := isPreconnected_punctured_disc (index b)
  have hd : ∀ y ∈ {y : discs ι | index y = index b ∧ discCoord y ≠ 0},
      IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (gluingMap D) y := fun y hy =>
    D.isLocalDiffeomorphAt_attach y hy.2
  have hmem : discPoint (index b) (z := 1 / 2) (by norm_num) ∈
      {y : discs ι | index y = index b ∧ discCoord y ≠ 0} := ⟨index_discPoint _ _, hpt⟩
  by_cases hσ : D.IsPositiveDisc o (index b)
  · have := PreservesOrientationAt.of_isPreconnected hs
      (fun y hy => (hd y hy).contMDiffAt.of_le (by simp))
      (fun y hy => bijective_differential (hd y hy) (by simp)) hmem hσ (y := b) ⟨rfl, hb⟩
    simpa [PreservesOrientationAt, discOrientation, hσ] using this
  · have := PreservesOrientationAt.of_isPreconnected hs
      (fun y hy => (hd y hy).contMDiffAt.of_le (by simp))
      (fun y hy => bijective_differential (hd y hy) (by simp)) hmem
      ((preservesOrientationAt_or_neg (bijective_differential (hd _ hmem)
        (by simp))).resolve_left hσ) (y := b) ⟨rfl, hb⟩
    rw [← preservesOrientationAt_neg_left_iff] at this
    simpa [PreservesOrientationAt, discOrientation, hσ] using this

/-- The orientation of the capped surface. -/
def orientation : ManifoldOrientation (𝓡 2) D.Capped :=
  OpenGluing.orientation (oA := o.restrict D.inner) (oB := D.discOrientation o)
    (D.preservesOrientationAt_gluingMap o)

/-- The outer part keeps its orientation. -/
theorem isOrientationPreserving_outer :
    IsOrientationPreserving (o.restrict D.inner) (D.orientation o) D.outer :=
  OpenGluing.isOrientationPreserving_left _

end Orientation

end Canon.EndSystem
