import Canon.Other.Proofs.Lemmas.Knot.SeifertAlgorithm.Bands
import Mathlib.Topology.LocallyFinite

/-!
# The surface of Seifert's algorithm as a set

The domes over the Seifert circles and the bands at the crossings form a compact set with a
continuous unit normal field. Over each window it is read off from the equation of the band.
-/

noncomputable section

open scoped ContDiff Topology RealInnerProductSpace
open Set Function

namespace Canon.LinkDiagram.ProjectionFrame

open SeifertBand (ground spacePoint width unitGradient)

variable {D : LinkDiagram} {L : Link} (F : ProjectionFrame D L)

/-- The domes and the bands. -/
def seifertCarrier : Set (EuclideanSpace ℝ (Fin 3)) :=
  (⋃ c, F.band c) ∪ ⋃ k, F.dome k

lemma mem_seifertCarrier {y : EuclideanSpace ℝ (Fin 3)} :
    y ∈ F.seifertCarrier ↔ (∃ c, y ∈ F.band c) ∨ ∃ k, y ∈ F.dome k := by
  simp [seifertCarrier]

lemma band_subset_seifertCarrier (c : Fin D.numCrossings) : F.band c ⊆ F.seifertCarrier :=
  fun _ h => F.mem_seifertCarrier.2 (Or.inl ⟨c, h⟩)

lemma dome_subset_seifertCarrier (k : F.SeifertCircle) : F.dome k ⊆ F.seifertCarrier :=
  fun _ h => F.mem_seifertCarrier.2 (Or.inr ⟨k, h⟩)

lemma band_height_nonpos {c : Fin D.numCrossings} {y : EuclideanSpace ℝ (Fin 3)}
    (hy : y ∈ F.band c) : y 2 ≤ 0 := by
  obtain ⟨v, hv, rfl⟩ := hy
  exact (SeifertBand.piece_bounds hv).2.2

/-- Below height zero over a window the surface is the band. -/
lemma mem_seifertCarrier_iff_of_neg {c : Fin D.numCrossings} {y : EuclideanSpace ℝ (Fin 3)}
    (hy : y ∈ F.windowSpace c) (hz : y 2 < 0) :
    y ∈ F.seifertCarrier ↔ F.bandEqn c y = 0 ∧ |F.bandSlope c y| ≤ 1 := by
  rw [F.bandEqn_eq_zero_iff]
  constructor
  · intro h
    rcases F.mem_seifertCarrier.1 h with ⟨c', hc'⟩ | ⟨k, hk⟩
    · obtain rfl := F.eq_of_mem_windowSpace hy (F.band_subset_windowSpace c' hc')
      rcases (F.mem_band_iff hy).1 hc' with ⟨-, h1, h2⟩ | ⟨h1, -⟩
      · exact ⟨h1, h2⟩
      · exact absurd (show y 2 = 0 from h1) hz.ne
    · exact absurd hk.1 hz.not_ge
  · exact fun h => F.band_subset_seifertCarrier c ((F.mem_band_iff hy).2 (Or.inl ⟨hz, h⟩))

lemma spacePoint_arc_mem_dome (v : Fin D.numCrossings × Bool) {q z : ℝ} (hq : |q| < 2)
    (hz : z ∈ Icc 0 (F.capStart (F.circleThrough v))) :
    spacePoint (F.arc v q) z ∈ F.dome (F.circleThrough v) := by
  rw [F.mem_dome_iff_of_le (by simpa using hz.2)]
  obtain ⟨t, ht, -⟩ := F.exists_loop_eq_arc v.1 v.2 hq
  exact ⟨by simpa using hz.1, t, ht⟩

/-- In the middle part of a window, just above height zero, the surface is the two walls. -/
lemma mem_seifertCarrier_iff_of_nonneg {c : Fin D.numCrossings} {y : EuclideanSpace ℝ (Fin 3)}
    (hy : y ∈ F.windowSpace c) (hq : |(F.bandCoord c y).2.1| < 2) (hz : 0 ≤ y 2) (hz' : y 2 < 1) :
    y ∈ F.seifertCarrier ↔ |(F.bandCoord c y).1| = width (F.bandCoord c y).2.1 := by
  obtain ⟨hw, he⟩ := F.bandPoint_bandCoord hy
  constructor
  · intro h
    rcases F.mem_seifertCarrier.1 h with ⟨c', hc'⟩ | ⟨k, hk⟩
    · obtain rfl := F.eq_of_mem_windowSpace hy (F.band_subset_windowSpace c' hc')
      exact (corner_of_mem_piece ((F.mem_band_iff hy).1 hc')
        ((F.band_height_nonpos hc').antisymm hz)).1
    · have h1 := ((F.mem_dome_iff_of_le (hz'.le.trans (F.one_le_capStart k))).1 hk).2
      rw [← he] at h1
      obtain ⟨b, -, hb⟩ := (F.chart_mem_range_loop_iff k c hw hq).1 h1
      rw [show (F.bandCoord c y).1 = branchSign b * width (F.bandCoord c y).2.1 from hb,
        branchSign_mul_abs, abs_of_pos (SeifertBand.width_pos _)]
  · intro h
    obtain ⟨b, hb⟩ := exists_branchSign_mul h
    refine F.dome_subset_seifertCarrier (F.circleThrough (c, b)) ?_
    have hmem := F.spacePoint_arc_mem_dome (c, b) hq (z := y 2)
      ⟨hz, hz'.le.trans (F.one_le_capStart _)⟩
    rw [arc, ← hb] at hmem
    rwa [← he]

/-- A band meets a dome only in a corner of its circle. -/
lemma exists_corner_of_mem {c : Fin D.numCrossings} {k : F.SeifertCircle}
    {y : EuclideanSpace ℝ (Fin 3)} (hc : y ∈ F.band c) (hk : y ∈ F.dome k) :
    ∃ b q, |q| ≤ 1 ∧ k = F.circleThrough (c, b) ∧ y = spacePoint (F.arc (c, b) q) 0 := by
  have hy := F.band_subset_windowSpace c hc
  obtain ⟨hw, he⟩ := F.bandPoint_bandCoord hy
  have hz : y 2 = 0 := (F.band_height_nonpos hc).antisymm hk.1
  obtain ⟨-, hq⟩ := corner_of_mem_piece ((F.mem_band_iff hy).1 hc) hz
  have h1 := ((F.mem_dome_iff_of_le (by linarith [F.one_le_capStart k])).1 hk).2
  rw [← he] at h1
  obtain ⟨b, hb, hb'⟩ := (F.chart_mem_range_loop_iff k c hw (by linarith)).1 h1
  refine ⟨b, _, hq, hb, ?_⟩
  conv_lhs => rw [← he]
  rw [bandPoint, show (F.bandCoord c y).2.2 = 0 from hz, arc]
  exact congrArg (fun p => spacePoint (F.chart c (p, (F.bandCoord c y).2.1)) 0) hb'

open Classical in
/-- The unit normal of the surface. -/
def seifertNormal (y : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  if h : ∃ k, y ∈ F.dome k then unitGradient (F.capEqn h.choose) y
  else if h : ∃ c, y ∈ F.windowSpace c then unitGradient (F.bandEqn h.choose) y else 0

lemma seifertNormal_of_mem_dome {k : F.SeifertCircle} {y : EuclideanSpace ℝ (Fin 3)}
    (hy : y ∈ F.dome k) : F.seifertNormal y = unitGradient (F.capEqn k) y := by
  have h : ∃ k, y ∈ F.dome k := ⟨k, hy⟩
  rw [seifertNormal, dif_pos h]
  congr 2
  by_contra hne
  exact disjoint_left.1 (F.disjoint_dome hne) h.choose_spec hy

lemma seifertNormal_of_mem_band {c : Fin D.numCrossings} {y : EuclideanSpace ℝ (Fin 3)}
    (hy : y ∈ F.band c) : F.seifertNormal y = unitGradient (F.bandEqn c) y := by
  by_cases h : ∃ k, y ∈ F.dome k
  · obtain ⟨k, hk⟩ := h
    rw [F.seifertNormal_of_mem_dome hk]
    obtain ⟨b, q, hq, rfl, rfl⟩ := F.exists_corner_of_mem hy hk
    obtain ⟨a, ha, he⟩ := F.exists_pos_fderiv_capEqn_eq c b (q := q) (by linarith)
    exact SeifertBand.unitGradient_eq_of_smul ha he
  · have h' : ∃ c, y ∈ F.windowSpace c := ⟨c, F.band_subset_windowSpace c hy⟩
    rw [seifertNormal, dif_neg h, dif_pos h']
    congr 2
    exact F.eq_of_mem_windowSpace h'.choose_spec (F.band_subset_windowSpace c hy)

lemma norm_seifertNormal {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ F.seifertCarrier) :
    ‖F.seifertNormal y‖ = 1 := by
  rcases F.mem_seifertCarrier.1 hy with ⟨c, hc⟩ | ⟨k, hk⟩
  · rw [F.seifertNormal_of_mem_band hc]
    exact SeifertBand.norm_unitGradient (F.fderiv_bandEqn_ne_zero hc)
  · rw [F.seifertNormal_of_mem_dome hk]
    exact SeifertBand.norm_unitGradient (F.fderiv_capEqn_ne_zero hk)

lemma continuousOn_seifertNormal : ContinuousOn F.seifertNormal F.seifertCarrier :=
  ((locallyFinite_of_finite F.band).continuousOn_iUnion
    (fun c => (F.isCompact_band c).isClosed) fun c =>
      (F.continuousOn_unitGradient_bandEqn c).congr fun _ => F.seifertNormal_of_mem_band)
    |>.union_of_isClosed
  ((locallyFinite_of_finite F.dome).continuousOn_iUnion F.isClosed_dome fun k =>
      (F.continuousOn_unitGradient_capEqn k).congr fun _ => F.seifertNormal_of_mem_dome)
    (isClosed_iUnion_of_finite fun c => (F.isCompact_band c).isClosed)
    (isClosed_iUnion_of_finite F.isClosed_dome)

lemma isCompact_seifertCarrier : IsCompact F.seifertCarrier :=
  (isCompact_iUnion F.isCompact_band).union (isCompact_iUnion F.isCompact_dome)

/-- An equation of the surface of which the normal is the unit gradient gives a chart. -/
lemma fderiv_seifertNormal {f : EuclideanSpace ℝ (Fin 3) → ℝ} {y : EuclideanSpace ℝ (Fin 3)}
    (hf : fderiv ℝ f y ≠ 0) (hn : F.seifertNormal y = unitGradient f y) :
    0 < fderiv ℝ f y (F.seifertNormal y) ∧
      ∀ v, ⟪F.seifertNormal y, v⟫ = 0 → fderiv ℝ f y v = 0 := by
  rw [hn]
  exact ⟨SeifertBand.fderiv_unitGradient_pos hf,
    fun v hv => SeifertBand.fderiv_eq_zero_of_inner_unitGradient hf hv⟩

lemma isOpen_height_lt (a : ℝ) : IsOpen {y : EuclideanSpace ℝ (Fin 3) | y 2 < a} :=
  isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous continuous_const

/-- Above height zero the surface is cut out by the equations of the domes. -/
lemma exists_chart_of_pos {k : F.SeifertCircle} {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ F.dome k)
    (hz : 0 < y 2) :
    ∃ U : Set (EuclideanSpace ℝ (Fin 3)), IsOpen U ∧ y ∈ U ∧
      ∃ f : EuclideanSpace ℝ (Fin 3) → ℝ, ContDiffOn ℝ ∞ f U ∧
        F.seifertCarrier ∩ U = {x ∈ U | f x = 0} ∧
        0 < fderiv ℝ f y (F.seifertNormal y) ∧
          ∀ v, ⟪F.seifertNormal y, v⟫ = 0 → fderiv ℝ f y v = 0 := by
  let O := {x : EuclideanSpace ℝ (Fin 3) | 0 < x 2} ∩ {x | x 2 < F.capStart k + 1} ∩
    (⋃ k' : {k' // k' ≠ k}, F.dome k'.1)ᶜ
  have hO : IsOpen O := ((isOpen_lt continuous_const
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous).inter (isOpen_height_lt _)).inter
    (isClosed_iUnion_of_finite fun k' : {k' // k' ≠ k} => F.isClosed_dome k'.1).isOpen_compl
  refine ⟨O, hO, ⟨⟨hz, (F.dome_bounds hy).1⟩, fun h => ?_⟩, F.capEqn k,
    (F.contDiff_capEqn k).contDiffOn, Set.ext fun x => ⟨fun ⟨hx, hxO⟩ => ⟨hxO, ?_⟩,
      fun ⟨hxO, h⟩ => ⟨F.dome_subset_seifertCarrier k ⟨hxO.1.1.le, hxO.1.2.le, h⟩, hxO⟩⟩,
    F.fderiv_seifertNormal (F.fderiv_capEqn_ne_zero hy) (F.seifertNormal_of_mem_dome hy)⟩
  · obtain ⟨⟨k', hk'⟩, h'⟩ := mem_iUnion.1 h
    exact disjoint_left.1 (F.disjoint_dome hk') h' hy
  · rcases F.mem_seifertCarrier.1 hx with ⟨c, hc⟩ | ⟨k', hk'⟩
    · exact absurd (F.band_height_nonpos hc) (not_le.2 hxO.1.1)
    · obtain rfl : k' = k := by
        by_contra hne
        exact hxO.2 (mem_iUnion.2 ⟨⟨k', hne⟩, hk'⟩)
      exact hk'.2.2

/-- Below height zero and inside the edges the surface is cut out by the equation of a band. -/
lemma exists_chart_of_neg {c : Fin D.numCrossings} {y : EuclideanSpace ℝ (Fin 3)}
    (hy : y ∈ F.band c) (hz : y 2 < 0) (hm : |F.bandSlope c y| < 1) :
    ∃ U : Set (EuclideanSpace ℝ (Fin 3)), IsOpen U ∧ y ∈ U ∧
      ∃ f : EuclideanSpace ℝ (Fin 3) → ℝ, ContDiffOn ℝ ∞ f U ∧
        F.seifertCarrier ∩ U = {x ∈ U | f x = 0} ∧
        0 < fderiv ℝ f y (F.seifertNormal y) ∧
          ∀ v, ⟪F.seifertNormal y, v⟫ = 0 → fderiv ℝ f y v = 0 := by
  refine ⟨(F.windowSpace c ∩ {x | x 2 < 0}) ∩ F.bandSlope c ⁻¹' Ioo (-1) 1,
    (F.contDiffOn_bandSlope c).continuousOn.isOpen_inter_preimage
      ((F.isOpen_windowSpace c).inter (isOpen_height_lt 0)) isOpen_Ioo,
    ⟨⟨F.band_subset_windowSpace c hy, hz⟩, abs_lt.1 hm⟩, F.bandEqn c,
    (F.contDiffOn_bandEqn c).mono fun x hx => hx.1.1, Set.ext fun x => ?_,
    F.fderiv_seifertNormal (F.fderiv_bandEqn_ne_zero hy) (F.seifertNormal_of_mem_band hy)⟩
  exact ⟨fun ⟨hx, hxU⟩ => ⟨hxU, ((F.mem_seifertCarrier_iff_of_neg hxU.1.1 hxU.1.2).1 hx).1⟩,
    fun ⟨hxU, h⟩ => ⟨(F.mem_seifertCarrier_iff_of_neg hxU.1.1 hxU.1.2).2
      ⟨h, abs_le.2 ⟨hxU.2.1.le, hxU.2.2.le⟩⟩, hxU⟩⟩

lemma abs_bandSlope_le_one_iff {c : Fin D.numCrossings} {y : EuclideanSpace ℝ (Fin 3)}
    (hz : y 2 < 0) (h : F.bandEqn c y = 0) (hp : (F.bandCoord c y).1 ≠ 0) :
    |F.bandSlope c y| ≤ 1 ↔ |(F.bandCoord c y).2.1| ≤ |(F.bandCoord c y).1| := by
  rw [SeifertBand.eq_slope_mul (z := (F.bandCoord c y).2.2) hz (F.bandEqn_eq_zero_iff.1 h),
    abs_mul]
  exact (mul_le_iff_le_one_left (abs_pos.2 hp)).symm

/-- Over the middle of a corner the surface is cut out by the equation of the band. -/
lemma exists_chart_of_corner (c : Fin D.numCrossings) (b : Bool) {q : ℝ} (hq : |q| < 1) :
    ∃ U : Set (EuclideanSpace ℝ (Fin 3)), IsOpen U ∧ spacePoint (F.arc (c, b) q) 0 ∈ U ∧
      ∃ f : EuclideanSpace ℝ (Fin 3) → ℝ, ContDiffOn ℝ ∞ f U ∧
        F.seifertCarrier ∩ U = {x ∈ U | f x = 0} ∧
        0 < fderiv ℝ f (spacePoint (F.arc (c, b) q) 0)
          (F.seifertNormal (spacePoint (F.arc (c, b) q) 0)) ∧
          ∀ v, ⟪F.seifertNormal (spacePoint (F.arc (c, b) q) 0), v⟫ = 0 →
            fderiv ℝ f (spacePoint (F.arc (c, b) q) 0) v = 0 := by
  set y := spacePoint (F.arc (c, b) q) 0 with hy
  set S := {v : ℝ × ℝ × ℝ | |v.2.1| < 1 ∧ |v.2.1| < branchSign b * v.1}
  have hq' : Continuous fun v : ℝ × ℝ × ℝ => |v.2.1| := by fun_prop
  have hS : IsOpen S :=
    (isOpen_lt hq' continuous_const).inter (isOpen_lt hq' (continuous_const.mul continuous_fst))
  have hw : (branchSign b * width q, q) ∈ openSquare 3 := window_mem (by linarith)
  have hyc : F.bandCoord c y = (branchSign b * width q, q, 0) :=
    F.bandCoord_bandPoint c (v := (branchSign b * width q, q, 0)) hw
  have hband : y ∈ F.band c := ⟨(branchSign b * width q, q, 0),
    Or.inr ⟨rfl, (branchSign_mul_abs b _).trans (abs_of_pos (SeifertBand.width_pos q)), hq.le⟩, rfl⟩
  refine ⟨(F.windowSpace c ∩ {x | x 2 < 1}) ∩ F.bandCoord c ⁻¹' S,
    ((F.contDiffOn_bandCoord c).continuousOn.mono inter_subset_left).isOpen_inter_preimage
      ((F.isOpen_windowSpace c).inter (isOpen_height_lt 1)) hS,
    ⟨⟨F.band_subset_windowSpace c hband, show y 2 < 1 by simp [hy]⟩, ?_⟩, F.bandEqn c,
    (F.contDiffOn_bandEqn c).mono fun x hx => hx.1.1, Set.ext fun x => ?_,
    F.fderiv_seifertNormal (F.fderiv_bandEqn_ne_zero hband) (F.seifertNormal_of_mem_band hband)⟩
  · show F.bandCoord c y ∈ S
    rw [hyc]
    refine ⟨hq, ?_⟩
    rw [← mul_assoc, show branchSign b * branchSign b = 1 by cases b <;> simp [branchSign],
      one_mul]
    exact SeifertBand.abs_lt_width ((sq_lt_one_iff_abs_lt_one q).2 hq)
  refine and_comm.trans (and_congr_right fun hxU => ?_)
  obtain ⟨⟨hxw, hx1⟩, hq1, hqp⟩ := hxU
  have hp : (F.bandCoord c x).1 ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hqp
    exact (abs_nonneg _).not_gt hqp
  rcases lt_or_ge (x 2) 0 with hz | hz
  · rw [F.mem_seifertCarrier_iff_of_neg hxw hz]
    refine and_iff_left_of_imp fun h => (F.abs_bandSlope_le_one_iff hz h hp).2 ?_
    exact hqp.le.trans ((le_abs_self _).trans_eq (branchSign_mul_abs b _))
  · rw [F.mem_seifertCarrier_iff_of_nonneg hxw (hq1.trans one_lt_two) hz hx1,
      F.bandEqn_eq_zero_iff, SeifertBand.bandEqn_eq_zero_iff_of_nonneg
        (show 0 ≤ (F.bandCoord c x).2.2 from hz)]
    exact (or_iff_right hp).symm

end Canon.LinkDiagram.ProjectionFrame
