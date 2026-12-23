import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.BoundaryVertices
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.Existence.Model
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.QuadChart

/-!
# The polygon of consecutive faces about a vertex

Corners in different faces that follow one another about a vertex are glued, the vertex at the
origin, to a map of the standard triangle: each face goes to one of the triangles of the fan from
the origin, and its parameter on the spokes is changed so that neighbouring faces agree.

## Main definitions

* `Canon.IdealTriangulation.IsFanMap`: what the glued map satisfies.

## Main results

* `Canon.IdealTriangulation.exists_fanMap`
-/

noncomputable section

open Set Filter
open scoped Topology

namespace Canon

/-- A change of parameter along the first side at the origin, spread over the triangle along the
segments from the origin and fading to none on the other side at the origin. -/
def rimBlend (α : ℝ → ℝ) (z : EuclideanPlane) : EuclideanPlane :=
  ((z 0 * α (z 0 + z 1) + z 1 * (z 0 + z 1)) / (z 0 + z 1) ^ 2) • z

/-- A change of parameter of the unit interval that fixes its ends. -/
structure IsSideChange (α : ℝ → ℝ) : Prop where
  continuousOn : ContinuousOn α (Icc 0 1)
  strictMonoOn : StrictMonoOn α (Icc 0 1)
  zero : α 0 = 0
  one : α 1 = 1

lemma isSideChange_id : IsSideChange id :=
  ⟨continuousOn_id, fun _ _ _ _ h => h, rfl, rfl⟩

namespace IsSideChange

variable {α : ℝ → ℝ}

lemma mem (hα : IsSideChange α) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : α t ∈ Icc (0 : ℝ) 1 :=
  ⟨hα.zero ▸ hα.strictMonoOn.monotoneOn (left_mem_Icc.2 zero_le_one) ht ht.1,
    hα.one ▸ hα.strictMonoOn.monotoneOn ht (right_mem_Icc.2 zero_le_one) ht.2⟩

lemma mem_Ioo (hα : IsSideChange α) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : α t ∈ Ioo (0 : ℝ) 1 :=
  ⟨hα.zero ▸ hα.strictMonoOn (left_mem_Icc.2 zero_le_one) (Ioo_subset_Icc_self ht) ht.1,
    hα.one ▸ hα.strictMonoOn (Ioo_subset_Icc_self ht) (right_mem_Icc.2 zero_le_one) ht.2⟩

lemma bijOn_Ioo (hα : IsSideChange α) : BijOn α (Ioo 0 1) (Ioo 0 1) :=
  ⟨fun _ ht => hα.mem_Ioo ht, hα.strictMonoOn.injOn.mono Ioo_subset_Icc_self, fun y hy => by
    obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc zero_le_one hα.continuousOn
      (show y ∈ Icc (α 0) (α 1) by rw [hα.zero, hα.one]; exact Ioo_subset_Icc_self hy)
    refine ⟨t, ⟨ht.1.lt_of_ne fun e => ?_, ht.2.lt_of_ne fun e => ?_⟩, rfl⟩
    · rw [← e, hα.zero] at hy; exact lt_irrefl _ hy.1
    · rw [e, hα.one] at hy; exact lt_irrefl _ hy.2⟩

/-- The blend along a segment from the origin: the new height. -/
lemma rimBlend_eq (z : EuclideanPlane) (hr : z 0 + z 1 ≠ 0) :
    rimBlend α z = ((1 - z 1 / (z 0 + z 1)) * α (z 0 + z 1) + z 1 / (z 0 + z 1) * (z 0 + z 1)) •
      ((z 0 + z 1)⁻¹ • z) := by
  rw [rimBlend, smul_smul]
  congr 1
  field_simp
  ring

lemma height_mem (hα : IsSideChange α) {r s : ℝ} (hr : r ∈ Icc (0 : ℝ) 1)
    (hs : s ∈ Icc (0 : ℝ) 1) : (1 - s) * α r + s * r ∈ Icc (0 : ℝ) 1 := by
  constructor <;> nlinarith [(hα.mem hr).1, (hα.mem hr).2, hr.1, hr.2, hs.1, hs.2]

lemma rimBlend_sum (z : EuclideanPlane) (hr : z 0 + z 1 ≠ 0) :
    rimBlend α z 0 + rimBlend α z 1 =
        (1 - z 1 / (z 0 + z 1)) * α (z 0 + z 1) + z 1 / (z 0 + z 1) * (z 0 + z 1) ∧
      rimBlend α z 1 = ((1 - z 1 / (z 0 + z 1)) * α (z 0 + z 1) +
        z 1 / (z 0 + z 1) * (z 0 + z 1)) * (z 1 / (z 0 + z 1)) := by
  rw [rimBlend_eq z hr]
  constructor <;> simp <;> field_simp
  simp

lemma height_eq_zero_iff (hα : IsSideChange α) {r s : ℝ} (hr : r ∈ Icc (0 : ℝ) 1)
    (hs : s ∈ Icc (0 : ℝ) 1) : (1 - s) * α r + s * r = 0 ↔ r = 0 := by
  refine ⟨fun h => by_contra fun hne => ?_, fun h => by simp [h, hα.zero]⟩
  have hpos : 0 < r := hr.1.lt_of_ne (Ne.symm hne)
  have hαpos : 0 < α r := hα.zero ▸ hα.strictMonoOn (left_mem_Icc.2 zero_le_one) hr hpos
  rcases hs.1.eq_or_lt with rfl | h0
  · linarith
  · nlinarith [hs.2]

lemma rimBlend_mem (hα : IsSideChange α) {z : EuclideanPlane} (hz : z ∈ stdTriangle) :
    rimBlend α z ∈ stdTriangle ∧ (z ∈ stdTriangleInterior →
      rimBlend α z ∈ stdTriangleInterior) := by
  rcases eq_or_ne (z 0 + z 1) 0 with hr | hr
  · refine ⟨?_, fun h => absurd hr (ne_of_gt (by linarith [h.1, h.2.1]))⟩
    simp [rimBlend, hr, stdTriangle]
  obtain ⟨h1, h2⟩ := rimBlend_sum (α := α) z hr
  set r := z 0 + z 1
  set s := z 1 / r
  have hrm : r ∈ Icc (0 : ℝ) 1 := ⟨add_nonneg hz.1 hz.2.1, hz.2.2⟩
  have hs : s ∈ Icc (0 : ℝ) 1 := seam_parameter_mem hz
  have hh := hα.height_mem hrm hs
  set h := (1 - s) * α r + s * r
  have hmul : h * s ≤ h := mul_le_of_le_one_right hh.1 hs.2
  refine ⟨⟨by linarith, h2 ▸ mul_nonneg hh.1 hs.1, h1 ▸ hh.2⟩, fun ⟨i0, i1, i2⟩ => ?_⟩
  have hr0 : 0 < r := by linarith
  have hs0 : 0 < s := div_pos i1 hr0
  have hs1 : s < 1 := (div_lt_one hr0).2 (by linarith)
  have hα' := hα.mem_Ioo ⟨hr0, i2⟩
  have hh0 : 0 < h := add_pos (mul_pos (sub_pos.2 hs1) hα'.1) (mul_pos hs0 hr0)
  have hh1 : h < 1 := by
    have := mul_lt_mul_of_pos_left hα'.2 (sub_pos.2 hs1)
    have := mul_lt_mul_of_pos_left (show r < 1 from i2) hs0
    simp only [h]
    linarith
  exact ⟨by nlinarith, h2 ▸ mul_pos hh0 hs0, h1 ▸ hh1⟩

lemma rimBlend_side (hα : IsSideChange α) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    rimBlend α (sidePath 0 t) = sidePath 0 (α t) ∧ rimBlend α (sidePath 1 t) = sidePath 1 t ∧
      rimBlend α (sidePath 2 t) = sidePath 2 t := by
  refine ⟨?_, ?_, ?_⟩
  · rcases eq_or_ne t 0 with rfl | h
    · simp [rimBlend, sidePath, stdTriangleVertex, hα.zero]
    · refine euclideanPlane_ext ?_ ?_ <;> simp [rimBlend, sidePath, stdTriangleVertex]
      field_simp
  · simp [rimBlend, sidePath, stdTriangleVertex, hα.one]
  · rcases eq_or_ne t 1 with rfl | h
    · simp [rimBlend, sidePath, stdTriangleVertex]
    · refine euclideanPlane_ext ?_ ?_ <;> simp [rimBlend, sidePath, stdTriangleVertex]
      field_simp [sub_ne_zero.2 (Ne.symm h)]

lemma continuousOn_rimBlend (hα : IsSideChange α) :
    ContinuousOn (rimBlend α) stdTriangle := by
  intro z hz
  rcases eq_or_ne (z 0 + z 1) 0 with hr | hr
  · have hz0 : z = 0 := by
      ext i; fin_cases i <;> simp <;> linarith [hz.1, hz.2.1]
    subst hz0
    -- the coordinates are at most the new height, which tends to zero
    have hα0 : ContinuousWithinAt (fun w : EuclideanPlane => α (w 0 + w 1) + (w 0 + w 1))
        stdTriangle 0 :=
      ((hα.continuousOn.comp (by fun_prop) fun w hw => ⟨add_nonneg hw.1 hw.2.1, hw.2.2⟩) 0 hz).add
        (by fun_prop)
    refine continuousWithinAt_iff_continuousAt_domRestrict _ hz |>.2 ?_ |>.mono subset_rfl
    have hb : ∀ i : Fin 2, Tendsto (fun w : stdTriangle => rimBlend α w i)
        (𝓝 ⟨0, hz⟩) (𝓝 0) := fun i => by
      refine squeeze_zero' ?_ ?_
        (g := fun w : stdTriangle => α ((w : EuclideanPlane) 0 + (w : EuclideanPlane) 1) +
          ((w : EuclideanPlane) 0 + (w : EuclideanPlane) 1)) ?_
      · refine .of_forall fun w => ?_
        have := (hα.rimBlend_mem w.2).1
        fin_cases i
        exacts [this.1, this.2.1]
      · refine .of_forall fun ⟨w, hw⟩ => ?_
        rcases eq_or_ne (w 0 + w 1) 0 with h | h
        · simp [rimBlend, h, hα.zero]
        have hm := (hα.rimBlend_mem hw).1
        have hsum := (rimBlend_sum (α := α) w h).1
        have hs := seam_parameter_mem hw
        have hrm : w 0 + w 1 ∈ Icc (0 : ℝ) 1 := ⟨add_nonneg hw.1 hw.2.1, hw.2.2⟩
        have := mul_le_of_le_one_left (hα.mem hrm).1 (show 1 - w 1 / (w 0 + w 1) ≤ 1 by
          linarith [hs.1])
        have := mul_le_of_le_one_left hrm.1 hs.2
        fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] <;>
          linarith [hm.1, hm.2.1]
      · have := continuousWithinAt_iff_continuousAt_domRestrict _ hz |>.1 hα0
        simp [ContinuousAt, hα.zero] at this
        exact this
    have h0 : rimBlend α 0 = 0 := by simp [rimBlend]
    rw [ContinuousAt, Set.domRestrict_apply, h0]
    rw [(PiLp.homeomorph 2 fun _ : Fin 2 => ℝ).isInducing.tendsto_nhds_iff, tendsto_pi_nhds]
    exact hb
  · have hc : ContinuousWithinAt (fun w : EuclideanPlane => α (w 0 + w 1)) stdTriangle z :=
      (hα.continuousOn.comp (by fun_prop) fun w hw => ⟨add_nonneg hw.1 hw.2.1, hw.2.2⟩) z hz
    refine ((((show ContinuousWithinAt (fun w : EuclideanPlane => w 0) stdTriangle z by
      fun_prop).mul hc).add (show ContinuousWithinAt
        (fun w : EuclideanPlane => w 1 * (w 0 + w 1)) stdTriangle z by fun_prop)).div
      (show ContinuousWithinAt (fun w : EuclideanPlane => (w 0 + w 1) ^ 2) stdTriangle z by
        fun_prop) (pow_ne_zero 2 hr)).smul continuousWithinAt_id

lemma bijOn_rimBlend (hα : IsSideChange α) :
    BijOn (rimBlend α) stdTriangleInterior stdTriangleInterior := by
  refine ⟨fun z hz => (hα.rimBlend_mem (stdTriangleInterior_subset hz)).2 hz,
    fun z hz w hw h => ?_, fun u hu => ?_⟩
  · have hr : 0 < z 0 + z 1 := by linarith [hz.1, hz.2.1]
    have hr' : 0 < w 0 + w 1 := by linarith [hw.1, hw.2.1]
    obtain ⟨a1, a2⟩ := rimBlend_sum (α := α) z hr.ne'
    obtain ⟨b1, b2⟩ := rimBlend_sum (α := α) w hr'.ne'
    rw [h] at a1 a2
    have hsum : 0 < rimBlend α w 0 + rimBlend α w 1 := by
      have := (hα.rimBlend_mem (stdTriangleInterior_subset hw)).2 hw
      linarith [this.1, this.2.1]
    rw [← a1] at a2
    rw [← b1] at b2
    have hs : z 1 / (z 0 + z 1) = w 1 / (w 0 + w 1) :=
      mul_left_cancel₀ hsum.ne' (a2.symm.trans b2)
    have hs1 := seam_parameter_mem (stdTriangleInterior_subset hz)
    have hrm : z 0 + z 1 ∈ Icc (0 : ℝ) 1 := ⟨hr.le, hz.2.2.le⟩
    have hrm' : w 0 + w 1 ∈ Icc (0 : ℝ) 1 := ⟨hr'.le, hw.2.2.le⟩
    have heq := a1.symm.trans b1
    rw [← hs] at heq
    have hs2 : z 1 / (z 0 + z 1) < 1 := (div_lt_one hr).2 (by linarith [hz.1])
    have hre : z 0 + z 1 = w 0 + w 1 := by
      rcases lt_trichotomy (z 0 + z 1) (w 0 + w 1) with hlt | he | hlt
      · have := mul_lt_mul_of_pos_left (hα.strictMonoOn hrm hrm' hlt) (sub_pos.2 hs2)
        have := mul_le_mul_of_nonneg_left hlt.le hs1.1
        linarith
      · exact he
      · have := mul_lt_mul_of_pos_left (hα.strictMonoOn hrm' hrm hlt) (sub_pos.2 hs2)
        have := mul_le_mul_of_nonneg_left hlt.le hs1.1
        linarith
    rw [hre, div_left_inj' hr'.ne'] at hs
    exact euclideanPlane_ext (by linarith) hs
  · set R := u 0 + u 1
    have hR : 0 < R := by simp only [R]; linarith [hu.1, hu.2.1]
    set s := u 1 / R
    have hs0 : 0 < s := div_pos hu.2.1 hR
    have hs1 : s < 1 := (div_lt_one hR).2 (by simp only [R]; linarith [hu.1])
    have hRm : R ∈ Icc ((1 - s) * α 0 + s * 0) ((1 - s) * α 1 + s * 1) := by
      rw [hα.zero, hα.one]
      exact ⟨by simpa using hR.le, by simpa using hu.2.2.le⟩
    obtain ⟨r, hr, hrR⟩ := intermediate_value_Icc (f := fun r => (1 - s) * α r + s * r) zero_le_one
      ((continuousOn_const.mul hα.continuousOn).add (continuousOn_const.mul continuousOn_id)) hRm
    simp only at hrR
    have hr0 : 0 < r := hr.1.lt_of_ne fun e => by
      rw [← e, hα.zero] at hrR
      linarith
    have hr1 : r < 1 := hr.2.lt_of_ne fun e => by
      rw [e, hα.one] at hrR
      simp only [R] at hrR
      linarith [hu.2.2]
    have hR' : R * s = u 1 := mul_div_cancel₀ _ hR.ne'
    refine ⟨planePoint (r * (1 - s)) (r * s),
      ⟨?_, ?_, ?_⟩, ?_⟩ <;> try simp only [planePoint_zero, planePoint_one]
    · exact mul_pos hr0 (sub_pos.2 hs1)
    · exact mul_pos hr0 hs0
    · linarith
    · have hsum : r * (1 - s) + r * s = r := by ring
      have hrs : r * s / r = s := by field_simp
      obtain ⟨c1, c2⟩ := rimBlend_sum (α := α) (planePoint (r * (1 - s)) (r * s))
        (by rw [planePoint_zero, planePoint_one, hsum]; exact hr0.ne')
      simp only [planePoint_zero, planePoint_one, hsum, hrs] at c1 c2
      have hrR' : (1 - s) * α r + s * r = R := hrR
      rw [hrR'] at c1 c2
      refine euclideanPlane_ext ?_ (c2.trans hR')
      rw [hR'] at c2
      simp only [R] at c1
      linarith

end IsSideChange

/-- The coordinates of a point in the `j`-th of `k` triangles of the fan from the origin. -/
def pieceCoord (k j : ℕ) (z : EuclideanPlane) : EuclideanPlane :=
  planePoint ((j + 1) * (z 0 + z 1) - k * z 1) (k * z 1 - j * (z 0 + z 1))

/-- The `j`-th of `k` triangles of the fan from the origin. -/
def fanPiece (k j : ℕ) : Set EuclideanPlane :=
  {z | z ∈ stdTriangle ∧ j * (z 0 + z 1) ≤ k * z 1 ∧ k * z 1 ≤ (j + 1) * (z 0 + z 1)}

lemma pieceCoord_mem {k j : ℕ} {z : EuclideanPlane} (hz : z ∈ fanPiece k j) :
    pieceCoord k j z ∈ stdTriangle :=
  ⟨by simp [pieceCoord]; linarith [hz.2.2], by simp [pieceCoord]; linarith [hz.2.1],
    by simp [pieceCoord]; linarith [hz.1.2.2]⟩

/-- The point of the `j`-th of `k` triangles of the fan with given coordinates there. -/
def fanPoint (k j : ℕ) (w : EuclideanPlane) : EuclideanPlane :=
  planePoint (w 0 + w 1 - (w 1 + j * (w 0 + w 1)) / k) ((w 1 + j * (w 0 + w 1)) / k)

lemma pieceCoord_fanPoint {k : ℕ} (hk : 0 < k) (j : ℕ) (w : EuclideanPlane) :
    pieceCoord k j (fanPoint k j w) = w := by
  have : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  refine euclideanPlane_ext ?_ ?_ <;>
    simp only [pieceCoord, fanPoint, planePoint_zero, planePoint_one, sub_add_cancel,
      mul_div_cancel₀ _ this] <;> ring

lemma fanPoint_pieceCoord {k : ℕ} (hk : 0 < k) (j : ℕ) (z : EuclideanPlane) :
    fanPoint k j (pieceCoord k j z) = z := by
  have : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  refine euclideanPlane_ext ?_ ?_ <;>
    simp only [pieceCoord, fanPoint, planePoint_zero, planePoint_one] <;> field_simp <;> ring

lemma fanPoint_mem {k j : ℕ} (hj : j < k) {w : EuclideanPlane} (hw : w ∈ stdTriangle) :
    fanPoint k j w ∈ fanPiece k j := by
  have hk : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
  have hj1 : ((j : ℝ) + 1) ≤ k := by exact_mod_cast hj
  have hr : 0 ≤ w 0 + w 1 := add_nonneg hw.1 hw.2.1
  set y := (w 1 + j * (w 0 + w 1)) / k
  have hy : k * y = w 1 + j * (w 0 + w 1) := mul_div_cancel₀ _ hk.ne'
  have hy0 : 0 ≤ y := div_nonneg (add_nonneg hw.2.1 (mul_nonneg (Nat.cast_nonneg j) hr)) hk.le
  have hyr : y ≤ w 0 + w 1 := by
    rw [div_le_iff₀ hk]
    nlinarith [hw.1]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩ <;>
    simp only [fanPoint, planePoint_zero, planePoint_one, sub_add_cancel] <;>
    linarith [hw.1, hw.2.1, hw.2.2]

lemma fanPoint_mem_interior {k j : ℕ} (hj : j < k) {w : EuclideanPlane}
    (hw : w ∈ stdTriangleInterior) : fanPoint k j w ∈ stdTriangleInterior := by
  have hk : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
  have hj1 : ((j : ℝ) + 1) ≤ k := by exact_mod_cast hj
  have hr : 0 < w 0 + w 1 := add_pos hw.1 hw.2.1
  set y := (w 1 + j * (w 0 + w 1)) / k
  have hy0 : 0 < y :=
    div_pos (add_pos_of_pos_of_nonneg hw.2.1 (mul_nonneg (Nat.cast_nonneg j) hr.le)) hk
  have hyr : y < w 0 + w 1 := by
    rw [div_lt_iff₀ hk]
    nlinarith [hw.1]
  refine ⟨?_, ?_, ?_⟩ <;> simp only [fanPoint, planePoint_zero, planePoint_one, sub_add_cancel] <;>
    linarith [hw.2.2]

lemma exists_mem_fanPiece {k : ℕ} (hk : 0 < k) {z : EuclideanPlane} (hz : z ∈ stdTriangle) :
    ∃ j < k, z ∈ fanPiece k j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rcases eq_or_ne (z 0 + z 1) 0 with hr | hr
  · have h1 : z 1 = 0 := by linarith [hz.1, hz.2.1]
    exact ⟨0, hk, hz, by simp [h1], by simp [h1, hz.1]⟩
  have hr0 : 0 < z 0 + z 1 := (add_nonneg hz.1 hz.2.1).lt_of_ne hr.symm
  set u := ((m + 1 : ℕ) : ℝ) * z 1 / (z 0 + z 1) with hu
  have hu0 : 0 ≤ u := div_nonneg (mul_nonneg (Nat.cast_nonneg _) hz.2.1) hr0.le
  have hum : u * (z 0 + z 1) = ((m + 1 : ℕ) : ℝ) * z 1 := div_mul_cancel₀ _ hr
  rcases le_or_gt ⌊u⌋₊ m with h | h
  · refine ⟨⌊u⌋₊, by omega, hz, ?_, ?_⟩
    · rw [← hum]; exact mul_le_mul_of_nonneg_right (Nat.floor_le hu0) hr0.le
    · rw [← hum]; exact mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one u).le hr0.le
  · refine ⟨m, by omega, hz, ?_, ?_⟩
    · rw [← hum]
      refine mul_le_mul_of_nonneg_right (le_trans ?_ (Nat.floor_le hu0)) hr0.le
      exact (Nat.cast_le (α := ℝ)).2 h.le
    · push_cast
      exact mul_le_mul_of_nonneg_left (by linarith [hz.1]) (by positivity)

/-- The spoke shared by the triangle `j` and the next one, in their coordinates. -/
lemma pieceCoord_spoke {k j : ℕ} {z : EuclideanPlane}
    (h : (k : ℝ) * z 1 = (j + 1) * (z 0 + z 1)) :
    pieceCoord k j z = sidePath 2 (1 - (z 0 + z 1)) ∧
      pieceCoord k (j + 1) z = sidePath 0 (z 0 + z 1) := by
  constructor <;> refine euclideanPlane_ext ?_ ?_ <;>
    simp [pieceCoord, sidePath, stdTriangleVertex] <;> linarith

/-- A point that two triangles of the fan share is the origin or on the spoke between neighbours. -/
lemma fanPiece_overlap {k i j : ℕ} {z : EuclideanPlane} (hi : z ∈ fanPiece k i)
    (hj : z ∈ fanPiece k j) (hij : i < j) :
    z = 0 ∨ j = i + 1 ∧ (k : ℝ) * z 1 = (i + 1) * (z 0 + z 1) := by
  have hr0 : 0 ≤ z 0 + z 1 := add_nonneg hi.1.1 hi.1.2.1
  rcases hr0.eq_or_lt with hr | hr
  · left
    ext l
    fin_cases l <;> simp <;> linarith [hi.1.1, hi.1.2.1]
  · right
    have hle : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
    have h : (j : ℝ) * (z 0 + z 1) ≤ (i + 1) * (z 0 + z 1) := hj.2.1.trans hi.2.2
    have hje : (j : ℝ) = i + 1 := le_antisymm (le_of_mul_le_mul_right h hr) hle
    refine ⟨by exact_mod_cast hje, le_antisymm hi.2.2 ?_⟩
    rw [← hje]
    exact hj.2.1

/-- An inner point of the triangle is inside a triangle of the fan or inside a spoke. -/
lemma fanPiece_cases {k j : ℕ} {z : EuclideanPlane} (hj : j < k) (hz : z ∈ stdTriangleInterior)
    (hp : z ∈ fanPiece k j) :
    pieceCoord k j z ∈ stdTriangleInterior ∨
      ∃ i, i + 1 < k ∧ (k : ℝ) * z 1 = (i + 1) * (z 0 + z 1) := by
  have hr : 0 < z 0 + z 1 := by linarith [hz.1, hz.2.1]
  rcases hp.2.1.eq_or_lt with h | h
  · right
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, (Nat.succ_pred_eq_of_ne_zero fun h0 => by
      rw [h0] at h
      have : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
      simp at h
      rcases h with h | h <;> [linarith; linarith [hz.2.1]]).symm⟩
    exact ⟨i, hj, by push_cast at h; linarith⟩
  rcases hp.2.2.eq_or_lt with h' | h'
  · right
    refine ⟨j, (Nat.succ_le_of_lt hj).lt_of_ne fun e => ?_, h'⟩
    have hk : (k : ℝ) = j + 1 := by exact_mod_cast e.symm
    rw [hk] at h'
    linarith [mul_left_cancel₀ (show ((j : ℝ) + 1) ≠ 0 by positivity) h', hz.1]
  · left
    refine ⟨?_, ?_, ?_⟩ <;> simp [pieceCoord] <;> linarith [hz.2.2]

namespace IdealTriangulation

variable {S : MarkedSurface} (T : IdealTriangulation S)

/-- Two different sides on one edge agree in a change of parameter of the second run against the
first. -/
lemma exists_sideChange {p q : Fin T.numFaces × Fin 3} (hne : p ≠ q)
    (h : T.side p.1 p.2 = T.side q.1 q.2) :
    ∃ α, IsSideChange α ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      T.face q.1 (sidePath q.2 (α t)) = T.face p.1 (sidePath p.2 (1 - t)) := by
  obtain ⟨b, θ, hθc, hθm, h0, h1, he⟩ :=
    T.exists_seam (f₁ := p.1) (f₂ := q.1) (n₁ := p.2) (n₂ := q.2) h.symm
  have hθ : IsSideChange θ := ⟨hθc, hθm, h0, h1⟩
  cases b with
  | false =>
    refine ⟨θ, hθ, fun t ht => ?_⟩
    have := he (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    simpa using this.symm
  | true =>
    exfalso
    simp only [if_true] at he
    obtain ⟨e₀, -, e₂⟩ := T.sideEnd_opposite hne h
    have hp := (T.sideParam_bijOn_and_ends p.1 p.2).1
    have hq := (T.sideParam_bijOn_and_ends q.1 q.2).1
    have key : EqOn (fun s => T.sideParam q.1 q.2 (θ s)) (T.sideParam p.1 p.2) (Icc 0 1) := by
      refine EqOn.of_subset_closure (s := Ioo 0 1) (fun s hs => ?_)
        ((T.continuousOn_sideParam _ _).comp hθc fun s hs => hθ.mem hs)
        (T.continuousOn_sideParam _ _) Ioo_subset_Icc_self (closure_Ioo (zero_ne_one' ℝ)).ge
      refine (T.edge (T.side p.1 p.2)).injOn (hq.mapsTo (hθ.mem_Ioo hs)) (hp.mapsTo hs) ?_
      rw [T.edge_sideParam p.1 p.2 (Ioo_subset_Icc_self hs), h,
        T.edge_sideParam q.1 q.2 (hθ.mem (Ioo_subset_Icc_self hs))]
      exact (he s (Ioo_subset_Icc_self hs)).symm
    have k1 := key (right_mem_Icc.2 zero_le_one)
    simp only [h1] at k1
    have hne' : ∀ k : Fin 3, k + 1 ≠ k := by decide
    rw [sideEnd, sideEnd, if_pos rfl, if_neg (hne' _)] at e₀ e₂
    exact e₂ (e₀.trans k1)

/-- The sides met by turning about a vertex: the faces at `k` corners `c`, and the spokes between
them. -/
structure IsFanMap (k : ℕ) (c : ℕ → Fin T.numFaces × Fin 3) (G : EuclideanPlane → S.carrier) :
    Prop where
  continuousOn : ContinuousOn G stdTriangle
  injOn : InjOn G stdTriangleInterior
  zero : G 0 = T.face (c 0).1 (stdTriangleVertex ((c 0).2 + 1))
  image_interior : G '' stdTriangleInterior =
    (⋃ j < k, T.face (c j).1 '' stdTriangleInterior) ∪
      ⋃ j ∈ {j | j + 1 < k}, (T.edge (T.side (c j).1 (c j).2)).inner
  first : BijOn (fun t => G (polygonRim (k + 2) t)) (Ioo 0 1)
    (T.edge (T.side (c 0).1 ((c 0).2 + 1))).inner
  middle : ∀ j < k, BijOn (fun t => G (polygonRim (k + 2) t)) (Ioo ((j : ℝ) + 1) (j + 2))
    (T.edge (T.side (c j).1 ((c j).2 + 2))).inner
  last : BijOn (fun t => G (polygonRim (k + 2) t)) (Ioo ((k : ℝ) + 1) (k + 2))
    (T.edge (T.side (c (k - 1)).1 (c (k - 1)).2)).inner
  spokes : T.gluing.NextCorner (c (k - 1)) (c 0) → ∀ t ∈ Icc (0 : ℝ) 1,
    G (t • EuclideanSpace.single 0 1) = G (t • EuclideanSpace.single 1 1)
  mark : ∀ j < k, G (polygonRim (k + 2) ((j : ℝ) + 1)) =
    T.face (c j).1 (stdTriangleVertex ((c j).2 + 2))
  mark_last : G (polygonRim (k + 2) ((k : ℝ) + 1)) =
    T.face (c (k - 1)).1 (stdTriangleVertex (c (k - 1)).2)

/-- Consecutive corners in different faces glue to a map of the triangle, the vertex at the
origin. -/
theorem exists_fanMap {k : ℕ} (hk : 0 < k) {c : ℕ → Fin T.numFaces × Fin 3}
    (hnext : ∀ j, j + 1 < k → T.gluing.NextCorner (c j) (c (j + 1)))
    (hinj : ∀ i < k, ∀ j < k, (c i).1 = (c j).1 → i = j) :
    ∃ G, T.IsFanMap k c G := by
  classical
  have hmatch : ∀ a b, T.gluing.NextCorner a b → ∃ α, IsSideChange α ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      T.face b.1 (sidePath (b.2 + 1) (α t)) = T.face a.1 (sidePath a.2 (1 - t)) := fun a b h =>
    T.exists_sideChange (p := a) (q := (b.1, b.2 + 1)) (Ne.symm h.2) h.1.symm
  let pre : ℕ → ℕ := fun j => if j = 0 then k - 1 else j - 1
  have hα : ∀ j, ∃ α, IsSideChange α ∧ (T.gluing.NextCorner (c (pre j)) (c j) →
      ∀ t ∈ Icc (0 : ℝ) 1, T.face (c j).1 (sidePath ((c j).2 + 1) (α t)) =
        T.face (c (pre j)).1 (sidePath (c (pre j)).2 (1 - t))) := fun j => by
    by_cases h : T.gluing.NextCorner (c (pre j)) (c j)
    · obtain ⟨α, h1, h2⟩ := hmatch _ _ h
      exact ⟨α, h1, fun _ => h2⟩
    · exact ⟨id, isSideChange_id, fun h' => absurd h' h⟩
  choose α hα hαm using hα
  set M : ℕ → EuclideanPlane → EuclideanPlane := fun j z =>
    triangleTurn ((c j).2 + 1) (rimBlend (α j) z)
  set piece : ℕ → EuclideanPlane → S.carrier := fun j z => T.face (c j).1 (M j z)
  have h21 : ∀ n : Fin 3, 2 + (n + 1) = n ∧ 1 + (n + 1) = n + 2 ∧ 0 + (n + 1) = n + 1 := by
    decide
  have hp0 : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, piece j (sidePath 0 t) =
      T.face (c j).1 (sidePath ((c j).2 + 1) (α j t)) := fun j t ht => by
    simp only [piece, M, ((hα j).rimBlend_side ht).1, triangleTurn_sidePath, (h21 _).2.2]
  have hp1 : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, piece j (sidePath 1 t) =
      T.face (c j).1 (sidePath ((c j).2 + 2) t) := fun j t ht => by
    simp only [piece, M, ((hα j).rimBlend_side ht).2.1, triangleTurn_sidePath, (h21 _).2.1]
  have hp2 : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, piece j (sidePath 2 t) =
      T.face (c j).1 (sidePath (c j).2 t) := fun j t ht => by
    simp only [piece, M, ((hα j).rimBlend_side ht).2.2, triangleTurn_sidePath, (h21 _).1]
  have hpc : ∀ j, ContinuousOn (piece j) stdTriangle := fun j =>
    (T.face_continuousOn _).comp ((continuous_triangleTurn _).comp_continuousOn
      (hα j).continuousOn_rimBlend) fun z hz => triangleTurn_mem _ ((hα j).rimBlend_mem hz).1
  have hturnI : ∀ d, BijOn (triangleTurn d) stdTriangleInterior stdTriangleInterior := fun d =>
    InvOn.bijOn (f' := triangleTurn (-d))
      ⟨fun z _ => by rw [triangleTurn_add, neg_add_cancel, triangleTurn_zero],
        fun z _ => by rw [triangleTurn_add, add_neg_cancel, triangleTurn_zero]⟩
      (fun z hz => triangleTurn_mem_interior _ hz) fun z hz => triangleTurn_mem_interior _ hz
  have hMI : ∀ j, BijOn (M j) stdTriangleInterior stdTriangleInterior := fun j =>
    (hturnI _).comp (hα j).bijOn_rimBlend
  have hagree : ∀ j, j + 1 < k → ∀ t ∈ Icc (0 : ℝ) 1,
      piece (j + 1) (sidePath 0 t) = piece j (sidePath 2 (1 - t)) := fun j hj t ht => by
    rw [hp0 _ _ ht, hp2 _ _ ⟨by linarith [ht.2], by linarith [ht.1]⟩]
    simpa [pre] using hαm (j + 1) (by simpa [pre] using hnext j hj) t ht
  have hs00 : sidePath 0 0 = 0 := by simp [sidePath, stdTriangleVertex]
  have hs21 : sidePath 2 1 = 0 := by simp [sidePath, stdTriangleVertex]
  have horig : ∀ j < k, piece j 0 = piece 0 0 := fun j hj => by
    induction j with
    | zero => rfl
    | succ j ih =>
      have := hagree j hj 0 (left_mem_Icc.2 zero_le_one)
      rw [hs00, sub_zero, hs21] at this
      rw [this, ih (by omega)]
  let J : EuclideanPlane → ℕ := fun z => if h : ∃ j < k, z ∈ fanPiece k j then h.choose else 0
  let G : EuclideanPlane → S.carrier := fun z => piece (J z) (pieceCoord k (J z) z)
  have hG : ∀ j < k, ∀ z ∈ fanPiece k j, G z = piece j (pieceCoord k j z) := fun j hj z hz => by
    have h : ∃ j < k, z ∈ fanPiece k j := ⟨j, hj, hz⟩
    show piece (J z) _ = _
    simp only [J, dif_pos h]
    obtain ⟨hi, hzi⟩ := h.choose_spec
    generalize h.choose = i at hi hzi ⊢
    have key : ∀ i j, i < j → j < k → z ∈ fanPiece k i → z ∈ fanPiece k j →
        piece i (pieceCoord k i z) = piece j (pieceCoord k j z) := fun i j hij hj hzi hzj => by
      rcases fanPiece_overlap hzi hzj hij with rfl | ⟨rfl, h⟩
      · have h0 : ∀ l, pieceCoord k l 0 = 0 := fun l =>
          euclideanPlane_ext (by simp [pieceCoord]) (by simp [pieceCoord])
        rw [h0, h0, horig i (hij.trans hj), horig j hj]
      · obtain ⟨e1, e2⟩ := pieceCoord_spoke h
        rw [e1, e2]
        exact (hagree i hj _ ⟨add_nonneg hzi.1.1 hzi.1.2.1, hzi.1.2.2⟩).symm
    rcases lt_trichotomy i j with h | rfl | h
    exacts [key i j h hj hzi hz, rfl, (key j i h hi hz hzi).symm]
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  -- a point of a triangle of the fan
  have hsurj : ∀ j < k, ∀ w ∈ stdTriangleInterior,
      ∃ z ∈ stdTriangleInterior, z ∈ fanPiece k j ∧ pieceCoord k j z = w := fun j hj w hw =>
    ⟨_, fanPoint_mem_interior hj hw, fanPoint_mem hj (stdTriangleInterior_subset hw),
      pieceCoord_fanPoint hk j w⟩
  -- a point of a spoke
  have hspoke : ∀ i, i + 1 < k → ∀ z ∈ stdTriangle, (k : ℝ) * z 1 = (i + 1) * (z 0 + z 1) →
      G z = T.face (c i).1 (sidePath (c i).2 (1 - (z 0 + z 1))) := fun i hi z hz h => by
    have hp : z ∈ fanPiece k i := ⟨hz, by rw [h]; nlinarith [hz.1, hz.2.1], h.le⟩
    rw [hG i (by omega) z hp, (pieceCoord_spoke h).1, hp2 _ _ ⟨by linarith [hz.2.2],
      by linarith [hz.1, hz.2.1]⟩]
  have hspokeI : ∀ i, i + 1 < k → ∀ z ∈ stdTriangleInterior,
      (k : ℝ) * z 1 = (i + 1) * (z 0 + z 1) →
      G z ∈ (T.edge (T.side (c i).1 (c i).2)).inner := fun i hi z hz h => by
    rw [hspoke i hi z (stdTriangleInterior_subset hz) h]
    exact (T.face_side _ _).mapsTo (sidePath_image _ ▸ mem_image_of_mem _
      ⟨by linarith [hz.2.2], by linarith [hz.1, hz.2.1]⟩)
  have hfaceI : ∀ j < k, ∀ z ∈ stdTriangleInterior, z ∈ fanPiece k j →
      pieceCoord k j z ∈ stdTriangleInterior →
      G z ∈ T.face (c j).1 '' stdTriangleInterior := fun j hj z _ hp hin => by
    rw [hG j hj z hp]
    exact mem_image_of_mem _ ((hMI j).mapsTo hin)
  have hrim : ∀ j < k, ∀ t ∈ Icc ((j : ℝ) + 1) (j + 2),
      G (polygonRim ((k : ℝ) + 2) t) = T.face (c j).1 (sidePath ((c j).2 + 2) (t - 1 - j)) :=
    fun j hj t ht => by
      have hj1 : ((j : ℝ) + 1) ≤ k := by exact_mod_cast hj
      have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      set u := (t - 1) / ((k : ℝ) + 2 - 2) with hu
      have hku : (k : ℝ) * u = t - 1 := by
        rw [hu, add_sub_cancel_right]; exact mul_div_cancel₀ _ hk'.ne'
      have hu1 : u ∈ Icc (0 : ℝ) 1 := by
        constructor <;> nlinarith [ht.1, ht.2]
      have e : polygonRim ((k : ℝ) + 2) t = planePoint (1 - u) u := by
        rw [polygonRim_of_mem_middle ⟨by linarith [ht.1], by linarith [ht.2]⟩]
        exact euclideanPlane_ext (by simp [hu]) (by simp [hu])
      have hp : planePoint (1 - u) u ∈ fanPiece k j := by
        refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩ <;> simp only [planePoint_zero, planePoint_one,
          sub_add_cancel] <;> linarith [hu1.1, hu1.2, ht.1, ht.2]
      rw [e, hG j hj _ hp, show pieceCoord k j (planePoint (1 - u) u) = sidePath 1 (t - 1 - j) by
        refine euclideanPlane_ext ?_ ?_ <;> simp [pieceCoord, sidePath, stdTriangleVertex] <;>
          linarith, hp1 _ _ ⟨by linarith [ht.1], by linarith [ht.2]⟩]
  have hfirst : ∀ t ∈ Icc (0 : ℝ) 1, G (t • EuclideanSpace.single 0 1) =
      T.face (c 0).1 (sidePath ((c 0).2 + 1) (α 0 t)) := fun t ht => by
    have hp : t • EuclideanSpace.single 0 1 ∈ fanPiece k 0 := by
      refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩ <;> simp [ht.1, ht.2]
    rw [hG 0 hk _ hp, show pieceCoord k 0 (t • EuclideanSpace.single 0 1) = sidePath 0 t from
      euclideanPlane_ext (by simp [pieceCoord, sidePath, stdTriangleVertex])
        (by simp [pieceCoord, sidePath, stdTriangleVertex]), hp0 _ _ ht]
  have hlast : ∀ t ∈ Icc (0 : ℝ) 1, G (t • EuclideanSpace.single 1 1) =
      T.face (c (k - 1)).1 (sidePath (c (k - 1)).2 (1 - t)) := fun t ht => by
    have hc1 : ((k - 1 : ℕ) : ℝ) = k - 1 := by rw [Nat.cast_sub hk]; simp
    have hp : t • EuclideanSpace.single 1 1 ∈ fanPiece k (k - 1) := by
      refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩ <;> simp [ht.1, ht.2, hc1]
      nlinarith [ht.1]
    rw [hG _ (by omega) _ hp, show pieceCoord k (k - 1) (t • EuclideanSpace.single 1 1) =
      sidePath 2 (1 - t) from euclideanPlane_ext
        (by simp [pieceCoord, sidePath, stdTriangleVertex, hc1])
        (by simp [pieceCoord, sidePath, stdTriangleVertex, hc1]; ring),
      hp2 _ _ ⟨by linarith [ht.2], by linarith [ht.1]⟩]
  have hsideBij : ∀ f n, BijOn (fun s => T.face f (sidePath n s)) (Ioo 0 1)
      (T.edge (T.side f n)).inner := fun f n =>
    (T.face_side f n).comp (sidePath_image n ▸ (sidePath_injective n).injOn.bijOn_image)
  refine ⟨G, ?_, ?_, ?_, ?_, ?_, fun j hj => ?_, ?_, fun hcyc t ht => ?_, fun j hj => ?_, ?_⟩
  · -- continuity
    have hcl : ∀ j : Fin k, IsClosed (fanPiece k j) := fun j => by
      simp only [fanPiece, ofPred_and]
      exact isCompact_stdTriangle.isClosed.inter ((isClosed_le (by fun_prop) (by fun_prop)).inter
        (isClosed_le (by fun_prop) (by fun_prop)))
    refine (LocallyFinite.continuousOn_iUnion (locallyFinite_of_finite _) hcl fun j =>
      ((hpc j).comp ?_ fun z hz => pieceCoord_mem hz).congr (hG j j.2)).mono fun z hz => ?_
    · refine Continuous.continuousOn ?_
      exact continuous_iff_continuousAt.2 fun z => contDiffAt_planePoint (n := 0)
        (by fun_prop) (by fun_prop) |>.continuousAt
    · obtain ⟨j, hj, hp⟩ := exists_mem_fanPiece hk hz
      exact mem_iUnion.2 ⟨⟨j, hj⟩, hp⟩
  · -- injectivity inside
    intro z hz w hw h
    obtain ⟨i, hi, hpz⟩ := exists_mem_fanPiece hk (stdTriangleInterior_subset hz)
    obtain ⟨j, hj, hpw⟩ := exists_mem_fanPiece hk (stdTriangleInterior_subset hw)
    rcases fanPiece_cases hi hz hpz with hzi | ⟨a, ha, hza⟩ <;>
      rcases fanPiece_cases hj hw hpw with hwi | ⟨b, hb, hwb⟩
    · rw [hG i hi z hpz, hG j hj w hpw] at h
      obtain ⟨hf, he⟩ := T.eq_of_face_eq_interior (stdTriangleInterior_subset ((hMI i).mapsTo hzi))
        ((hMI j).mapsTo hwi) h
      obtain rfl := hinj i hi j hj hf
      have h' := (hMI i).injOn hzi hwi he
      have h0 := congrArg (fun v : EuclideanPlane => v 0 + v 1) h'
      have h1 := congrArg (fun v : EuclideanPlane => v 1) h'
      simp only [pieceCoord, planePoint_zero, planePoint_one] at h0 h1
      have e : z 0 + z 1 = w 0 + w 1 := by linarith
      rw [e] at h1
      have e1 : z 1 = w 1 := mul_left_cancel₀ hk'.ne' (by linarith)
      exact euclideanPlane_ext (by linarith) e1
    · exact absurd (hfaceI i hi z hz hpz hzi)
        (disjoint_left.1 (T.edge_face_disjoint _ _) (h ▸ hspokeI b hb w hw hwb))
    · exact absurd (h ▸ hfaceI j hj w hw hpw hwi)
        (disjoint_left.1 (T.edge_face_disjoint _ _) (hspokeI a ha z hz hza))
    · have hab : T.side (c a).1 (c a).2 = T.side (c b).1 (c b).2 := by
        by_contra hne
        exact disjoint_left.1 (T.edge_disjoint hne) (hspokeI a ha z hz hza)
          (h ▸ hspokeI b hb w hw hwb)
      have : a = b := by
        by_contra hne
        obtain ⟨h1, h2⟩ := hnext a ha
        have he := T.gluing.eq_of_side_eq (a := c a) (b := ((c (a + 1)).1, (c (a + 1)).2 + 1))
          (c := c b) h1 hab.symm h2 fun e => hne (hinj a (by omega) b (by omega)
            (congrArg Prod.fst e).symm)
        obtain rfl := hinj (a + 1) ha b (by omega) (congrArg Prod.fst he :)
        exact (show ∀ n : Fin 3, n + 1 ≠ n by decide) _ (congrArg Prod.snd he)
      subst this
      rw [hspoke a ha z (stdTriangleInterior_subset hz) hza,
        hspoke a ha w (stdTriangleInterior_subset hw) hwb] at h
      have e := (hsideBij _ _).injOn ⟨by linarith [hz.2.2], by linarith [hz.1, hz.2.1]⟩
        ⟨by linarith [hw.2.2], by linarith [hw.1, hw.2.1]⟩ h
      have e0 : z 0 + z 1 = w 0 + w 1 := by linarith
      rw [e0, ← hwb] at hza
      exact euclideanPlane_ext (by linarith [mul_left_cancel₀ hk'.ne' hza])
        (mul_left_cancel₀ hk'.ne' hza)
  · -- the value at the origin
    have := hfirst 0 (left_mem_Icc.2 zero_le_one)
    rw [zero_smul] at this
    rw [this, (hα 0).zero, sidePath]
    simp
  · -- the image of the inside
    refine subset_antisymm ?_ (union_subset (iUnion₂_subset fun j hj => ?_)
      (iUnion₂_subset fun i (hi : i + 1 < k) => ?_))
    · rintro _ ⟨z, hz, rfl⟩
      obtain ⟨j, hj, hp⟩ := exists_mem_fanPiece hk (stdTriangleInterior_subset hz)
      rcases fanPiece_cases hj hz hp with h | ⟨i, hi, h⟩
      · exact .inl (mem_iUnion₂.2 ⟨j, hj, hfaceI j hj z hz hp h⟩)
      · exact .inr (mem_iUnion₂.2 ⟨i, hi, hspokeI i hi z hz h⟩)
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨w, hw, rfl⟩ := (hMI j).surjOn hy
      obtain ⟨z, hz, hp, rfl⟩ := hsurj j hj w hw
      exact ⟨z, hz, hG j hj z hp⟩
    · intro x hx
      obtain ⟨s, hs, rfl⟩ := (hsideBij _ _).surjOn hx
      have hi' : ((i : ℝ) + 1) < k := by exact_mod_cast hi
      have hy0 : 0 < (1 - s) * ((i + 1) / k) := mul_pos (sub_pos.2 hs.2) (by positivity)
      have hy1 : (1 - s) * ((i + 1) / k) < 1 - s :=
        mul_lt_of_lt_one_right (sub_pos.2 hs.2) ((div_lt_one hk').2 hi')
      refine ⟨planePoint (1 - s - (1 - s) * ((i + 1) / k)) ((1 - s) * ((i + 1) / k)),
        ⟨?_, ?_, ?_⟩, ?_⟩
      · rw [planePoint_zero]; linarith
      · rw [planePoint_one]; exact hy0
      · rw [planePoint_zero, planePoint_one]; linarith [hs.1]
      · rw [hspoke i hi]
        · simp
        · refine ⟨?_, ?_, ?_⟩
          · rw [planePoint_zero]; linarith
          · rw [planePoint_one]; exact hy0.le
          · rw [planePoint_zero, planePoint_one]; linarith [hs.1]
        · simp only [planePoint_zero, planePoint_one, sub_add_cancel]
          field_simp
  · -- the first side at the origin
    refine ((hsideBij _ _).comp (hα 0).bijOn_Ioo).congr fun t ht => ?_
    rw [polygonRim_of_le_one ht.2.le, hfirst t (Ioo_subset_Icc_self ht)]
    rfl
  · -- the sides opposite the origin
    have hb : BijOn (fun t : ℝ => t - 1 - j) (Ioo ((j : ℝ) + 1) (j + 2)) (Ioo 0 1) :=
      BijOn.mk (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
        (fun a _ b _ h => by simpa using h) fun s hs =>
          ⟨s + 1 + j, ⟨by linarith [hs.1], by linarith [hs.2]⟩, by ring⟩
    exact ((hsideBij _ _).comp hb).congr fun t ht => (hrim j hj t (Ioo_subset_Icc_self ht)).symm
  · -- the last side at the origin
    have hb : BijOn (fun t : ℝ => t - ((k : ℝ) + 1)) (Ioo ((k : ℝ) + 1) (k + 2)) (Ioo 0 1) :=
      BijOn.mk (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
        (fun a _ b _ h => sub_left_injective h) fun s hs =>
          ⟨s + ((k : ℝ) + 1), ⟨by linarith [hs.1], by linarith [hs.2]⟩, by ring⟩
    refine ((hsideBij _ _).comp hb).congr fun t ht => ?_
    rw [polygonRim_of_le (by linarith) (by linarith [ht.1]),
      hlast _ ⟨by linarith [ht.2], by linarith [ht.1]⟩]
    exact congrArg (fun v => T.face _ (sidePath _ v)) (by ring)
  · rw [hfirst t ht, hlast t ht]
    exact hαm 0 (by simpa [pre] using hcyc) t ht
  · -- the corners of the polygon
    rw [hrim j hj _ ⟨le_rfl, by linarith⟩]
    simp [sidePath]
  · rw [polygonRim_of_le (by linarith) (by linarith),
      hlast _ ⟨by linarith, by linarith⟩]
    norm_num [sidePath]

end IdealTriangulation

end Canon

end
