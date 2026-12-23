/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.FrameSign.CrossingCutManifold
import Canon.Lemmas.Skein.Kauffman.SmoothingBands

/-!
# Closing a cut of a crossing in a manifold

The outside of a crossing of a family of bands of a manifold consists of the bands which miss the
box of the crossing and of two strips joining the four faces of the box
(`Skein.KauffmanSphere.IsCrossingCutM`).  This file closes the two strips up again, in the box,
by two strips of `ℝ³` seen through the chart of the crossing: the two strands of the crossing
itself, or the two bands of one of its smoothings.  The result is not yet a family of bands but a
system of pieces, each of which continues into the next one: the hypotheses of the gluing of
pieces into bands, together with the set which the pieces sweep out.

## Main definitions

* `Skein.KauffmanSphere.IsBoxStrip`: a strip of `ℝ³` which runs in the box of the crossing from
  one face to another one, with flat ends.
* `Skein.KauffmanSphere.boxStrand`: the strand of the standard crossing which enters the box
  through a given face.
* `Skein.KauffmanSphere.IsPieceSystem`: a system of pieces of bands of a manifold which continue
  each other.
* `Skein.KauffmanSphere.closingPiece`, `Skein.KauffmanSphere.closingLength`,
  `Skein.KauffmanSphere.closingPerm`: the pieces of a closed cut, their lengths, and the
  permutation sending a piece to the piece which continues it.

## Main results

* `Skein.KauffmanSphere.IsCrossingCutM.reverse`: the second strip of a cut may be run backwards
  and turned over.
* `Skein.KauffmanSphere.IsCrossingCutM.directed_or_reverse`: for every pairing of the four faces
  of the box, the strips of a cut, or those of the cut with its second strip reversed, end on
  faces paired with faces on which a strip begins.
* `Skein.KauffmanSphere.IsCrossingCutM.closing`: the pieces of a cut closed by two strips of the
  box form a system of pieces which continue each other.
* `Skein.KauffmanSphere.IsCrossingCutM.closing_boxStrand`,
  `Skein.KauffmanSphere.IsCrossingCutM.closing_smoothing`: the cases of the strands of the
  crossing and of the bands of a smoothing, with the sets swept out.
* `Skein.KauffmanSphere.iUnion_image_reverse`: reversing the second strip of a cut does not
  change the set which the strips of the cut sweep out between their ends.
-/

open scoped Manifold ContDiff Topology

open Set Function

noncomputable section

namespace Skein

namespace KauffmanSphere

/-! ### Strips in the box -/

/-- A strip of `ℝ³` which runs in the box of the crossing from the face `d` to the face `d'`,
over the parameters `[-9/4, 9/4] × [-1, 1]`: it is smooth; it begins as the flat strip along the
direction `d`, run through inwards, and ends as the flat strip along the direction `d'`, run
through outwards; it is an embedding of the rectangle in the box, and between its two ends it
lies in the open box. -/
structure IsBoxStrip (σ : ℝ × ℝ → E3) (d d' : Fin 4) : Prop where
  /-- The strip is smooth. -/
  contDiff : ContDiff ℝ ∞ σ
  /-- The strip begins as a flat strip along the direction `d`, run through inwards. -/
  apply_of_le : ∀ r t, r ≤ -(3 / 2) → |t| ≤ 1 → σ (r, t) = flatEnd (axis d) (1 / 4 - r) (-t)
  /-- The strip ends as a flat strip along the direction `d'`, run through outwards. -/
  apply_of_ge : ∀ r t, 3 / 2 ≤ r → |t| ≤ 1 → σ (r, t) = flatEnd (axis d') (r + 1 / 4) t
  /-- The strip is immersed. -/
  injective_fderiv : ∀ r t, |t| ≤ 1 → Injective (fderiv ℝ σ (r, t))
  /-- The strip is injective. -/
  inj : ∀ r r' t t', |t| ≤ 1 → |t'| ≤ 1 → σ (r, t) = σ (r', t') → r = r' ∧ t = t'
  /-- The strip lies in the box. -/
  mem_crossBox : ∀ r t, |r| ≤ 9 / 4 → |t| ≤ 1 → σ (r, t) ∈ crossBox
  /-- Between its ends the strip lies in the open box. -/
  abs_lt : ∀ r t, |r| < 9 / 4 → |t| ≤ 1 → ∀ k, |σ (r, t) k| < 5 / 2

/-- The band of a smoothing around a corner is a strip in the box. -/
theorem isBoxStrip_smoothingStrip {d d' : Fin 4} (hd : d' = d + 1 ∨ d' = d + 3) :
    IsBoxStrip (smoothingStrip (axis d) (axis d')) d d' where
  contDiff := contDiff_smoothingStrip _ _
  apply_of_le _ _ hr ht := smoothingStrip_of_le hd hr ht
  apply_of_ge _ _ hr ht := smoothingStrip_of_ge hd hr ht
  injective_fderiv _ _ ht := injective_fderiv_smoothingStrip hd ht
  inj _ _ _ _ ht ht' h := smoothingStrip_inj hd ht ht' h
  mem_crossBox r t hr ht := by
    have h : smoothingStrip (axis d) (axis d') (r, t) ∈
        smoothingRegion (axis d) (axis d') ∩ crossBox := by
      rw [← image_smoothingStrip hd]
      exact ⟨(r, t), ⟨abs_le.1 hr, abs_le.1 ht⟩, rfl⟩
    exact h.2
  abs_lt _ _ hr ht k := abs_smoothingStrip_lt hd hr ht k

/-! ### The strands of the crossing -/

/-- The change of the lengthwise parameter of a strand of the crossing: a smooth increasing
function equal to `r - 1/4` for `r ≤ -3/2` and to `r + 1/4` for `3/2 ≤ r`, so that it carries the
interval `[-9/4, 9/4]` of the parameters of a strip in the box onto the interval `[-5/2, 5/2]`
over which a strand crosses the box. -/
def strandShift (r : ℝ) : ℝ := r - 1 / 4 + Real.smoothTransition ((r + 3 / 2) / 3) / 2

/-- The strand of the standard crossing which enters the box through the face `d` and leaves it
through the opposite face, parametrised lengthwise by `q.1`, in `[-5/2, 5/2]`, and across by
`q.2`: the flat strip along the direction `d`, run through inwards, lifted or lowered by the hill
of the crossing; the strands through the faces `0` and `2` form the upper band, those through
the faces `1` and `3` the lower one. -/
def boxStrand (d : Fin 4) (q : ℝ × ℝ) : E3 :=
  !₂[-q.1 * (axis d).1 + q.2 / 4 * (axis d).2, -q.1 * (axis d).2 - q.2 / 4 * (axis d).1,
    (-1) ^ (d : ℕ) * hill q.1]

/-- The change of parameter of a strand is smooth. -/
theorem contDiff_strandShift : ContDiff ℝ ∞ strandShift :=
  (contDiff_id.sub contDiff_const).add
    ((Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const 3)).div_const
      2)

/-- Near the beginning the change of parameter of a strand is a shift by `-1/4`. -/
theorem strandShift_of_le {r : ℝ} (h : r ≤ -(3 / 2)) : strandShift r = r - 1 / 4 := by
  rw [strandShift, Real.smoothTransition.zero_of_nonpos (by linarith), zero_div, add_zero]

/-- Near the end the change of parameter of a strand is a shift by `1/4`. -/
theorem strandShift_of_ge {r : ℝ} (h : 3 / 2 ≤ r) : strandShift r = r + 1 / 4 := by
  rw [strandShift, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

/-- The change of parameter of a strand has positive speed. -/
theorem deriv_strandShift_pos (r : ℝ) : 0 < deriv strandShift r := by
  have hM : ContDiff ℝ ∞ fun x : ℝ => Real.smoothTransition ((x + 3 / 2) / 3) :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const 3)
  have hmono : Monotone fun x : ℝ => Real.smoothTransition ((x + 3 / 2) / 3) := fun x y hxy =>
    Real.smoothTransition.monotone (by linarith)
  have hd : HasDerivAt strandShift
      (1 + deriv (fun x : ℝ => Real.smoothTransition ((x + 3 / 2) / 3)) r / 2) r :=
    ((hasDerivAt_id r).sub_const (1 / 4)).add
      (((hM.differentiable (by simp)).differentiableAt).hasDerivAt.div_const 2)
  rw [hd.deriv]
  linarith [hmono.deriv_nonneg (x := r)]

/-- The change of parameter of a strand is strictly increasing. -/
theorem strictMono_strandShift : StrictMono strandShift :=
  strictMono_of_deriv_pos deriv_strandShift_pos

/-- The change of parameter of a strand carries `[-9/4, 9/4]` into `[-5/2, 5/2]`. -/
theorem abs_strandShift_le {r : ℝ} (h : |r| ≤ 9 / 4) : |strandShift r| ≤ 5 / 2 := by
  have h1 : strandShift (-(9 / 4)) = -(5 / 2) := by
    rw [strandShift_of_le (by norm_num)]
    norm_num
  have h2 : strandShift (9 / 4) = 5 / 2 := by
    rw [strandShift_of_ge (by norm_num)]
    norm_num
  rw [abs_le] at h ⊢
  exact ⟨h1 ▸ strictMono_strandShift.monotone h.1, h2 ▸ strictMono_strandShift.monotone h.2⟩

/-- The change of parameter of a strand carries `(-9/4, 9/4)` into `(-5/2, 5/2)`. -/
theorem abs_strandShift_lt {r : ℝ} (h : |r| < 9 / 4) : |strandShift r| < 5 / 2 := by
  have h1 : strandShift (-(9 / 4)) = -(5 / 2) := by
    rw [strandShift_of_le (by norm_num)]
    norm_num
  have h2 : strandShift (9 / 4) = 5 / 2 := by
    rw [strandShift_of_ge (by norm_num)]
    norm_num
  rw [abs_lt] at h ⊢
  exact ⟨h1 ▸ strictMono_strandShift h.1, h2 ▸ strictMono_strandShift h.2⟩

/-- The change of parameter of a strand carries `[-9/4, 9/4]` onto `[-5/2, 5/2]`. -/
theorem image_strandShift : strandShift '' Icc (-(9 / 4)) (9 / 4) = Icc (-(5 / 2)) (5 / 2) := by
  have h1 : strandShift (-(9 / 4)) = -(5 / 2) := by
    rw [strandShift_of_le (by norm_num)]
    norm_num
  have h2 : strandShift (9 / 4) = 5 / 2 := by
    rw [strandShift_of_ge (by norm_num)]
    norm_num
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨r, hr, rfl⟩
    exact abs_le.1 (abs_strandShift_le (abs_le.2 hr))
  · have := intermediate_value_Icc (by norm_num : (-(9 / 4) : ℝ) ≤ 9 / 4)
      contDiff_strandShift.continuous.continuousOn
    rwa [h1, h2] at this

/-- The first coordinate of a point of a strand. -/
@[simp]
theorem boxStrand_apply_zero (d : Fin 4) (q : ℝ × ℝ) :
    boxStrand d q 0 = -q.1 * (axis d).1 + q.2 / 4 * (axis d).2 :=
  rfl

/-- The second coordinate of a point of a strand. -/
@[simp]
theorem boxStrand_apply_one (d : Fin 4) (q : ℝ × ℝ) :
    boxStrand d q 1 = -q.1 * (axis d).2 - q.2 / 4 * (axis d).1 :=
  rfl

/-- The third coordinate of a point of a strand. -/
@[simp]
theorem boxStrand_apply_two (d : Fin 4) (q : ℝ × ℝ) :
    boxStrand d q 2 = (-1) ^ (d : ℕ) * hill q.1 :=
  rfl

/-- The strands are smooth. -/
theorem contDiff_boxStrand (d : Fin 4) : ContDiff ℝ ∞ (boxStrand d) := by
  unfold boxStrand
  refine (contDiff_euclidean (𝕜 := ℝ)).mpr fun k => ?_
  fin_cases k
  · exact (contDiff_fst.neg.mul contDiff_const).add
      ((contDiff_snd.div_const (4 : ℝ)).mul contDiff_const)
  · exact (contDiff_fst.neg.mul contDiff_const).sub
      ((contDiff_snd.div_const (4 : ℝ)).mul contDiff_const)
  · exact contDiff_const.mul (contDiff_hill.comp contDiff_fst)

/-- Away from the hill a strand is the flat strip along its direction, run through inwards. -/
theorem boxStrand_of_one_le (d : Fin 4) {u : ℝ} (hu : 1 ≤ |u|) (t : ℝ) :
    boxStrand d (u, t) = flatEnd (axis d) (-u) (-t) := by
  refine ext3 ?_ ?_ ?_
  · simp [flatEnd]
    ring
  · simp [flatEnd]
    ring
  · simp [flatEnd, hill_of_one_le hu]

/-- The flat strip along a direction, run through outwards, is the flat strip along the opposite
direction, run through inwards. -/
theorem flatEnd_axis_add_two (d : Fin 4) (r t : ℝ) :
    flatEnd (axis (d + 2)) r t = flatEnd (axis d) (-r) (-t) := by
  fin_cases d <;> refine ext3 ?_ ?_ ?_ <;> simp [flatEnd, axis] <;> ring

/-- The coordinates of a strand: the lengthwise and the transverse parameter of a point of a
strand are linear functions of the point. -/
private def strandCoord (d : Fin 4) (p : E3) : ℝ × ℝ :=
  (-(p 0 * (axis d).1 + p 1 * (axis d).2), 4 * (p 0 * (axis d).2 - p 1 * (axis d).1))

/-- The coordinates of a strand are a left inverse of the strand. -/
private theorem strandCoord_boxStrand (d : Fin 4) (q : ℝ × ℝ) :
    strandCoord d (boxStrand d q) = q := by
  have h : (axis d).1 * (axis d).1 + (axis d).2 * (axis d).2 = 1 := by
    fin_cases d <;> simp [axis]
  refine Prod.ext ?_ ?_
  · simp only [strandCoord, boxStrand_apply_zero, boxStrand_apply_one]
    linear_combination q.1 * h
  · simp only [strandCoord, boxStrand_apply_zero, boxStrand_apply_one]
    linear_combination q.2 * h

/-- The strands are injective. -/
theorem boxStrand_injective (d : Fin 4) : Injective (boxStrand d) :=
  LeftInverse.injective (strandCoord_boxStrand d)

/-- The strands are immersed. -/
theorem injective_fderiv_boxStrand (d : Fin 4) (q : ℝ × ℝ) :
    Injective (fderiv ℝ (boxStrand d) q) := by
  have hS : DifferentiableAt ℝ (boxStrand d) q :=
    ((contDiff_boxStrand d).differentiable (by simp)).differentiableAt
  have hg : DifferentiableAt ℝ (strandCoord d) (boxStrand d q) := by
    unfold strandCoord
    fun_prop
  have h3 : fderiv ℝ (strandCoord d ∘ boxStrand d) q =
      (fderiv ℝ (strandCoord d) (boxStrand d q)).comp (fderiv ℝ (boxStrand d) q) :=
    fderiv_comp q hg hS
  have h4 : strandCoord d ∘ boxStrand d = id := funext (strandCoord_boxStrand d)
  rw [h4, fderiv_id] at h3
  intro v w hvw
  have hv := DFunLike.congr_fun h3 v
  have hw := DFunLike.congr_fun h3 w
  simp only [ContinuousLinearMap.coe_id', id_eq, ContinuousLinearMap.coe_comp, comp_apply]
    at hv hw
  rw [hv, hw, hvw]

/-- The coordinates of a point of a strand over the parameters `[-c, c] × [-1, 1]` are at most
`c` in absolute value. -/
theorem abs_boxStrand_le (d : Fin 4) {c u t : ℝ} (hc : 1 ≤ c) (hu : |u| ≤ c) (ht : |t| ≤ 1)
    (k : Fin 3) : |boxStrand d (u, t) k| ≤ c := by
  have h0 := hill_nonneg u
  have h1 := hill_le_one u
  rw [abs_le] at hu ht ⊢
  fin_cases d <;> fin_cases k <;> simp [axis] <;> constructor <;> linarith

/-- The coordinates of a point of a strand over the parameters `(-c, c) × [-1, 1]` are smaller
than `c` in absolute value. -/
theorem abs_boxStrand_lt (d : Fin 4) {c u t : ℝ} (hc : 1 < c) (hu : |u| < c) (ht : |t| ≤ 1)
    (k : Fin 3) : |boxStrand d (u, t) k| < c := by
  have h0 := hill_nonneg u
  have h1 := hill_le_one u
  rw [abs_lt] at hu ⊢
  rw [abs_le] at ht
  fin_cases d <;> fin_cases k <;> simp [axis] <;> constructor <;> linarith

/-- A strand, run through with its change of parameter, is a strip in the box from a face to
the opposite one. -/
theorem isBoxStrip_boxStrand (d : Fin 4) :
    IsBoxStrip (fun q : ℝ × ℝ => boxStrand d (strandShift q.1, q.2)) d (d + 2) where
  contDiff := (contDiff_boxStrand d).comp
    ((contDiff_strandShift.comp contDiff_fst).prodMk contDiff_snd)
  apply_of_le r t hr _ := by
    have h1 : (1 : ℝ) ≤ |r - 1 / 4| := by
      rw [abs_of_nonpos (by linarith)]
      linarith
    change boxStrand d (strandShift r, t) = _
    rw [strandShift_of_le hr, boxStrand_of_one_le d h1]
    congr 1
    ring
  apply_of_ge r t hr _ := by
    have h1 : (1 : ℝ) ≤ |r + 1 / 4| := by
      rw [abs_of_nonneg (by linarith)]
      linarith
    change boxStrand d (strandShift r, t) = _
    rw [strandShift_of_ge hr, boxStrand_of_one_le d h1, flatEnd_axis_add_two]
  injective_fderiv r t _ :=
    injective_fderiv_comp_speed (q := (r, t))
      ((contDiff_strandShift.differentiable (by simp)).differentiableAt)
      (deriv_strandShift_pos r).ne'
      (((contDiff_boxStrand d).differentiable (by simp)).differentiableAt)
      (injective_fderiv_boxStrand d _)
  inj r r' t t' _ _ h := by
    have h1 := boxStrand_injective d h
    exact ⟨strictMono_strandShift.injective (congrArg Prod.fst h1), congrArg Prod.snd h1⟩
  mem_crossBox r t hr ht k := abs_boxStrand_le d (by norm_num) (abs_strandShift_le hr) ht k
  abs_lt r t hr ht k := abs_boxStrand_lt d (by norm_num) (abs_strandShift_lt hr) ht k

/-- The strand entering through the face `0` is the upper band, run through backwards. -/
theorem boxStrand_zero (u t : ℝ) : boxStrand 0 (u, t) = overStrip (-u, -t) := by
  refine ext3 ?_ ?_ ?_
  · simp [axis]
  · simp [axis]
    ring
  · simp [hill_neg]

/-- The strand entering through the face `1` is the lower band, run through backwards. -/
theorem boxStrand_one (u t : ℝ) : boxStrand 1 (u, t) = underStrip (-u, t) := by
  refine ext3 ?_ ?_ ?_
  · simp [axis]
  · simp [axis]
  · simp [hill_neg]

/-- The strand entering through the face `2` is the upper band. -/
theorem boxStrand_two (u t : ℝ) : boxStrand 2 (u, t) = overStrip (u, t) := by
  refine ext3 ?_ ?_ ?_
  · simp [axis]
  · simp [axis]
  · simp

/-- The strand entering through the face `3` is the lower band, turned over. -/
theorem boxStrand_three (u t : ℝ) : boxStrand 3 (u, t) = underStrip (u, -t) := by
  refine ext3 ?_ ?_ ?_
  · simp [axis]
    ring
  · simp [axis]
  · simp
    ring

/-- The strands through the faces `0` and `2` sweep out the part in the box of the upper band of
the crossing. -/
theorem image_boxStrand_over {d : Fin 4} (hd : d = 0 ∨ d = 2) :
    boxStrand d '' (Icc (-(5 / 2)) (5 / 2) ×ˢ Icc (-1) 1) =
      {p | |p 1| ≤ 1 / 4 ∧ p 2 = hill (p 0)} ∩ crossBox := by
  ext p
  constructor
  · rintro ⟨⟨u, t⟩, ⟨hu, ht⟩, rfl⟩
    refine ⟨?_, fun k => abs_boxStrand_le d (by norm_num) (abs_le.2 hu) (abs_le.2 ht) k⟩
    have ht1 : t ∈ Icc (-1 : ℝ) 1 := ht
    rcases hd with rfl | rfl
    · rw [boxStrand_zero]
      refine ⟨abs_le.2 ?_, ?_⟩
      · simp only [overStrip_apply_one]
        constructor <;> linarith [ht1.1, ht1.2]
      · simp
    · rw [boxStrand_two]
      refine ⟨abs_le.2 ?_, ?_⟩
      · simp only [overStrip_apply_one]
        constructor <;> linarith [ht1.1, ht1.2]
      · simp
  · rintro ⟨⟨h1, h2⟩, hbox⟩
    have hb0 := abs_le.1 (hbox 0)
    rw [abs_le] at h1
    rcases hd with rfl | rfl
    · refine ⟨(-p 0, -(4 * p 1)), ⟨⟨by linarith [hb0.2], by linarith [hb0.1]⟩,
        by linarith [h1.2], by linarith [h1.1]⟩, ?_⟩
      rw [boxStrand_zero]
      refine ext3 ?_ ?_ ?_
      · simp
      · simp
      · simp [h2]
    · refine ⟨(p 0, 4 * p 1), ⟨⟨hb0.1, hb0.2⟩, by linarith [h1.1], by linarith [h1.2]⟩, ?_⟩
      rw [boxStrand_two]
      refine ext3 ?_ ?_ ?_
      · simp
      · simp
      · simp [h2]

/-- The strands through the faces `1` and `3` sweep out the part in the box of the lower band of
the crossing. -/
theorem image_boxStrand_under {d : Fin 4} (hd : d = 1 ∨ d = 3) :
    boxStrand d '' (Icc (-(5 / 2)) (5 / 2) ×ˢ Icc (-1) 1) =
      {p | |p 0| ≤ 1 / 4 ∧ p 2 = -hill (p 1)} ∩ crossBox := by
  ext p
  constructor
  · rintro ⟨⟨u, t⟩, ⟨hu, ht⟩, rfl⟩
    refine ⟨?_, fun k => abs_boxStrand_le d (by norm_num) (abs_le.2 hu) (abs_le.2 ht) k⟩
    have ht1 : t ∈ Icc (-1 : ℝ) 1 := ht
    rcases hd with rfl | rfl
    · rw [boxStrand_one]
      refine ⟨abs_le.2 ?_, ?_⟩
      · simp only [underStrip_apply_zero]
        constructor <;> linarith [ht1.1, ht1.2]
      · simp
    · rw [boxStrand_three]
      refine ⟨abs_le.2 ?_, ?_⟩
      · simp only [underStrip_apply_zero]
        constructor <;> linarith [ht1.1, ht1.2]
      · simp
  · rintro ⟨⟨h1, h2⟩, hbox⟩
    have hb1 := abs_le.1 (hbox 1)
    rw [abs_le] at h1
    rcases hd with rfl | rfl
    · refine ⟨(-p 1, 4 * p 0), ⟨⟨by linarith [hb1.2], by linarith [hb1.1]⟩,
        by linarith [h1.1], by linarith [h1.2]⟩, ?_⟩
      rw [boxStrand_one]
      refine ext3 ?_ ?_ ?_
      · simp
      · simp
      · simp [h2]
    · refine ⟨(p 1, -(4 * p 0)), ⟨⟨hb1.1, hb1.2⟩, by linarith [h1.2], by linarith [h1.1]⟩, ?_⟩
      rw [boxStrand_three]
      refine ext3 ?_ ?_ ?_
      · simp
      · simp
      · simp [h2]

/-- A strand of the upper band and a strand of the lower band are disjoint. -/
theorem boxStrand_ne {d d' : Fin 4} (hd : d = 0 ∨ d = 2) (hd' : d' = 1 ∨ d' = 3)
    {q q' : ℝ × ℝ} (hq : |q.2| ≤ 1) : boxStrand d q ≠ boxStrand d' q' := by
  obtain ⟨u, t⟩ := q
  obtain ⟨u', t'⟩ := q'
  have ht : t ∈ Icc (-1 : ℝ) 1 := abs_le.1 hq
  have ht' : -t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  rcases hd with rfl | rfl <;> rcases hd' with rfl | rfl
  · rw [boxStrand_zero, boxStrand_one]
    exact overStrip_ne_underStrip ht'
  · rw [boxStrand_zero, boxStrand_three]
    exact overStrip_ne_underStrip ht'
  · rw [boxStrand_two, boxStrand_one]
    exact overStrip_ne_underStrip ht
  · rw [boxStrand_two, boxStrand_three]
    exact overStrip_ne_underStrip ht

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {φ : E3 → M} {m : ℕ} {bZ : Fin m → ℝ × ℝ → M} {Λ : Fin 2 → ℝ × ℝ → M}
  {len lS lE : Fin 2 → ℝ} {dS dE : Fin 2 → Fin 4}

/-! ### Reversing a strip -/

/-- A differentiable map into a manifold, composed with a differentiable map of normed spaces,
has an injective differential wherever both differentials are injective. -/
private theorem injective_mfderiv_comp {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {f : W → M} {g : V → W} {x : V}
    (hf : MDifferentiableAt 𝓘(ℝ, W) I f (g x)) (hg : DifferentiableAt ℝ g x)
    (h : Injective (mfderiv 𝓘(ℝ, W) I f (g x))) (h' : Injective (fderiv ℝ g x)) :
    Injective (mfderiv 𝓘(ℝ, V) I (fun y => f (g y)) x) := by
  have hc : mfderiv 𝓘(ℝ, V) I (fun y => f (g y)) x =
      (mfderiv 𝓘(ℝ, W) I f (g x)).comp (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, W) g x) :=
    mfderiv_comp x hf hg.mdifferentiableAt
  rw [hc, mfderiv_eq_fderiv]
  exact h.comp h'

/-- Running the second strip of a cut backwards, turned over, gives a cut again: the beginning
and the end of the strip are exchanged. -/
theorem IsCrossingCutM.reverse (h : IsCrossingCutM I φ bZ Λ len lS lE dS dE) :
    IsCrossingCutM I φ bZ ![Λ 0, fun q => Λ 1 (len 1 - q.1, -q.2)] len ![lS 0, lE 1]
      ![lE 0, lS 1] ![dS 0, dE 1] ![dE 0, dS 1] := by
  have hne : (0 : Fin 2) ≠ 1 := by decide
  have hrev : ∀ {x : ℝ}, 0 ≤ x → x ≤ len 1 → 0 ≤ len 1 - x ∧ len 1 - x ≤ len 1 :=
    fun h0 h1 => ⟨by linarith, by linarith⟩
  have hA : ContDiff ℝ ∞ fun q : ℝ × ℝ => ((len 1 - q.1, -q.2) : ℝ × ℝ) :=
    (contDiff_const.sub contDiff_fst).prodMk contDiff_snd.neg
  refine
    { isBandFamily := h.isBandFamily
      contMDiff := ?_
      len_pos := h.len_pos
      lS_pos := ?_
      lE_pos := ?_
      start_ne_finish := ?_
      start_injective := ?_
      finish_injective := ?_
      start := ?_
      finish := ?_
      injective_mfderiv := ?_
      isInteriorPoint := ?_
      inj := ?_
      ne_band := ?_
      band_notMem := h.band_notMem
      notMem := ?_ }
  · rw [Fin.forall_fin_two]
    exact ⟨h.contMDiff 0, (h.contMDiff 1).comp hA.contMDiff⟩
  · rw [Fin.forall_fin_two]
    exact ⟨h.lS_pos 0, h.lE_pos 1⟩
  · rw [Fin.forall_fin_two]
    exact ⟨h.lE_pos 0, h.lS_pos 1⟩
  · simp only [Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨⟨h.start_ne_finish 0 0, fun e => hne (h.start_injective e)⟩,
      fun e => hne (h.finish_injective e).symm, (h.start_ne_finish 1 1).symm⟩
  · intro k k' e
    fin_cases k <;> fin_cases k'
    · rfl
    · exact absurd e (h.start_ne_finish 0 1)
    · exact absurd e.symm (h.start_ne_finish 0 1)
    · rfl
  · intro k k' e
    fin_cases k <;> fin_cases k'
    · rfl
    · exact absurd e.symm (h.start_ne_finish 1 0)
    · exact absurd e (h.start_ne_finish 1 0)
    · rfl
  · simp only [Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    refine ⟨h.start 0, fun x t hx ht => ?_⟩
    have := h.finish 1 x (-t) hx (by rwa [abs_neg])
    rwa [neg_neg] at this
  · simp only [Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    refine ⟨h.finish 0, fun x t hx ht => ?_⟩
    have := h.start 1 x (-t) hx (by rwa [abs_neg])
    rwa [sub_sub_cancel]
  · simp only [Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    refine ⟨h.injective_mfderiv 0, fun x t h0 h1 ht => ?_⟩
    have hd : HasFDerivAt (fun q : ℝ × ℝ => ((len 1 - q.1, -q.2) : ℝ × ℝ))
        (-ContinuousLinearMap.id ℝ (ℝ × ℝ)) (x, t) := by
      have h2 : HasFDerivAt (fun q : ℝ × ℝ => ((len 1, 0) : ℝ × ℝ) - q)
          (-ContinuousLinearMap.id ℝ (ℝ × ℝ)) (x, t) :=
        (hasFDerivAt_id (x, t)).const_sub _
      have h3 : (fun q : ℝ × ℝ => ((len 1 - q.1, -q.2) : ℝ × ℝ)) =
          fun q : ℝ × ℝ => ((len 1, 0) : ℝ × ℝ) - q := by
        funext q
        exact Prod.ext rfl (zero_sub _).symm
      rw [h3]
      exact h2
    refine injective_mfderiv_comp (f := Λ 1)
      (g := fun q : ℝ × ℝ => ((len 1 - q.1, -q.2) : ℝ × ℝ)) (x := (x, t))
      ((h.contMDiff 1).mdifferentiableAt (by simp)) hd.differentiableAt
      (h.injective_mfderiv 1 (len 1 - x) (-t) (hrev h0 h1).1 (hrev h0 h1).2 (by rwa [abs_neg]))
      ?_
    rw [hd.fderiv]
    exact neg_injective
  · simp only [Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨h.isInteriorPoint 0, fun x t h0 h1 ht =>
      h.isInteriorPoint 1 (len 1 - x) (-t) (hrev h0 h1).1 (hrev h0 h1).2 (by rwa [abs_neg])⟩
  · intro k k' x x' t t' h0 h1 h0' h1' ht ht' e
    fin_cases k <;> fin_cases k'
    · exact h.inj 0 0 x x' t t' h0 h1 h0' h1' ht ht' e
    · exact absurd (h.inj 0 1 x (len 1 - x') t (-t') h0 h1 (hrev h0' h1').1 (hrev h0' h1').2 ht
        (by rwa [abs_neg]) e).1 hne
    · exact absurd (h.inj 1 0 (len 1 - x) x' (-t) t' (hrev h0 h1).1 (hrev h0 h1).2 h0' h1'
        (by rwa [abs_neg]) ht' e).1 hne.symm
    · obtain ⟨-, hx, ht''⟩ := h.inj 1 1 (len 1 - x) (len 1 - x') (-t) (-t') (hrev h0 h1).1
        (hrev h0 h1).2 (hrev h0' h1').1 (hrev h0' h1').2 (by rwa [abs_neg]) (by rwa [abs_neg]) e
      exact ⟨rfl, by linarith, by linarith⟩
  · simp only [Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨h.ne_band 0, fun x t j s t' h0 h1 ht ht' =>
      h.ne_band 1 (len 1 - x) (-t) j s t' (hrev h0 h1).1 (hrev h0 h1).2 (by rwa [abs_neg]) ht'⟩
  · simp only [Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨h.notMem 0, fun x t h0 h1 ht =>
      h.notMem 1 (len 1 - x) (-t) (by linarith) (by linarith) (by rwa [abs_neg])⟩

/-- The four directions of the ends of the strips of a cut crossing are all the directions. -/
private theorem IsCrossingCutM.mem_range (h : IsCrossingCutM I φ bZ Λ len lS lE dS dE)
    (d : Fin 4) : d ∈ Set.range dS ∨ d ∈ Set.range dE := by
  have hinj : Function.Injective (Sum.elim dS dE) := by
    rintro (k | k) (k' | k') e
    · exact congrArg _ (h.start_injective e)
    · exact absurd e (h.start_ne_finish k k')
    · exact absurd e.symm (h.start_ne_finish k' k)
    · exact congrArg _ (h.finish_injective e)
  have hbij : Function.Bijective (Sum.elim dS dE) := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨hinj, by simp⟩
  obtain ⟨k | k, hk⟩ := hbij.2 d
  · exact Or.inl ⟨k, hk⟩
  · exact Or.inr ⟨k, hk⟩

/-- **Directing the strips of a cut along a pairing.**  Given a pairing `μ` of the four faces of
the box (a fixed-point-free involution), either every strip of the cut ends on a face paired with
a face on which a strip begins, or this holds after the second strip has been reversed; in the
second case the end of each strip is paired with the beginning of the other one. -/
theorem IsCrossingCutM.directed_or_reverse (h : IsCrossingCutM I φ bZ Λ len lS lE dS dE)
    {μ : Fin 4 → Fin 4} (hμ : ∀ d, μ d ≠ d) (hμμ : ∀ d, μ (μ d) = d) :
    (∃ π : Equiv.Perm (Fin 2), ∀ k, dS (π k) = μ (dE k)) ∨
      ∀ k, ![dS 0, dE 1] (Equiv.swap 0 1 k) = μ (![dE 0, dS 1] k) := by
  have h01 : ∀ k : Fin 2, k = 0 ∨ k = 1 := by decide
  have hne : ∀ k k' : Fin 2, k ≠ k' → (k = 0 ∧ k' = 1) ∨ (k = 1 ∧ k' = 0) := by decide
  by_cases h0 : μ (dE 0) ∈ Set.range dS
  · -- the strips are already directed along the pairing
    left
    have hrange : ∀ k, μ (dE k) ∈ Set.range dS := by
      intro k
      rcases h.mem_range (μ (dE k)) with hk | ⟨k', hk'⟩
      · exact hk
      · exfalso
        have hkk : k ≠ k' := fun e => hμ (dE k) (by rw [← hk', e])
        obtain ⟨j, hj⟩ := h0
        rcases hne k k' hkk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact h.start_ne_finish j 1 (hj.trans hk'.symm)
        · refine h.start_ne_finish j 1 (hj.trans ?_)
          rw [hk', hμμ]
    choose f hf using hrange
    have hfinj : Injective f := by
      intro k k' e
      have h1 : μ (dE k) = μ (dE k') := by rw [← hf k, ← hf k', e]
      have h2 : dE k = dE k' := by rw [← hμμ (dE k), h1, hμμ]
      exact h.finish_injective h2
    exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hfinj), hf⟩
  · -- the two ends are paired with each other: the second strip is reversed
    right
    rcases h.mem_range (μ (dE 0)) with hk | ⟨k', hk'⟩
    · exact absurd hk h0
    · have hk1 : k' = 1 := by
        rcases h01 k' with rfl | rfl
        · exact absurd hk'.symm (hμ (dE 0))
        · rfl
      subst hk1
      have h10 : μ (dE 1) = dE 0 := by rw [hk', hμμ]
      have h1S : μ (dS 1) = dS 0 := by
        rcases h.mem_range (μ (dS 1)) with ⟨j, hj⟩ | ⟨j, hj⟩
        · rcases h01 j with rfl | rfl
          · exact hj.symm
          · exact absurd hj.symm (hμ (dS 1))
        · exfalso
          have h2 : dS 1 = μ (dE j) := by rw [hj, hμμ]
          rcases h01 j with rfl | rfl
          · exact h.start_ne_finish 1 1 (h2.trans hk'.symm)
          · exact h.start_ne_finish 1 0 (h2.trans h10)
      rw [Fin.forall_fin_two]
      exact ⟨by simpa using hk', by simpa using h1S.symm⟩

/-! ### The pieces of a closed cut -/

variable (I) in
/-- A system of pieces of bands of a manifold which continue each other: the piece `R p`, run
through for the lengthwise parameters in `[0, ℓ p]`, is continued by the piece `R (ν p)`, with
which it agrees near its end; the pieces are smooth, immersed, lie in the interior of the
manifold, and are embedded and disjoint on the rectangles `[0, ℓ p) × [-1, 1]`.  These are the
hypotheses under which the pieces are glued into a family of bands. -/
structure IsPieceSystem {P : Type*} (R : P → ℝ × ℝ → M) (ℓ : P → ℝ) (ν : Equiv.Perm P) :
    Prop where
  /-- Near its end each piece is the beginning of the piece which continues it. -/
  exists_join : ∃ ρ : ℝ, 0 < ρ ∧
    ∀ p x t, |x| < ρ → |t| ≤ 1 → R (ν p) (x, t) = R p (ℓ p + x, t)
  /-- The pieces are smooth. -/
  contMDiff : ∀ p, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (R p)
  /-- The lengths of the pieces are positive. -/
  length_pos : ∀ p, 0 < ℓ p
  /-- The pieces are immersed. -/
  injective_mfderiv : ∀ p x t, 0 ≤ x → x ≤ ℓ p → |t| ≤ 1 →
    Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (R p) (x, t))
  /-- The pieces lie in the interior of the manifold. -/
  isInteriorPoint : ∀ p x t, 0 ≤ x → x ≤ ℓ p → |t| ≤ 1 → I.IsInteriorPoint (R p (x, t))
  /-- The pieces are embedded and disjoint. -/
  inj : ∀ p p' x x' t t', 0 ≤ x → x < ℓ p → 0 ≤ x' → x' < ℓ p' → |t| ≤ 1 → |t'| ≤ 1 →
    R p (x, t) = R p' (x', t') → p = p' ∧ x = x' ∧ t = t'

/-- The pieces of a cut closed by two strips: the bands away from the crossing, the two strips
of the cut, and the two closing strips. -/
def closingPiece (bZ : Fin m → ℝ × ℝ → M) (Λ S : Fin 2 → ℝ × ℝ → M) :
    Fin m ⊕ (Fin 2 ⊕ Fin 2) → ℝ × ℝ → M :=
  Sum.elim bZ (Sum.elim Λ S)

/-- The lengths of the pieces of a closed cut: a band away from the crossing is run through
once, the strips have their own lengths. -/
def closingLength (m : ℕ) (len L : Fin 2 → ℝ) : Fin m ⊕ (Fin 2 ⊕ Fin 2) → ℝ :=
  Sum.elim (fun _ => 1) (Sum.elim len L)

/-- The piece which continues a piece of a closed cut: a band away from the crossing continues
itself, the `k`-th strip of the cut is continued by the `k`-th closing strip, which is continued
by the strip `π k` of the cut. -/
def closingPerm (m : ℕ) (π : Equiv.Perm (Fin 2)) : Equiv.Perm (Fin m ⊕ (Fin 2 ⊕ Fin 2)) :=
  Equiv.sumCongr (Equiv.refl _)
    ((Equiv.sumComm (Fin 2) (Fin 2)).trans (Equiv.sumCongr π (Equiv.refl _)))

/-- A strip of `ℝ³`, run through with a change of the lengthwise parameter and seen through the
chart of the crossing. -/
def chartStripM (φ : E3 → M) (σ : ℝ × ℝ → E3) (θ : ℝ → ℝ) (q : ℝ × ℝ) : M :=
  φ (σ (θ q.1, q.2))

/-- **Closing a cut by two strips of the box.**  Let two strips of the box, seen through the
chart of the crossing, run from the face on which a strip of the cut ends to the face on which
the strip of the cut which `π` assigns to it begins, and let them be disjoint.  Run through with
changes of speed which make them continue the strips of the cut, they form, with the bands away
from the crossing and the strips of the cut, a system of pieces which continue each other; and
the pieces sweep out the bands away from the crossing, the strips of the cut between their ends
and the images of the two strips of the box. -/
theorem IsCrossingCutM.closing (hcut : IsCrossingCutM I φ bZ Λ len lS lE dS dE)
    (hφ : ContMDiff 𝓘(ℝ, E3) I ∞ φ) (hinj : InjOn φ standardBall)
    (hder : ∀ p ∈ standardBall, Injective (mfderiv 𝓘(ℝ, E3) I φ p))
    (hint : ∀ p ∈ standardBall, I.IsInteriorPoint (φ p)) (π : Equiv.Perm (Fin 2))
    {σ : Fin 2 → ℝ × ℝ → E3} (hσ : ∀ k, IsBoxStrip (σ k) (dE k) (dS (π k)))
    (hdisj : Disjoint (σ 0 '' (Icc (-(9 / 4)) (9 / 4) ×ˢ Icc (-1) 1))
      (σ 1 '' (Icc (-(9 / 4)) (9 / 4) ×ˢ Icc (-1) 1)))
    {θ : Fin 2 → ℝ → ℝ} (hθ : ∀ k, IsSpeedChange (θ k) (lE k) (lS (π k))) :
    IsPieceSystem I (closingPiece bZ Λ fun k => chartStripM φ (σ k) (θ k))
        (closingLength m len fun k => 9 * (lE k + lS (π k)) / 4) (closingPerm m π) ∧
      ⋃ p, closingPiece bZ Λ (fun k => chartStripM φ (σ k) (θ k)) p ''
          (Icc 0 (closingLength m len (fun k => 9 * (lE k + lS (π k)) / 4) p) ×ˢ Icc (-1) 1) =
        bandSet bZ ∪ (⋃ k, Λ k '' (Ioo 0 (len k) ×ˢ Icc (-1) 1)) ∪
          ⋃ k, φ '' (σ k '' (Icc (-(9 / 4)) (9 / 4) ×ˢ Icc (-1) 1)) := by
  obtain ⟨hZsm, hZper, hZimm, hZinj, hZint⟩ := hcut.isBandFamily
  -- the closing strips and their lengths
  set S : Fin 2 → ℝ × ℝ → M := fun k => chartStripM φ (σ k) (θ k) with hSdef
  set L : Fin 2 → ℝ := fun k => 9 * (lE k + lS (π k)) / 4 with hLdef
  have hLpos : ∀ k, 0 < L k := fun k => by
    have h1 := hcut.lE_pos k
    have h2 := hcut.lS_pos (π k)
    simp only [hLdef]
    positivity
  -- the parameters of the strips of the box
  have hθmem : ∀ k x, 0 ≤ x → x ≤ L k → θ k x ∈ Icc (-(9 / 4) : ℝ) (9 / 4) := by
    intro k x hx0 hx
    rw [← (hθ k).image_Icc (hcut.lE_pos k) (hcut.lS_pos (π k))]
    exact ⟨x, ⟨hx0, hx⟩, rfl⟩
  have hθabs : ∀ k x, 0 ≤ x → x ≤ L k → |θ k x| ≤ 9 / 4 := fun k x hx0 hx =>
    abs_le.2 (hθmem k x hx0 hx)
  have hSmem : ∀ k x t, 0 ≤ x → x ≤ L k → |t| ≤ 1 → σ k (θ k x, t) ∈ standardBall :=
    fun k x t hx0 hx ht =>
      crossBox_subset_standardBall ((hσ k).mem_crossBox _ _ (hθabs k x hx0 hx) ht)
  have hSbox : ∀ k x t, 0 ≤ x → x ≤ L k → |t| ≤ 1 → S k (x, t) ∈ φ '' crossBox :=
    fun k x t hx0 hx ht => ⟨_, (hσ k).mem_crossBox _ _ (hθabs k x hx0 hx) ht, rfl⟩
  -- a closing strip continues a strip of the cut
  have hAS : ∀ k x t, |x| ≤ lE k / 2 → |t| ≤ 1 → S k (x, t) = Λ k (len k + x, t) := by
    intro k x t hx ht
    have h1 := hcut.lE_pos k
    have h2 := hcut.finish k (-x) t (by rwa [abs_neg]) ht
    rw [sub_neg_eq_add] at h2
    have h3 : θ k x = x / lE k - 9 / 4 :=
      (hθ k).apply_of_le x (by linarith [(abs_le.1 hx).2])
    have h4 : x / lE k ≤ 1 / 2 := by
      rw [div_le_iff₀ h1]
      linarith [(abs_le.1 hx).2]
    rw [h2]
    simp only [hSdef, chartStripM]
    rw [h3, (hσ k).apply_of_le _ _ (by linarith) ht]
    congr 2
    ring
  -- a strip of the cut continues a closing strip
  have hSA : ∀ k x t, |x| ≤ lS (π k) / 2 → |t| ≤ 1 → Λ (π k) (x, t) = S k (L k + x, t) := by
    intro k x t hx ht
    have h1 := hcut.lS_pos (π k)
    have h3 : θ k (L k + x) = x / lS (π k) + 9 / 4 := by
      rw [(hθ k).apply_of_ge _ (by simp only [hLdef]; linarith [(abs_le.1 hx).1])]
      simp only [hLdef]
      congr 2
      ring
    have h4 : -(1 / 2) ≤ x / lS (π k) := by
      rw [le_div_iff₀ h1]
      linarith [(abs_le.1 hx).1]
    rw [hcut.start (π k) x t hx ht]
    simp only [hSdef, chartStripM]
    rw [h3, (hσ k).apply_of_ge _ _ (by linarith) ht]
    congr 2
    ring
  -- the closing strips are immersed
  have hSimm : ∀ k x t, 0 ≤ x → x ≤ L k → |t| ≤ 1 →
      Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (S k) (x, t)) := by
    intro k x t hx0 hx ht
    have hθd : Differentiable ℝ (θ k) := (hθ k).contDiff.differentiable (by simp)
    have hσd : Differentiable ℝ (σ k) := (hσ k).contDiff.differentiable (by simp)
    exact injective_mfderiv_comp (f := φ) (g := fun q : ℝ × ℝ => σ k (θ k q.1, q.2))
      (x := (x, t)) (hφ.mdifferentiableAt (by simp))
      (hσd.comp ((hθd.comp differentiable_fst).prodMk differentiable_snd) _)
      (hder _ (hSmem k x t hx0 hx ht))
      (injective_fderiv_comp_speed (q := (x, t)) (hθd _) ((hθ k).deriv_pos x).ne' (hσd _)
        ((hσ k).injective_fderiv _ _ ht))
  -- the closing strips are embedded and disjoint
  have hSS : ∀ k k' x y t t', 0 ≤ x → x ≤ L k → 0 ≤ y → y ≤ L k' → |t| ≤ 1 → |t'| ≤ 1 →
      S k (x, t) = S k' (y, t') → k = k' ∧ x = y ∧ t = t' := by
    intro k k' x y t t' hx0 hx hy0 hy ht ht' h
    have h1 : σ k (θ k x, t) = σ k' (θ k' y, t') :=
      hinj (hSmem k x t hx0 hx ht) (hSmem k' y t' hy0 hy ht') h
    by_cases hkk : k = k'
    · subst hkk
      obtain ⟨h2, h3⟩ := (hσ k).inj _ _ _ _ ht ht' h1
      exact ⟨rfl, (hθ k).strictMono.injective h2, h3⟩
    · exfalso
      have hm : σ k (θ k x, t) ∈ σ k '' (Icc (-(9 / 4)) (9 / 4) ×ˢ Icc (-1) 1) :=
        ⟨_, ⟨hθmem k x hx0 hx, abs_le.1 ht⟩, rfl⟩
      have hm' : σ k' (θ k' y, t') ∈ σ k' '' (Icc (-(9 / 4)) (9 / 4) ×ˢ Icc (-1) 1) :=
        ⟨_, ⟨hθmem k' y hy0 hy, abs_le.1 ht'⟩, rfl⟩
      have h01 : ∀ a b : Fin 2, a ≠ b → (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by decide
      rcases h01 k k' hkk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Set.disjoint_left.1 hdisj hm (h1 ▸ hm')
      · exact Set.disjoint_left.1 hdisj hm' (h1 ▸ hm)
  -- a strip of the cut and a closing strip share no point of their half-open pieces
  have hASne : ∀ k k' x y t t', 0 ≤ x → x < len k → 0 ≤ y → y < L k' → |t| ≤ 1 → |t'| ≤ 1 →
      Λ k (x, t) ≠ S k' (y, t') := by
    intro k k' x y t t' hx0 hx hy0 hy ht ht' h
    rcases eq_or_lt_of_le hx0 with rfl | hx0'
    · have h1 := hSA (π.symm k) 0 t
        (by rw [abs_zero]; have := hcut.lS_pos (π (π.symm k)); positivity) ht
      rw [Equiv.apply_symm_apply, add_zero] at h1
      rw [h1] at h
      obtain ⟨rfl, h2, -⟩ := hSS _ _ _ _ _ _ (hLpos _).le le_rfl hy0 hy.le ht ht' h
      exact absurd h2 hy.ne'
    · exact hcut.notMem k x t hx0' hx ht (h ▸ hSbox k' y t' hy0 hy.le ht')
  -- the least of the lengths over which the ends of the strips are flat
  obtain ⟨ρ, hρ, hρS, hρE⟩ : ∃ ρ : ℝ, 0 < ρ ∧ (∀ k, ρ ≤ lS k / 2) ∧ ∀ k, ρ ≤ lE k / 2 := by
    have h1 := hcut.lS_pos 0
    have h2 := hcut.lS_pos 1
    have h3 := hcut.lE_pos 0
    have h4 := hcut.lE_pos 1
    refine ⟨min (min (lS 0 / 2) (lS 1 / 2)) (min (lE 0 / 2) (lE 1 / 2)),
      lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity)),
      ?_, ?_⟩
    · rw [Fin.forall_fin_two]
      exact ⟨(min_le_left _ _).trans (min_le_left _ _),
        (min_le_left _ _).trans (min_le_right _ _)⟩
    · rw [Fin.forall_fin_two]
      exact ⟨(min_le_right _ _).trans (min_le_left _ _),
        (min_le_right _ _).trans (min_le_right _ _)⟩
  refine ⟨⟨⟨ρ, hρ, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · -- each piece is continued by the next one
    rintro (j | k | k) x t hx ht
    · change bZ j (x, t) = bZ j (1 + x, t)
      rw [add_comm, hZper]
    · exact hAS k x t (hx.le.trans (hρE k)) ht
    · exact hSA k x t (hx.le.trans (hρS (π k))) ht
  · rintro (j | k | k)
    · exact hZsm j
    · exact hcut.contMDiff k
    · exact hφ.comp (((hσ k).contDiff.comp
        (((hθ k).contDiff.comp contDiff_fst).prodMk contDiff_snd)).contMDiff)
  · rintro (j | k | k)
    · exact one_pos
    · exact hcut.len_pos k
    · exact hLpos k
  · rintro (j | k | k) x t hx0 hx ht
    · exact hZimm j x t ht
    · exact hcut.injective_mfderiv k x t hx0 hx ht
    · exact hSimm k x t hx0 hx ht
  · rintro (j | k | k) x t hx0 hx ht
    · exact hZint j x t ht
    · exact hcut.isInteriorPoint k x t hx0 hx ht
    · exact hint _ (hSmem k x t hx0 hx ht)
  · rintro (j | k | k) (j' | k' | k') x y t t' hx0 hx hy0 hy ht ht' h
    · obtain ⟨rfl, htt, z, hz⟩ := hZinj j j' x t y t' ht ht' h
      refine ⟨rfl, ?_, htt⟩
      have hx1 : x < 1 := hx
      have hy1 : y < 1 := hy
      have h1 : (z : ℝ) < 1 := by linarith
      have h2 : (-1 : ℝ) < z := by linarith
      have h3 : z < 1 := by exact_mod_cast h1
      have h4 : -1 < z := by exact_mod_cast h2
      have h5 : z = 0 := by omega
      rw [hz, h5]
      simp
    · exact absurd h.symm (hcut.ne_band k' y t' j x t hy0 (le_of_lt hy) ht' ht)
    · have h' : bZ j (x, t) = S k' (y, t') := h
      exact absurd (h' ▸ hSbox k' y t' hy0 (le_of_lt hy) ht') (hcut.band_notMem j x t ht)
    · exact absurd h (hcut.ne_band k x t j' y t' hx0 (le_of_lt hx) ht ht')
    · obtain ⟨rfl, hxy, htt⟩ :=
        hcut.inj k k' x y t t' hx0 (le_of_lt hx) hy0 (le_of_lt hy) ht ht' h
      exact ⟨rfl, hxy, htt⟩
    · exact absurd h (hASne k k' x y t t' hx0 hx hy0 hy ht ht')
    · have h' : bZ j' (y, t') = S k (x, t) := h.symm
      exact absurd (h' ▸ hSbox k x t hx0 (le_of_lt hx) ht) (hcut.band_notMem j' y t' ht')
    · exact absurd h.symm (hASne k' k y x t' t hy0 hy hx0 hx ht' ht)
    · obtain ⟨rfl, hxy, htt⟩ := hSS k k' x y t t' hx0 (le_of_lt hx) hy0 (le_of_lt hy) ht ht' h
      exact ⟨rfl, hxy, htt⟩
  · -- the set swept out
    have hSimg : ∀ k y t, 0 ≤ y → y ≤ L k → |t| ≤ 1 →
        S k (y, t) ∈ φ '' (σ k '' (Icc (-(9 / 4)) (9 / 4) ×ˢ Icc (-1) 1)) :=
      fun k y t hy0 hy ht => ⟨_, ⟨(θ k y, t), ⟨hθmem k y hy0 hy, abs_le.1 ht⟩, rfl⟩, rfl⟩
    ext x
    simp only [mem_iUnion, mem_union, Sum.exists]
    constructor
    · rintro (⟨j, ⟨y, t⟩, ⟨-, ht⟩, rfl⟩ | ⟨k, ⟨y, t⟩, ⟨hy, ht⟩, rfl⟩ |
        ⟨k, ⟨y, t⟩, ⟨hy, ht⟩, rfl⟩)
      · exact Or.inl (Or.inl ⟨j, y, t, abs_le.2 ht, rfl⟩)
      · have ht' : |t| ≤ 1 := abs_le.2 ht
        rcases eq_or_lt_of_le hy.1 with rfl | hy0
        · -- the beginning of a strip of the cut is the end of a closing strip
          refine Or.inr ⟨π.symm k, ?_⟩
          have h1 := hSA (π.symm k) 0 t
            (by rw [abs_zero]; have := hcut.lS_pos (π (π.symm k)); positivity) ht'
          rw [Equiv.apply_symm_apply, add_zero] at h1
          change Λ k (0, t) ∈ _
          rw [h1]
          exact hSimg _ _ _ (hLpos _).le le_rfl ht'
        · rcases eq_or_lt_of_le hy.2 with rfl | hy1
          · -- the end of a strip of the cut is the beginning of a closing strip
            refine Or.inr ⟨k, ?_⟩
            have h1 := hAS k 0 t (by rw [abs_zero]; have := hcut.lE_pos k; positivity) ht'
            rw [add_zero] at h1
            change Λ k (len k, t) ∈ _
            rw [← h1]
            exact hSimg _ _ _ le_rfl (hLpos _).le ht'
          · exact Or.inl (Or.inr ⟨k, (y, t), ⟨⟨hy0, hy1⟩, ht⟩, rfl⟩)
      · exact Or.inr ⟨k, hSimg k y t hy.1 hy.2 (abs_le.2 ht)⟩
    · rintro ((⟨j, s, t, ht, rfl⟩ | ⟨k, ⟨y, t⟩, ⟨hy, ht⟩, rfl⟩) |
        ⟨k, _, ⟨⟨r, t⟩, ⟨hr, ht⟩, rfl⟩, rfl⟩)
      · refine Or.inl ⟨j, (s - ⌊s⌋, t), ⟨⟨sub_nonneg.2 (Int.floor_le s), ?_⟩, abs_le.1 ht⟩, ?_⟩
        · change s - ⌊s⌋ ≤ 1
          linarith [Int.lt_floor_add_one s]
        · change bZ j (s - ⌊s⌋, t) = bZ j (s, t)
          have h1 := hcut.isBandFamily.apply_add_int j s t (-⌊s⌋)
          rw [← h1]
          congr 2
          push_cast
          ring
      · exact Or.inr (Or.inl ⟨k, (y, t), ⟨⟨hy.1.le, hy.2.le⟩, ht⟩, rfl⟩)
      · have hr' : r ∈ θ k '' Icc 0 (9 * (lE k + lS (π k)) / 4) := by
          rw [(hθ k).image_Icc (hcut.lE_pos k) (hcut.lS_pos (π k))]
          exact hr
        obtain ⟨y, hy, rfl⟩ := hr'
        exact Or.inr (Or.inr ⟨k, (y, t), ⟨hy, ht⟩, rfl⟩)

/-! ### Closing a cut by the strands of the crossing -/

/-- A strand run through with its change of parameter sweeps out what the strand sweeps out. -/
theorem image_boxStrand_strandShift (d : Fin 4) :
    (fun q : ℝ × ℝ => boxStrand d (strandShift q.1, q.2)) ''
        (Icc (-(9 / 4)) (9 / 4) ×ˢ Icc (-1) 1) =
      boxStrand d '' (Icc (-(5 / 2)) (5 / 2) ×ˢ Icc (-1) 1) := by
  ext p
  constructor
  · rintro ⟨⟨r, t⟩, ⟨hr, ht⟩, rfl⟩
    exact ⟨(strandShift r, t), ⟨image_strandShift ▸ mem_image_of_mem _ hr, ht⟩, rfl⟩
  · rintro ⟨⟨u, t⟩, ⟨hu, ht⟩, rfl⟩
    have hu' : u ∈ strandShift '' Icc (-(9 / 4)) (9 / 4) := by
      rw [image_strandShift]
      exact hu
    obtain ⟨r, hr, rfl⟩ := hu'
    exact ⟨(r, t), ⟨hr, ht⟩, rfl⟩

/-- **Closing a cut by the strands of the crossing.**  If every strip of a cut ends on the face
opposite to a face on which a strip begins, the two strands of the crossing which enter the box
through the faces on which the strips end, run through with changes of speed, form with the
bands away from the crossing and the strips of the cut a system of pieces which continue each
other; the pieces sweep out the bands away from the crossing, the strips of the cut between
their ends, and the crossing in the box. -/
theorem IsCrossingCutM.closing_boxStrand (hcut : IsCrossingCutM I φ bZ Λ len lS lE dS dE)
    (hφ : ContMDiff 𝓘(ℝ, E3) I ∞ φ) (hinj : InjOn φ standardBall)
    (hder : ∀ p ∈ standardBall, Injective (mfderiv 𝓘(ℝ, E3) I φ p))
    (hint : ∀ p ∈ standardBall, I.IsInteriorPoint (φ p)) (π : Equiv.Perm (Fin 2))
    (hopp : ∀ k, dS (π k) = dE k + 2) {θ : Fin 2 → ℝ → ℝ}
    (hθ : ∀ k, IsSpeedChange (θ k) (lE k) (lS (π k))) :
    IsPieceSystem I
        (closingPiece bZ Λ fun k =>
          chartStripM φ (fun q => boxStrand (dE k) (strandShift q.1, q.2)) (θ k))
        (closingLength m len fun k => 9 * (lE k + lS (π k)) / 4) (closingPerm m π) ∧
      ⋃ p, closingPiece bZ Λ (fun k =>
            chartStripM φ (fun q => boxStrand (dE k) (strandShift q.1, q.2)) (θ k)) p ''
          (Icc 0 (closingLength m len (fun k => 9 * (lE k + lS (π k)) / 4) p) ×ˢ Icc (-1) 1) =
        bandSet bZ ∪ (⋃ k, Λ k '' (Ioo 0 (len k) ×ˢ Icc (-1) 1)) ∪
          φ '' (crossingTangle ∩ crossBox) := by
  -- one strip ends on a face of the upper band, the other one on a face of the lower band
  have hpar : ((dE 0 = 0 ∨ dE 0 = 2) ∧ (dE 1 = 1 ∨ dE 1 = 3)) ∨
      ((dE 0 = 1 ∨ dE 0 = 3) ∧ (dE 1 = 0 ∨ dE 1 = 2)) := by
    have h1 : dE 0 ≠ dE 1 := fun e => absurd (hcut.finish_injective e) (by decide)
    have h2 : dE 0 + 2 ≠ dE 1 := fun e => hcut.start_ne_finish (π 0) 1 ((hopp 0).trans e)
    generalize dE 0 = a at h1 h2 ⊢
    generalize dE 1 = b at h1 h2 ⊢
    revert a b
    decide
  have hσ : ∀ k, IsBoxStrip (fun q : ℝ × ℝ => boxStrand (dE k) (strandShift q.1, q.2)) (dE k)
      (dS (π k)) := fun k => by
    rw [hopp k]
    exact isBoxStrip_boxStrand (dE k)
  have hdisj : Disjoint
      ((fun q : ℝ × ℝ => boxStrand (dE 0) (strandShift q.1, q.2)) ''
        (Icc (-(9 / 4)) (9 / 4) ×ˢ Icc (-1) 1))
      ((fun q : ℝ × ℝ => boxStrand (dE 1) (strandShift q.1, q.2)) ''
        (Icc (-(9 / 4)) (9 / 4) ×ˢ Icc (-1) 1)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨q, hq, rfl⟩ ⟨q', hq', h⟩
    rcases hpar with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact boxStrand_ne h0 h1 (q := (strandShift q.1, q.2)) (abs_le.2 hq.2) h.symm
    · exact boxStrand_ne h1 h0 (q := (strandShift q'.1, q'.2)) (abs_le.2 hq'.2) h
  obtain ⟨hP, hU⟩ := hcut.closing hφ hinj hder hint π hσ hdisj hθ
  refine ⟨hP, hU.trans ?_⟩
  congr 1
  have hunion : (⋃ k, φ '' ((fun q : ℝ × ℝ => boxStrand (dE k) (strandShift q.1, q.2)) ''
      (Icc (-(9 / 4)) (9 / 4) ×ˢ Icc (-1) 1))) =
      φ '' (boxStrand (dE 0) '' (Icc (-(5 / 2)) (5 / 2) ×ˢ Icc (-1) 1)) ∪
        φ '' (boxStrand (dE 1) '' (Icc (-(5 / 2)) (5 / 2) ×ˢ Icc (-1) 1)) := by
    ext x
    simp only [mem_iUnion, Fin.exists_fin_two, mem_union, image_boxStrand_strandShift]
  rw [hunion, ← image_union, crossingTangle, union_inter_distrib_right]
  rcases hpar with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · rw [image_boxStrand_over h0, image_boxStrand_under h1]
  · rw [image_boxStrand_under h0, image_boxStrand_over h1, union_comm]

/-! ### Closing a cut by the bands of a smoothing -/

/-- **Closing a cut by the bands of a smoothing.**  Let `μ` be the pairing of the four faces of
the box by a smoothing `T` of the crossing, as in
`Skein.KauffmanSphere.exists_pairing_of_smoothing`, and let every strip of a cut end on a face
paired with the face on which the strip which `π` assigns to it begins.  The two bands of the
smoothing around the corners between these faces, run through with changes of speed, form with
the bands away from the crossing and the strips of the cut a system of pieces which continue
each other; the pieces sweep out the bands away from the crossing, the strips of the cut between
their ends, and the smoothing in the box. -/
theorem IsCrossingCutM.closing_smoothing (hcut : IsCrossingCutM I φ bZ Λ len lS lE dS dE)
    (hφ : ContMDiff 𝓘(ℝ, E3) I ∞ φ) (hinj : InjOn φ standardBall)
    (hder : ∀ p ∈ standardBall, Injective (mfderiv 𝓘(ℝ, E3) I φ p))
    (hint : ∀ p ∈ standardBall, I.IsInteriorPoint (φ p)) (π : Equiv.Perm (Fin 2))
    {T C : Set E3} {μ : Fin 4 → Fin 4} (hμ : ∀ d, μ d = d + 1 ∨ μ d = d + 3)
    (hpair : ∀ d d' : Fin 4, d' ≠ d → d' ≠ μ d →
      T = smoothingRegion (axis d) (axis (μ d)) ∪ smoothingRegion (axis d') (axis (μ d')) ∧
      C = smoothingCore (axis d) (axis (μ d)) ∪ smoothingCore (axis d') (axis (μ d')) ∧
      Disjoint (smoothingRegion (axis d) (axis (μ d)))
        (smoothingRegion (axis d') (axis (μ d'))))
    (hπ : ∀ k, dS (π k) = μ (dE k)) {θ : Fin 2 → ℝ → ℝ}
    (hθ : ∀ k, IsSpeedChange (θ k) (lE k) (lS (π k))) :
    IsPieceSystem I
        (closingPiece bZ Λ fun k =>
          chartStripM φ (smoothingStrip (axis (dE k)) (axis (dS (π k)))) (θ k))
        (closingLength m len fun k => 9 * (lE k + lS (π k)) / 4) (closingPerm m π) ∧
      ⋃ p, closingPiece bZ Λ (fun k =>
            chartStripM φ (smoothingStrip (axis (dE k)) (axis (dS (π k)))) (θ k)) p ''
          (Icc 0 (closingLength m len (fun k => 9 * (lE k + lS (π k)) / 4) p) ×ˢ Icc (-1) 1) =
        bandSet bZ ∪ (⋃ k, Λ k '' (Ioo 0 (len k) ×ˢ Icc (-1) 1)) ∪ φ '' (T ∩ crossBox) := by
  have hperp : ∀ k, dS (π k) = dE k + 1 ∨ dS (π k) = dE k + 3 := fun k => by
    rw [hπ k]
    exact hμ _
  have h10 : dE 1 ≠ dE 0 := fun e => absurd (hcut.finish_injective e) (by decide)
  have h1μ : dE 1 ≠ μ (dE 0) := fun e => hcut.start_ne_finish (π 0) 1 (by rw [hπ 0, e])
  obtain ⟨hTeq, -, hdisj⟩ := hpair (dE 0) (dE 1) h10 h1μ
  rw [← hπ 0, ← hπ 1] at hTeq hdisj
  have himg := fun k => image_smoothingStrip (hperp k)
  have hdisj' : Disjoint
      (smoothingStrip (axis (dE 0)) (axis (dS (π 0))) '' (Icc (-(9 / 4)) (9 / 4) ×ˢ Icc (-1) 1))
      (smoothingStrip (axis (dE 1)) (axis (dS (π 1))) ''
        (Icc (-(9 / 4)) (9 / 4) ×ˢ Icc (-1) 1)) := by
    rw [himg 0, himg 1]
    exact hdisj.mono inter_subset_left inter_subset_left
  obtain ⟨hP, hU⟩ := hcut.closing hφ hinj hder hint π
    (fun k => isBoxStrip_smoothingStrip (hperp k)) hdisj' hθ
  refine ⟨hP, hU.trans ?_⟩
  congr 1
  rw [hTeq, union_inter_distrib_right, image_union]
  ext x
  simp only [mem_iUnion, Fin.exists_fin_two, mem_union, himg]

/-! ### The set swept out by a cut with its second strip reversed -/

omit [TopologicalSpace M] in
/-- The strips of a cut with its second strip reversed sweep out, between their ends, the same
set as the strips of the cut. -/
theorem iUnion_image_reverse (Λ : Fin 2 → ℝ × ℝ → M) (len : Fin 2 → ℝ) :
    ⋃ k, (![Λ 0, fun q => Λ 1 (len 1 - q.1, -q.2)] : Fin 2 → ℝ × ℝ → M) k ''
        (Ioo 0 (len k) ×ˢ Icc (-1) 1) =
      ⋃ k, Λ k '' (Ioo 0 (len k) ×ˢ Icc (-1) 1) := by
  have h1 : (fun q : ℝ × ℝ => Λ 1 (len 1 - q.1, -q.2)) '' (Ioo 0 (len 1) ×ˢ Icc (-1) 1) =
      Λ 1 '' (Ioo 0 (len 1) ×ˢ Icc (-1) 1) := by
    ext x
    simp only [mem_image, mem_prod, mem_Ioo, mem_Icc, Prod.exists]
    constructor
    · rintro ⟨y, t, ⟨⟨hy, hy'⟩, ht, ht'⟩, rfl⟩
      exact ⟨len 1 - y, -t, ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, rfl⟩
    · rintro ⟨y, t, ⟨⟨hy, hy'⟩, ht, ht'⟩, rfl⟩
      exact ⟨len 1 - y, -t, ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, by simp⟩
  ext x
  simp only [mem_iUnion, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, h1]

end KauffmanSphere

end Skein
