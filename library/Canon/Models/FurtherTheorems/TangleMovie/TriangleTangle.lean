/-
Three strands, one of which slides across the crossing of the two others.
-/
import Canon.Lemmas.Tangle.GraphBraid.Ramp
import Canon.Lemmas.Tangle.GraphDiagram
import Canon.Models.FurtherTheorems.TangleMovie.Trace

/-!
# Three strands

The tangles `triangleTangle t` of three strands that rise, the first from the left to the right, the
third from the right to the left and the second between them.  Any two of them cross once, and the
earlier one passes in front.  As the time `t` grows, the second strand slides from the left of the
crossing of the others to its right; it passes through this crossing at the time `1 / 2`.
-/

open Set TangleB.Curve
open scoped ContDiff

namespace FurtherTheorems.TangleMovie

/-- How far the second strand stands to the right of the crossing of the others at the time `t`. -/
noncomputable def slide (t : ℝ) : ℝ := smoothStep t / 4 - 1 / 8

theorem abs_slide_le (t : ℝ) : |slide t| ≤ 1 / 8 := by
  have h0 := smoothStep_nonneg t
  have h1 := smoothStep_le_one t
  rw [slide, abs_le]
  constructor <;> linarith

theorem slide_eq_zero_iff {t : ℝ} : slide t = 0 ↔ t = 1 / 2 := by
  rw [← smoothStep_eq_half_iff, slide]
  constructor <;> intro h <;> linarith

theorem slide_of_le {t : ℝ} (h : t ≤ 1 / 3) : slide t = -(1 / 8) := by
  rw [slide, smoothStep_of_le h]
  norm_num

theorem slide_of_ge {t : ℝ} (h : 2 / 3 ≤ t) : slide t = 1 / 8 := by
  rw [slide, smoothStep_of_ge h]
  norm_num

/-- A smooth function that is `1` near the height `1 / 2` and `0` far from it. -/
noncomputable def middle (z : ℝ) : ℝ := shelf (1 / 4) (2 * z - 1 / 2)

theorem contDiff_middle : ContDiff ℝ ∞ middle :=
  (shelf_contDiff _).comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

theorem middle_of_mem {z : ℝ} (h : z ∈ Icc (1 / 3 : ℝ) (2 / 3)) : middle z = 1 :=
  shelf_of_mem (by norm_num) ⟨by linarith [h.1], by linarith [h.2]⟩

theorem middle_of_ge {z : ℝ} (h : z ≤ 1 / 4 ∨ 3 / 4 ≤ z) : middle z = 0 := by
  rcases h with h | h
  · exact shelf_of_le (by norm_num) (by linarith)
  · exact shelf_of_ge (by norm_num) (by linarith)

theorem middle_nonneg (z : ℝ) : 0 ≤ middle z := shelf_nonneg _ _

theorem abs_mul_middle_le {s : ℝ} (hs : |s| ≤ 1 / 8) (z : ℝ) : |s * middle z| ≤ 1 / 8 := by
  rw [abs_mul, abs_of_nonneg (middle_nonneg z)]
  exact (mul_le_of_le_one_right (abs_nonneg s) (shelf_le_one _ _)).trans hs

/-- The strands `0`, `1` and `2` run to the right, straight up and to the left. -/
def heading : Fin 3 → ℝ := ![1, 0, -1]

/-- The `x`-coordinate of the strand `i` at the height `z`. -/
noncomputable def triangleX (t : ℝ) (i : Fin 3) (z : ℝ) : ℝ :=
  1 + 3 / 4 * (heading i * (ramp (1 / 4) z - 1 / 2) + (1 - heading i ^ 2) * slide t * middle z)

/-- The `y`-coordinate of the strand `i` at the height `z`. -/
noncomputable def triangleY (i : Fin 3) (z : ℝ) : ℝ := -heading i * middle z / 2

/-- The height at which the strands `i` and `j` cross. -/
noncomputable def meet (t : ℝ) (i j : Fin 3) : ℝ := 1 / 2 + slide t * (heading i + heading j)

theorem meet_comm (t : ℝ) (i j : Fin 3) : meet t i j = meet t j i := by
  rw [meet, meet, add_comm (heading i)]

theorem ramp_eq_iff_meet {s z : ℝ} (hs : |s| ≤ 1 / 8) (hz : z ∈ Icc (0 : ℝ) 1) :
    ramp (1 / 4) z = 1 / 2 + s * middle z ↔ z = 1 / 2 + s := by
  have h1 := abs_le.1 hs
  constructor
  · intro h
    have h2 := abs_le.1 (abs_mul_middle_le hs z)
    have h3 : z = 1 / 2 + s * middle z :=
      (ramp_eq_iff (by norm_num) (by norm_num) hz ⟨by linarith, by linarith⟩).1 h
    rw [middle_of_mem ⟨by linarith, by linarith⟩, mul_one] at h3
    exact h3
  · rintro rfl
    rw [middle_of_mem ⟨by linarith, by linarith⟩, mul_one]
    exact ramp_of_mem (by norm_num) ⟨by linarith, by linarith⟩

theorem heading_injective : Function.Injective heading := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [heading]

theorem abs_heading_add_le {i j : Fin 3} (hij : i ≠ j) : |heading i + heading j| ≤ 1 := by
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | norm_num [heading]

theorem triangleX_eq_iff {t : ℝ} {i j : Fin 3} (hij : i ≠ j) {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    triangleX t i z = triangleX t j z ↔ z = meet t i j := by
  have h1 : |slide t * (heading i + heading j)| ≤ 1 / 8 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_heading_add_le hij)).trans (abs_slide_le t)
  have h2 : heading i - heading j ≠ 0 := sub_ne_zero.2 fun h => hij (heading_injective h)
  rw [meet, ← ramp_eq_iff_meet h1 hz, triangleX, triangleX]
  constructor
  · intro h
    refine mul_left_cancel₀ h2 ?_
    linear_combination 4 / 3 * h
  · intro h
    linear_combination 3 / 4 * (heading i - heading j) * h

theorem meet_mem (t : ℝ) {i j : Fin 3} (hij : i ≠ j) :
    meet t i j ∈ Icc (3 / 8 : ℝ) (5 / 8) := by
  have h1 : |slide t * (heading i + heading j)| ≤ 1 / 8 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_heading_add_le hij)).trans (abs_slide_le t)
  have h2 := abs_le.1 h1
  constructor <;> rw [meet] <;> linarith

theorem contDiff_triangleX : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => triangleX q.1 i q.2 := by
  intro i
  have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ => slide q.1 :=
    ((smoothStep_contDiff.comp contDiff_fst).div_const _).sub contDiff_const
  have h2 : ContDiff ℝ ∞ fun q : ℝ × ℝ => middle q.2 := contDiff_middle.comp contDiff_snd
  have h3 : ContDiff ℝ ∞ fun q : ℝ × ℝ => ramp (1 / 4) q.2 := (ramp_contDiff _).comp contDiff_snd
  unfold triangleX
  fun_prop

theorem contDiff_triangleY (i : Fin 3) : ContDiff ℝ ∞ (triangleY i) :=
  (contDiff_const.mul contDiff_middle).div_const _

/-- The tangle of the three strands at the time `t`, in the box of width `2` and height `1`. -/
noncomputable def triangleTangle (t : ℝ) : TangleB 3 0 :=
  TangleB.ofGraphs 2 two_pos (triangleX t) triangleY
    (fun i => ContDiff.comp (f := fun z : ℝ => (t, z)) (contDiff_triangleX i)
      (contDiff_const.prodMk contDiff_id)) contDiff_triangleY
    (fun i j z hz h1 h2 => by
      by_contra hij
      rw [triangleX_eq_iff hij hz] at h1
      have h3 := meet_mem t hij
      rw [← h1] at h3
      rw [triangleY, triangleY, middle_of_mem ⟨by linarith [h3.1], by linarith [h3.2]⟩] at h2
      exact hij (heading_injective (by linarith)))
    (fun i z hz => by
      have h1 := ramp_mem (1 / 4) hz
      have h2 := abs_le.1 (abs_mul_middle_le (abs_slide_le t) z)
      have h3 := middle_nonneg z
      have h4 : middle z ≤ 1 := shelf_le_one _ _
      have h5 : heading i = 1 ∨ heading i = 0 ∨ heading i = -1 := by fin_cases i <;> simp [heading]
      unfold triangleX triangleY
      rcases h5 with h5 | h5 | h5 <;> rw [h5] <;> refine ⟨?_, ?_, ?_, ?_⟩ <;>
        linarith [h1.1, h1.2])
    (fun i => by
      constructor <;> rw [triangleY, middle_of_ge (by norm_num)] <;> simp)

theorem isGraphOf_triangleTangle (t : ℝ) : (triangleTangle t).IsGraphOf (triangleX t) triangleY :=
  fun _ _ => rfl

/-- Near the height `1 / 2` the strands are straight. -/
theorem triangleX_of_mem (t : ℝ) (i : Fin 3) {z : ℝ} (hz : z ∈ Icc (1 / 3 : ℝ) (2 / 3)) :
    triangleX t i z = 1 + 3 / 4 * (heading i * (z - 1 / 2) + (1 - heading i ^ 2) * slide t) := by
  rw [triangleX, middle_of_mem hz, mul_one, ramp_of_mem (by norm_num)
    ⟨by linarith [hz.1], by linarith [hz.2]⟩]

theorem deriv_triangleX (t : ℝ) (i : Fin 3) {z : ℝ} (hz : z ∈ Icc (3 / 8 : ℝ) (5 / 8)) :
    deriv (triangleX t i) z = 3 / 4 * heading i := by
  have h : triangleX t i =ᶠ[nhds z] fun z =>
      1 + 3 / 4 * (heading i * (z - 1 / 2) + (1 - heading i ^ 2) * slide t) := by
    filter_upwards [Icc_mem_nhds (a := (1 / 3 : ℝ)) (b := 2 / 3) (by linarith [hz.1])
      (by linarith [hz.2])] with y hy using triangleX_of_mem t i hy
  rw [h.deriv_eq]
  simp

/-- The diagram of the three strands is in general position except at the time `1 / 2`. -/
theorem hasGenericProjection_triangleTangle {t : ℝ} :
    (triangleTangle t).HasGenericProjection ↔ t ≠ 1 / 2 := by
  have hG := isGraphOf_triangleTangle t
  constructor
  · rintro ⟨-, -, h⟩ ht
    have hz : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
    have hp : ∀ i j, TangleB.proj (triangleX t i (1 / 2), triangleY i (1 / 2), 1 / 2) =
        TangleB.proj (triangleX t j (1 / 2), triangleY j (1 / 2), 1 / 2) := fun i j => by
      refine Prod.ext ?_ rfl
      by_cases hij : i = j
      · rw [hij]
      · refine (triangleX_eq_iff hij hz).2 ?_
        rw [meet, slide_eq_zero_iff.2 ht]
        ring
    have hne : ∀ i j, (triangleX t i (1 / 2), triangleY i (1 / 2), (1 / 2 : ℝ)) =
        (triangleX t j (1 / 2), triangleY j (1 / 2), 1 / 2) → i = j := fun i j h => by
      have h1 : triangleY i (1 / 2) = triangleY j (1 / 2) := congrArg (fun p => p.2.1) h
      rw [triangleY, triangleY, middle_of_mem (by norm_num)] at h1
      exact heading_injective (by linarith)
    rcases h _ (hG.point_mem_carrier 0 hz) _ (hG.point_mem_carrier 1 hz) _
      (hG.point_mem_carrier 2 hz) (hp 0 1) (hp 1 2) with h | h | h
    · exact absurd (hne 0 1 h) (by decide)
    · exact absurd (hne 1 2 h) (by decide)
    · exact absurd (hne 0 2 h) (by decide)
  · intro ht
    refine hG.hasGenericProjection (fun i j hij z hz h => ?_) fun i j k z hz h1 h2 => ?_
    · have h1 := meet_mem t hij
      rw [← (triangleX_eq_iff hij hz).1 h] at h1
      rw [deriv_triangleX t i h1, deriv_triangleX t j h1]
      exact fun h => hij (heading_injective (by linarith))
    · by_contra hcon
      rw [not_or, not_or] at hcon
      obtain ⟨hij, hjk, hik⟩ := hcon
      have h3 := ((triangleX_eq_iff hij hz).1 h1).symm.trans ((triangleX_eq_iff hjk hz).1 h2)
      have h4 : slide t * (heading i - heading k) = 0 := by
        rw [meet, meet] at h3
        linarith
      rcases mul_eq_zero.1 h4 with h | h
      · exact ht (slide_eq_zero_iff.1 h)
      · exact hik (heading_injective (sub_eq_zero.1 h))

/-- Far from the height `1 / 2` the strands do not move. -/
theorem triangleTangle_arc_of_ge (t : ℝ) (i : Fin 3) {z : ℝ} (h : z ≤ 1 / 4 ∨ 3 / 4 ≤ z) :
    (triangleTangle t).arc i z = (1 + 3 / 4 * (heading i * (ramp (1 / 4) z - 1 / 2)), 0, z) := by
  rw [isGraphOf_triangleTangle t i z, triangleX, triangleY, middle_of_ge h]
  simp

theorem triangleTangle_arc_of_le (t : ℝ) (i : Fin 3) {z : ℝ} (h : z ≤ 1 / 12) :
    (triangleTangle t).arc i z = (1 - 3 / 8 * heading i, 0, z) := by
  rw [triangleTangle_arc_of_ge t i (Or.inl (by linarith)),
    ramp_of_le (by norm_num) (by norm_num) (by linarith)]
  refine Prod.ext ?_ rfl
  show 1 + 3 / 4 * (heading i * (0 - 1 / 2)) = 1 - 3 / 8 * heading i
  ring

theorem triangleTangle_arc_of_ge' (t : ℝ) (i : Fin 3) {z : ℝ} (h : 11 / 12 ≤ z) :
    (triangleTangle t).arc i z = (1 + 3 / 8 * heading i, 0, z) := by
  rw [triangleTangle_arc_of_ge t i (Or.inr (by linarith)), ramp_of_ge (by norm_num) (by linarith)]
  refine Prod.ext ?_ rfl
  show 1 + 3 / 4 * (heading i * (1 - 1 / 2)) = 1 + 3 / 8 * heading i
  ring

theorem hasStraightEnds_triangleTangle (t : ℝ) : HasStraightEnds (triangleTangle t) := by
  refine ⟨1 / 12, by norm_num, fun i s => ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [triangleTangle_arc_of_le t i (z := s) (by linarith),
      triangleTangle_arc_of_le t i (z := 0) (by norm_num)]
    simp [inward]
  · rw [triangleTangle_arc_of_ge' t i (z := s) (by linarith),
      triangleTangle_arc_of_ge' t i (z := 1) (by norm_num)]
    simp [inward]

/-- The tangles of the three strands sweep out a cobordism. -/
theorem isMotion_triangleTangle :
    IsMotion (triangleTangle 0) (triangleTangle 1) triangleTangle (1 / 4) := by
  have h : ∀ {t t' : ℝ}, slide t = slide t' → triangleTangle t = triangleTangle t' := by
    intro t t' h
    have hx : triangleX t = triangleX t' := by
      unfold triangleX
      rw [h]
    unfold triangleTangle
    simp only [hx]
  refine ⟨by norm_num, ⟨fun _ => rfl, fun _ => rfl, fun i => ?_, fun j => j.elim0⟩,
    hasStraightEnds_triangleTangle 0, fun t ht => h ?_, fun t ht => h ?_, fun t i s hs => ?_⟩
  · exact (contDiff_triangleX i).prodMk (((contDiff_triangleY i).comp contDiff_snd).prodMk
      contDiff_snd)
  · rw [slide_of_le (by linarith), slide_of_le (by norm_num)]
  · rw [slide_of_ge (by linarith), slide_of_ge (by norm_num)]
  · have hs' : s ≤ 1 / 4 ∨ 3 / 4 ≤ s := hs.imp (fun h => by linarith) fun h => by linarith
    rw [triangleTangle_arc_of_ge t i hs', triangleTangle_arc_of_ge 0 i hs']

section Points

theorem heading_strictAnti : StrictAnti heading := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | norm_num [heading]

/-- The first of two strands passes in front of the second one. -/
theorem inFront_arc_meet (t : ℝ) {i j : Fin 3} (hij : i < j) :
    TangleB.InFront ((triangleTangle t).arc i (meet t i j))
      ((triangleTangle t).arc j (meet t i j)) := by
  have h := meet_mem t hij.ne
  refine ⟨Prod.ext ((triangleX_eq_iff hij.ne ⟨?_, ?_⟩).2 rfl) rfl, ?_⟩
  · linarith [h.1]
  · linarith [h.2]
  · show triangleY i (meet t i j) < triangleY j (meet t i j)
    rw [triangleY, triangleY, middle_of_mem ⟨by linarith [h.1], by linarith [h.2]⟩]
    linarith [heading_strictAnti hij]

/-- Where a strand runs through a crossing it meets another strand. -/
theorem exists_eq_meet {t s : ℝ} {i : Fin 3}
    (h : TangleB.proj ((triangleTangle t).arc i s) ∈ (triangleTangle t).crossings) :
    ∃ j, i ≠ j ∧ s = meet t i j := by
  obtain ⟨j, k, hjk, hs, h1, h2⟩ := (isGraphOf_triangleTangle t).mem_crossings.1 h
  change s ∈ Icc (0 : ℝ) 1 at hs
  change triangleX t j s = triangleX t i s at h1
  change triangleX t k s = triangleX t i s at h2
  by_cases hj : i = j
  · have hk : i ≠ k := hj ▸ hjk
    exact ⟨k, hk, (triangleX_eq_iff hk hs).1 h2.symm⟩
  · exact ⟨j, hj, (triangleX_eq_iff hj hs).1 h1.symm⟩

/-- The crossing of the first and the third strand rests, and the two others move from its left to
its right. -/
theorem crossings_triangleTangle (t : ℝ) : (triangleTangle t).crossings =
    {(1 + 3 / 4 * slide t, 1 / 2 + slide t), (1, 1 / 2),
      (1 + 3 / 4 * slide t, 1 / 2 - slide t)} := by
  have h : ∀ {i j}, i ≠ j → triangleX t i (meet t i j) = 1 + 3 / 4 * (heading i *
      (slide t * (heading i + heading j)) + (1 - heading i ^ 2) * slide t) := fun {i j} hij => by
    have h := meet_mem t hij
    rw [triangleX_of_mem t i ⟨by linarith [h.1], by linarith [h.2]⟩, meet]
    ring
  have key : ∀ {c}, c ∈ (triangleTangle t).crossings ↔
      ∃ i j, i ≠ j ∧ c = (triangleX t i (meet t i j), meet t i j) := fun {c} => by
    refine (isGraphOf_triangleTangle t).mem_crossings.trans (exists_congr fun i => exists_congr
      fun j => and_congr_right fun hij => ⟨fun ⟨hz, h1, h2⟩ => ?_, ?_⟩)
    · have h3 := (triangleX_eq_iff hij hz).1 (h1.trans h2.symm)
      exact Prod.ext (h3 ▸ h1.symm) h3
    · rintro rfl
      have hz : meet t i j ∈ Icc (0 : ℝ) 1 := Icc_subset_Icc (by norm_num) (by norm_num)
        (meet_mem t hij)
      exact ⟨hz, rfl, ((triangleX_eq_iff hij hz).2 rfl).symm⟩
  ext c
  rw [key]
  constructor
  · rintro ⟨i, j, hij, rfl⟩
    rw [h hij, meet]
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | simp [heading, sub_eq_add_neg]
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, 1, by decide, by rw [h (by decide), meet]; simp [heading]⟩
    · exact ⟨0, 2, by decide, by rw [h (by decide), meet]; simp [heading]⟩
    · exact ⟨1, 2, by decide, by rw [h (by decide), meet]; simp [heading, sub_eq_add_neg]⟩

theorem le_abs_ramp {s : ℝ} (h : s ≤ 1 / 4 ∨ 3 / 4 ≤ s) : 1 / 4 ≤ |ramp (1 / 4) s - 1 / 2| := by
  rcases h with h | h
  · have h1 := shelf_nonneg (1 / 4) s
    have h2 := shelf_le_one (1 / 4) s
    rw [ramp, smoothStep_sub_of_le (by norm_num) (by linarith), le_abs]
    right
    nlinarith
  · have h1 := smoothStep_nonneg ((s - 1) / (1 / 4) + 1)
    have h2 := smoothStep_le_one ((s - 1) / (1 / 4) + 1)
    rw [ramp, shelf, smoothStep_div_of_ge (by norm_num) (by linarith), le_abs]
    left
    nlinarith

/-- The height at which a strand enters the disc. -/
noncomputable def entry : Fin 3 → ℝ := ![1 / 4, 3 / 16, 1 / 4]

theorem entry_mem (i : Fin 3) : entry i ∈ Icc (3 / 16 : ℝ) (1 / 4) := by
  fin_cases i <;> norm_num [entry]

/-- Between the heights `1/4` and `3/4` the strands are in a round disc. -/
theorem sq_triangleX_add_lt (t : ℝ) (i : Fin 3) {s : ℝ} (h : s ∈ Ioo (1 / 4 : ℝ) (3 / 4)) :
    (triangleX t i s - 1) ^ 2 + (s - 1 / 2) ^ 2 < (5 / 16) ^ 2 := by
  have h1 : (s - 1 / 2) ^ 2 < 1 / 16 := by nlinarith [h.1, h.2]
  have h2 : |slide t * middle s| ^ 2 ≤ (1 / 8) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) (abs_mul_middle_le (abs_slide_le t) s) 2
  rw [sq_abs] at h2
  have h3 : heading i = 0 ∨ heading i ^ 2 = 1 := by fin_cases i <;> norm_num [heading]
  rw [triangleX, ramp_of_mem (by norm_num) ⟨by linarith [h.1], by linarith [h.2]⟩]
  rcases h3 with h3 | h3
  · rw [h3]
    linarith
  · have h4 : (1 + 3 / 4 * (heading i * (s - 1 / 2)) - 1) ^ 2 =
        9 / 16 * (heading i ^ 2 * (s - 1 / 2) ^ 2) := by ring
    rw [h3, sub_self, zero_mul, zero_mul, add_zero, h4, h3]
    linarith

/-- The strand `i` is in the disc exactly between the heights `entry i` and `1 - entry i`. -/
theorem proj_triangle_mem_disc_iff {t : ℝ} {i : Fin 3} {s : ℝ} :
    (TangleB.proj ((triangleTangle t).arc i s) ∈ disc (1, 1 / 2) (5 / 16) ↔
      s ∈ Icc (entry i) (1 - entry i)) ∧
    (TangleB.proj ((triangleTangle t).arc i s) ∈ openDisc (1, 1 / 2) (5 / 16) ↔
      s ∈ Ioo (entry i) (1 - entry i)) := by
  have he := (entry_mem i).2
  by_cases h : s ∈ Ioo (1 / 4 : ℝ) (3 / 4)
  · have h1 := sq_triangleX_add_lt t i h
    exact ⟨iff_of_true h1.le ⟨by linarith [h.1], by linarith [h.2]⟩,
      iff_of_true h1 ⟨by linarith [h.1], by linarith [h.2]⟩⟩
  · have h1 : s ≤ 1 / 4 ∨ 3 / 4 ≤ s := by
      by_contra hcon
      rw [not_or, not_le, not_le] at hcon
      exact h hcon
    rw [triangleTangle_arc_of_ge t i h1]
    show ((1 + 3 / 4 * (heading i * (ramp (1 / 4) s - 1 / 2)) - 1) ^ 2 + (s - 1 / 2) ^ 2 ≤
      (5 / 16) ^ 2 ↔ _) ∧ ((1 + 3 / 4 * (heading i * (ramp (1 / 4) s - 1 / 2)) - 1) ^ 2 +
        (s - 1 / 2) ^ 2 < (5 / 16) ^ 2 ↔ _)
    have h2 : heading i = 0 ∧ entry i = 3 / 16 ∨ heading i ^ 2 = 1 ∧ entry i = 1 / 4 := by
      fin_cases i <;> norm_num [heading, entry]
    have h3 : (1 + 3 / 4 * (heading i * (ramp (1 / 4) s - 1 / 2)) - 1) ^ 2 =
      9 / 16 * (heading i ^ 2 * (ramp (1 / 4) s - 1 / 2) ^ 2) := by ring
    rw [h3]
    rcases h2 with ⟨h2, h4⟩ | ⟨h2, h4⟩
    · rw [h2, h4]
      refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
      · have := abs_le_of_sq_le_sq' (a := s - 1 / 2) (b := 5 / 16) (by linarith) (by norm_num)
        constructor <;> linarith [this.1, this.2]
      · nlinarith [h.1, h.2]
      · have := abs_lt_of_sq_lt_sq' (a := s - 1 / 2) (b := 5 / 16) (by linarith) (by norm_num)
        constructor <;> linarith [this.1, this.2]
      · nlinarith [h.1, h.2]
    · have h5 := pow_le_pow_left₀ (by norm_num) (le_abs_ramp h1) 2
      rw [sq_abs] at h5
      rw [h2, h4]
      refine ⟨⟨fun h => ?_, fun h6 => ?_⟩, iff_of_false (fun h6 => ?_) fun h6 => h ?_⟩
      · have := abs_le_of_sq_le_sq' (a := s - 1 / 2) (b := 1 / 4) (by linarith) (by norm_num)
        constructor <;> linarith [this.1, this.2]
      · have h7 : ramp (1 / 4) s = s :=
          ramp_of_mem (by norm_num) ⟨by linarith [h6.1], by linarith [h6.2]⟩
        rw [h7]
        nlinarith [h6.1, h6.2]
      · have := abs_lt_of_sq_lt_sq' (a := s - 1 / 2) (b := 1 / 4) (by linarith) (by norm_num)
        exact h ⟨by linarith [this.1], by linarith [this.2]⟩
      · exact ⟨h6.1, by linarith [h6.2]⟩

end Points

end FurtherTheorems.TangleMovie
