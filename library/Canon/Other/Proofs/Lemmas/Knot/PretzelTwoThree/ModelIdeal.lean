import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.ModelStrands

/-!
# A simple motion of the strands of the model pretzel knot

The motion of the three strands of the model knot is pushed to one in which the outer point goes
once round the inner two, the middle one `n` times round the inner one and the inner one then
moves outside.

## Main definitions

* `Canon.PretzelTwoThree.idealRadius`, `Canon.PretzelTwoThree.idealAngle`,
  `Canon.PretzelTwoThree.idealMotion`

## Main results

* `Canon.PretzelTwoThree.isIsotopic_idealSystem`: the model knot is isotopic to the link of the
  pushed motion.
-/

noncomputable section

open Real Set Function Filter
open scoped ContDiff Topology

namespace Canon.PretzelTwoThree

/-- A function on one period of length three, continued with the increase `c` in each period. -/
def continued (g : ℝ → ℝ) (c θ : ℝ) : ℝ := g (θ - 3 * ⌊θ / 3⌋) + c * ⌊θ / 3⌋

lemma continued_add_three (g : ℝ → ℝ) (c θ : ℝ) :
    continued g c (θ + 3) = continued g c θ + c := by
  have h : (θ + 3) / 3 = θ / 3 + 1 := by ring
  simp only [continued, h, Int.floor_add_one]
  push_cast
  ring_nf

lemma continued_of_mem (g : ℝ → ℝ) (c : ℝ) {θ : ℝ} (h : θ ∈ Ico (0 : ℝ) 3) :
    continued g c θ = g θ := by
  have : ⌊θ / 3⌋ = 0 := Int.floor_eq_zero_iff.2 ⟨div_nonneg h.1 (by norm_num),
    by rw [div_lt_one (by norm_num)]; exact h.2⟩
  simp [continued, this]

lemma contDiff_continued {g : ℝ → ℝ} {a c : ℝ} (hg : ContDiff ℝ ∞ g) (hl : ∀ x ≤ 0, g x = a)
    (hr : ∀ x, 59 / 20 ≤ x → g x = a + c) : ContDiff ℝ ∞ (continued g c) := by
  refine contDiff_iff_contDiffAt.2 fun θ => ?_
  set k : ℤ := ⌊θ / 3⌋ with hk
  refine ((hg.comp (contDiff_id.sub (contDiff_const (c := 3 * (k : ℝ))))).add
    (contDiff_const (c := c * k))).contDiffAt.congr_of_eventuallyEq ?_
  have h1 : (3 : ℝ) * k ≤ θ := by linarith [Int.floor_le (θ / 3)]
  have h2 : θ < 3 * k + 3 := by linarith [Int.lt_floor_add_one (θ / 3)]
  filter_upwards [Ioo_mem_nhds (show (3 : ℝ) * k - 1 / 40 < θ by linarith) h2] with x hx
  simp only [continued, comp_apply, id_eq]
  rcases le_or_gt (3 * (k : ℝ)) x with h | h
  · rw [show ⌊x / 3⌋ = k from Int.floor_eq_iff.2 ⟨by linarith, by linarith [hx.2]⟩]
  · rw [show ⌊x / 3⌋ = k - 1 from Int.floor_eq_iff.2
      ⟨by push_cast; linarith [hx.1], by push_cast; linarith⟩]
    push_cast
    rw [hr _ (by linarith [hx.1]), hl (x - 3 * k) (by linarith)]
    ring

/-- The angle of the pushed motion on one period, in turns. -/
def idealAngleBase (n : ℤ) (x : ℝ) : ℝ :=
  1 / 2 + step 0 (1 / 10) x / 2 + step (12 / 100) (22 / 100) x +
    n * step (125 / 100) (135 / 100) x - step (240 / 100) (245 / 100) x / 2

/-- The distance from the centre in the pushed motion on one period. -/
def idealRadiusBase (x : ℝ) : ℝ :=
  3 - step (9 / 10) 1 x - step (19 / 10) 2 x + 2 * step (28 / 10) (29 / 10) x

/-- The angle of the pushed motion, in turns. -/
def idealAngle (n : ℤ) (θ : ℝ) : ℝ := continued (idealAngleBase n) (1 + n) θ

/-- The distance from the centre in the pushed motion. -/
def idealRadius (θ : ℝ) : ℝ := continued idealRadiusBase 0 θ

/-- Radii and angles of a motion of three points that keeps them in order of distance while they
turn, and apart by their angles afterwards. -/
structure IsSeparated (n : ℤ) (r a : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ r ∧ ContDiff ℝ ∞ a
  periodic : ∀ θ, r (θ + 3) = r θ ∧ a (θ + 3) = a θ + (1 + n)
  pos : ∀ θ, 0 < r θ
  radius : ∀ θ ∈ Icc (0 : ℝ) 1, r (θ + 1) < r θ
  radius' : ∀ θ ∈ Icc (0 : ℝ) (1 / 2), r (θ + 2) < r (θ + 1)
  angle : ∀ θ ∈ Ico (1 / 2 : ℝ) 1, a θ = 2 ∧ a (θ + 1) = 2 + n ∧
    a (θ + 2) ∈ Icc (n + 3 / 2 : ℝ) (n + 7 / 4)

lemma eq_and_exists_of_polarPoint_eq {r r' a a' : ℝ} (hr : 0 < r) (hr' : 0 < r')
    (h : polarPoint r a = polarPoint r' a') : r = r' ∧ ∃ k : ℤ, a = a' + k := by
  have hsq := congrArg (fun z : ℝ × ℝ => z.1 ^ 2 + z.2 ^ 2) h
  simp only [polarPoint_sq] at hsq
  obtain rfl : r = r' := (sq_eq_sq₀ hr.le hr'.le).1 hsq
  exact ⟨rfl, exists_int_of_cos_sin (mul_left_cancel₀ hr.ne' (congrArg Prod.fst h))
    (mul_left_cancel₀ hr.ne' (congrArg Prod.snd h))⟩

namespace IsSeparated

variable {n : ℤ} {r a r' a' : ℝ → ℝ}

/-- Separated radii and angles give a cyclic motion. -/
theorem isCyclicMotion (h : IsSeparated n r a) :
    IsCyclicMotion fun θ => polarPoint (r θ) (a θ) := by
  have hr := h.smooth.1
  have ha := h.smooth.2
  have hper : Periodic (fun θ => polarPoint (r θ) (a θ)) 3 := fun θ => by
    show polarPoint (r (θ + 3)) (a (θ + 3)) = _
    rw [(h.periodic θ).1, (h.periodic θ).2,
      show (1 : ℝ) + n = ((1 + n : ℤ) : ℝ) by push_cast; ring, polarPoint_add_int]
  refine ⟨by unfold polarPoint; fun_prop, hper, ?_⟩
  -- no two of the three points meet during a unit of time
  have unit : ∀ u ∈ Ico (0 : ℝ) 1,
      polarPoint (r u) (a u) ≠ polarPoint (r (u + 1)) (a (u + 1)) ∧
        polarPoint (r (u + 1)) (a (u + 1)) ≠ polarPoint (r (u + 2)) (a (u + 2)) ∧
        polarPoint (r (u + 2)) (a (u + 2)) ≠ polarPoint (r u) (a u) := fun u hu => by
    have h01 := h.radius u ⟨hu.1, hu.2.le⟩
    refine ⟨fun e => h01.ne' (eq_and_exists_of_polarPoint_eq (h.pos _) (h.pos _) e).1,
      fun e => ?_, fun e => ?_⟩ <;>
      obtain ⟨er, k, ek⟩ := eq_and_exists_of_polarPoint_eq (h.pos _) (h.pos _) e <;>
      rcases le_or_gt u (1 / 2) with hu' | hu'
    · have := h.radius' u ⟨hu.1, hu'⟩
      linarith
    · obtain ⟨e0, e1, e2, e2'⟩ := h.angle u ⟨hu'.le, hu.2⟩
      rw [e1] at ek
      have c₁ : ((0 : ℤ) : ℝ) < k := by push_cast; linarith
      have c₂ : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
      have := Int.cast_lt.1 c₁
      have := Int.cast_lt.1 c₂
      omega
    · have := h.radius' u ⟨hu.1, hu'⟩
      linarith
    · obtain ⟨e0, e1, e2, e2'⟩ := h.angle u ⟨hu'.le, hu.2⟩
      rw [e0] at ek
      have c₁ : ((n - 1 : ℤ) : ℝ) < k := by push_cast; linarith
      have c₂ : (k : ℝ) < ((n : ℤ) : ℝ) := by linarith
      have := Int.cast_lt.1 c₁
      have := Int.cast_lt.1 c₂
      omega
  intro θ hθ
  have hk := Int.fract_add_floor θ
  have hI : Int.fract θ ∈ Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg θ, Int.fract_lt_one θ⟩
  set u := Int.fract θ
  obtain ⟨q, j, hj, hq⟩ : ∃ q j : ℤ, (j = 0 ∨ j = 1 ∨ j = 2) ∧ ⌊θ⌋ = j + 3 * q :=
    ⟨⌊θ⌋ / 3, ⌊θ⌋ % 3, by omega, by omega⟩
  have key : ∀ z : ℝ, polarPoint (r (z + 3 * q)) (a (z + 3 * q)) = polarPoint (r z) (a z) :=
    fun z => by
      have := hper.int_mul q z
      simpa [mul_comm (3 : ℝ)] using this
  rw [show θ = u + j + 3 * q by rw [← hk, hq]; push_cast; ring,
    show u + j + 3 * (q : ℝ) + 1 = u + j + 1 + 3 * q by ring] at hθ
  rw [key, key] at hθ
  obtain ⟨n01, n12, n20⟩ := unit u hI
  rcases hj with rfl | rfl | rfl <;> norm_num at hθ
  · exact n01 hθ
  · rw [show u + 1 + 1 = u + 2 by ring] at hθ; exact n12 hθ
  · rw [show u + 2 + 1 = u + 3 by ring] at hθ
    exact n20 (hθ.trans (hper u))

/-- Separated radii and angles may be mixed. -/
lemma mix (h : IsSeparated n r a) (h' : IsSeparated n r' a') {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    IsSeparated n (fun θ => (1 - s) * r θ + s * r' θ) fun θ => (1 - s) * a θ + s * a' θ := by
  have hs' : 0 ≤ 1 - s := by linarith [hs.2]
  have lt : ∀ {x y x' y' : ℝ}, x < y → x' < y' →
      (1 - s) * x + s * x' < (1 - s) * y + s * y' := fun {x y x' y'} p q => by
    rcases hs.1.eq_or_lt with rfl | h0
    · simpa using p
    · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left p.le hs')
        (mul_lt_mul_of_pos_left q h0)
  refine ⟨⟨?_, ?_⟩, fun θ => ⟨?_, ?_⟩, fun θ => ?_, fun θ hθ => lt (h.radius θ hθ) (h'.radius θ hθ),
    fun θ hθ => lt (h.radius' θ hθ) (h'.radius' θ hθ), fun θ hθ => ?_⟩
  · exact (contDiff_const.mul h.smooth.1).add (contDiff_const.mul h'.smooth.1)
  · exact (contDiff_const.mul h.smooth.2).add (contDiff_const.mul h'.smooth.2)
  · simp only [(h.periodic θ).1, (h'.periodic θ).1]
  · simp only [(h.periodic θ).2, (h'.periodic θ).2]; ring
  · simpa using lt (h.pos θ) (h'.pos θ)
  · obtain ⟨a0, a1, a2, a3⟩ := h.angle θ hθ
    obtain ⟨b0, b1, b2, b3⟩ := h'.angle θ hθ
    refine ⟨by rw [a0, b0]; ring, by rw [a1, b1]; ring, ?_, ?_⟩
    · nlinarith [mul_le_mul_of_nonneg_left a2 hs', mul_le_mul_of_nonneg_left b2 hs.1]
    · nlinarith [mul_le_mul_of_nonneg_left a3 hs', mul_le_mul_of_nonneg_left b3 hs.1]

end IsSeparated

lemma angleShift_nonneg {t : ℝ} (h0 : 0 ≤ t) (h : t ≤ 1 / 2) : 0 ≤ angleShift t := by
  rw [angleShift, ← arctan_zero]
  refine arctan_strictMono.monotone (div_nonneg (mul_nonneg ?_ ?_) (shift_denom_pos t).le)
  · exact sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [pi_pos])
  · exact cos_nonneg_of_mem_Icc ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩

lemma turns_eq_of_mem {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) :
    knotTurns t = shortAngle t - 1 / 4 + t / 2 + angleShift t / (2 * π) := by
  simp [knotTurns, shortExt, Int.floor_eq_zero_iff.2 ⟨h0, h1⟩, Int.fract_eq_self.2 ⟨h0, h1⟩]

lemma abs_angleShift_lt (t : ℝ) : |angleShift t / (2 * π)| < 1 / 4 := by
  rw [abs_div, abs_of_pos two_pi_pos, div_lt_iff₀ two_pi_pos]
  have h := abs_lt.2 ⟨neg_pi_div_two_lt_arctan _, arctan_lt_pi_div_two
    (sin (π * t) * cos (π * t) / (cos (π * t) ^ 2 + 2 * sin (π * t) ^ 2))⟩
  calc _ < π / 2 := h
    _ = _ := by ring

lemma turns_half : knotTurns (1 / 2) = 5 / 2 := by
  rw [turns_eq_of_mem (by norm_num) (by norm_num), angleShift,
    show π * (1 / 2) = π / 2 by ring, cos_pi_div_two, mul_zero, zero_div, arctan_zero]
  simp only [shortAngle, capShare]
  rw [step_of_ge (by norm_num) (by norm_num), step_of_ge (by norm_num) (by norm_num), step,
    show ((1 : ℝ) / 2 - 9 / 20) / (11 / 20 - 9 / 20) = 1 / 2 by norm_num, smoothTransition_half]
  norm_num

lemma turns_bounds : knotTurns (26 / 100) < 1 / 2 ∧ 1 ≤ knotTurns (30 / 100) ∧
    knotTurns (33 / 100) < 3 / 2 ∧ 2 ≤ knotTurns (45 / 100) := by
  have b := fun t => abs_lt.1 (abs_angleShift_lt t)
  have hg : ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 2 → 0 ≤ angleShift t / (2 * π) := fun t p q =>
    div_nonneg (angleShift_nonneg p q) (by positivity)
  have s1 : shortAngle (26 / 100) = 1 / 4 := shortAngle_of_le le_rfl
  have mid : ∀ t : ℝ, 29 / 100 ≤ t → t ≤ 34 / 100 → shortAngle t = 5 / 4 := fun t p q => by
    simp only [shortAngle, capShare]
    rw [step_of_ge (by norm_num) p, step_of_le (by norm_num) q,
      step_of_le (by norm_num) (by linarith)]
    norm_num
  have s4 : shortAngle (45 / 100) = 9 / 4 := by
    simp only [shortAngle, capShare]
    rw [step_of_ge (by norm_num) (by norm_num), step_of_ge (by norm_num) (by norm_num),
      step_of_le (by norm_num) (by norm_num)]
    norm_num
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [turns_eq_of_mem (by norm_num) (by norm_num)]
  · linarith [b (26 / 100)]
  · linarith [mid (30 / 100) (by norm_num) (by norm_num), hg (30 / 100) (by norm_num) (by norm_num)]
  · linarith [mid (33 / 100) (by norm_num) (by norm_num), b (33 / 100)]
  · linarith [hg (45 / 100) (by norm_num) (by norm_num)]

lemma discRadius_lt {θ θ' : ℝ} (h0 : 0 ≤ θ) (h : θ < θ') (h' : θ' ≤ 5 / 2) :
    discRadius θ' < discRadius θ := by
  have t0 : 0 ≤ timeOf θ := le_timeOf (by
    rw [show (0 : ℝ) = ((0 : ℤ) : ℝ) by simp, knotTurns_intCast];
                                          simpa using h0)
  have t1 : timeOf θ' ≤ 1 / 2 := timeOf_le (by rw [turns_half]; exact h')
  have t2 : timeOf θ < timeOf θ' := timeOf_lt (by rwa [knotTurns_timeOf])
  have hs : sin (π * timeOf θ) < sin (π * timeOf θ') := strictMonoOn_sin
    ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩ ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩
    (mul_lt_mul_of_pos_left t2 pi_pos)
  have hs0 : 0 ≤ sin (π * timeOf θ) :=
    sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [pi_pos])
  refine sqrt_lt_sqrt (one_sub_crossSq_pos one_le_sq _).le ?_
  have c := sin_sq_add_cos_sq (π * timeOf θ)
  have c' := sin_sq_add_cos_sq (π * timeOf θ')
  simp only [crossSq]
  nlinarith [mul_self_lt_mul_self hs0 hs]

lemma longExt_of_mem (n : ℤ) {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) :
    longExt n t = longAngle n t := by
  simp [longExt, Int.floor_eq_zero_iff.2 ⟨h0, h1⟩, Int.fract_eq_self.2 ⟨h0, h1⟩]

lemma chordShift_knotRadius_eq {t : ℝ} (h : 26 / 100 ≤ t) (h' : t ≤ 1 / 2) :
    chordShift (knotRadius t) = 1 / 4 := chordShift_of_ge (by
  rw [knotRadius]
  nlinarith [Real.mul_le_sin (by positivity : 0 ≤ π * t)
    (by nlinarith [pi_pos] : π * t ≤ π / 2), show 2 / π * (π * t) = 2 * t by field_simp])

/-- The radii and angles of the model knot are separated. -/
theorem isSeparated_disc (n : ℤ) : IsSeparated n discRadius (discAngle n) := by
  refine ⟨⟨contDiff_discRadius, contDiff_discAngle n⟩, fun θ => ⟨periodic_discRadius θ, by
      rw [discAngle_add_three]; push_cast; ring⟩, discRadius_pos,
    fun θ hθ => discRadius_lt hθ.1 (by linarith) (by linarith [hθ.2]),
    fun θ hθ => discRadius_lt (by linarith [hθ.1]) (by linarith) (by linarith [hθ.2]),
    fun θ hθ => ?_⟩
  obtain ⟨b1, b2, b3, b4⟩ := turns_bounds
  have a1 : 26 / 100 ≤ timeOf θ := le_timeOf (by linarith [hθ.1])
  have a2 : timeOf θ ≤ 30 / 100 := timeOf_le (by linarith [hθ.2])
  have a3 : 33 / 100 ≤ timeOf (θ + 1) := le_timeOf (by linarith [hθ.1])
  have a4 : timeOf (θ + 1) ≤ 45 / 100 := timeOf_le (by linarith [hθ.2])
  have a5 : 1 / 2 ≤ timeOf (θ + 2) := le_timeOf (by rw [turns_half]; linarith [hθ.1])
  have a6 : timeOf (θ + 2) < 1 := timeOf_lt (by
    rw [show (1 : ℝ) = ((1 : ℤ) : ℝ) by simp, knotTurns_intCast]; push_cast; linarith [hθ.2])
  refine ⟨?_, ?_, ?_⟩
  · rw [discAngle, longExt_of_mem n (by linarith) (by linarith)]
    simp only [longAngle, chordShift_knotRadius_eq a1 (by linarith), capShare]
    rw [step_of_le (by norm_num) (by linarith), step_of_ge (by norm_num) (by linarith),
      step_of_le (by norm_num) a2]
    norm_num
  · rw [discAngle, longExt_of_mem n (by linarith) (by linarith)]
    simp only [longAngle, chordShift_knotRadius_eq (by linarith : 26 / 100 ≤ timeOf (θ + 1))
      (by linarith), capShare]
    rw [step_of_le (by norm_num) (by linarith), step_of_ge (by norm_num) (by linarith),
      step_of_ge (by norm_num) a3]
    ring
  · rw [discAngle, longExt_of_mem n (by linarith) a6]
    simp only [longAngle]
    rw [step_of_ge (t := timeOf (θ + 2)) (by norm_num : (22 : ℝ) / 100 < 25 / 100) (by linarith),
      step_of_ge (t := timeOf (θ + 2)) (by norm_num : (30 : ℝ) / 100 < 33 / 100) (by linarith)]
    set t := timeOf (θ + 2)
    have hr : 0 ≤ knotRadius t := mul_nonneg (by norm_num) (sin_nonneg_of_nonneg_of_le_pi
      (by nlinarith [pi_pos]) (mul_le_of_le_one_right pi_pos.le a6.le))
    have hshift : 0 ≤ chordShift (knotRadius t) ∧ chordShift (knotRadius t) ≤ 1 / 4 := by
      rw [chordShift, step_of_le (t := -knotRadius t) (by norm_num) (by linarith), sub_zero]
      exact ⟨div_nonneg (step_nonneg _ _ _) (by norm_num),
        div_le_div_of_nonneg_right (step_le_one _ _ _) (by norm_num)⟩
    have hcap : 1 / 2 ≤ capShare t := by
      have h := monotone_step (show (9 : ℝ) / 20 < 11 / 20 by norm_num) a5
      rwa [step, show ((1 : ℝ) / 2 - 9 / 20) / (11 / 20 - 9 / 20) = 1 / 2 by norm_num,
        smoothTransition_half] at h
    have hcap' : capShare t ≤ 1 := step_le_one _ _ _
    constructor <;> nlinarith [mul_nonneg hshift.1 (show 0 ≤ 2 * capShare t - 1 by linarith),
      mul_le_mul hshift.2 (show 2 * capShare t - 1 ≤ 1 by linarith) (by linarith) (by norm_num)]

lemma idealAngle_eq (n : ℤ) {θ : ℝ} (h : θ ∈ Ico (0 : ℝ) 3) :
    idealAngle n θ = idealAngleBase n θ := continued_of_mem _ _ h

lemma idealRadius_eq {θ : ℝ} (h : θ ∈ Ico (0 : ℝ) 3) : idealRadius θ = idealRadiusBase θ :=
  continued_of_mem _ _ h

/-- The radii and angles of the pushed motion are separated. -/
theorem isSeparated_ideal (n : ℤ) : IsSeparated n idealRadius (idealAngle n) := by
  have hb : ∀ a b : ℝ, ContDiff ℝ ∞ (step a b) := contDiff_step
  refine ⟨⟨contDiff_continued (a := 3) ?_ (fun x hx => ?_) (fun x hx => ?_),
    contDiff_continued (a := 1 / 2) ?_ (fun x hx => ?_) (fun x hx => ?_)⟩,
    fun θ => ⟨by simp [idealRadius, continued_add_three], continued_add_three _ _ θ⟩,
    fun θ => ?_, fun θ hθ => ?_, fun θ hθ => ?_, fun θ hθ => ?_⟩
  · have := hb (9 / 10) 1; have := hb (19 / 10) 2; have := hb (28 / 10) (29 / 10)
    unfold idealRadiusBase; fun_prop
  · simp only [idealRadiusBase]
    rw [step_of_le (by norm_num) (by linarith), step_of_le (by norm_num) (by linarith),
      step_of_le (by norm_num) (by linarith)]
    ring
  · simp only [idealRadiusBase]
    rw [step_of_ge (by norm_num) (by linarith), step_of_ge (by norm_num) (by linarith),
      step_of_ge (by norm_num) (by linarith)]
    ring
  · have := hb 0 (1 / 10); have := hb (12 / 100) (22 / 100)
    have := hb (125 / 100) (135 / 100); have := hb (240 / 100) (245 / 100)
    unfold idealAngleBase; fun_prop
  · simp only [idealAngleBase]
    rw [step_of_le (by norm_num) hx, step_of_le (by norm_num) (by linarith),
      step_of_le (by norm_num) (by linarith), step_of_le (by norm_num) (by linarith)]
    ring
  · simp only [idealAngleBase]
    rw [step_of_ge (by norm_num) (by linarith), step_of_ge (by norm_num) (by linarith),
      step_of_ge (by norm_num) (by linarith), step_of_ge (by norm_num) (by linarith)]
    ring
  · simp only [idealRadius, continued, idealRadiusBase, zero_mul, add_zero]
    linarith [step_le_one (9 / 10) 1 (θ - 3 * ⌊θ / 3⌋), step_le_one (19 / 10) 2 (θ - 3 * ⌊θ / 3⌋),
      step_nonneg (28 / 10) (29 / 10) (θ - 3 * ⌊θ / 3⌋)]
  · rw [idealRadius_eq ⟨by linarith [hθ.1], by linarith [hθ.2]⟩,
      idealRadius_eq ⟨by linarith [hθ.1], by linarith [hθ.2]⟩]
    have e : step (19 / 10) 2 (θ + 1) = step (9 / 10) 1 θ := by
      simp only [step]; congr 1; ring
    simp only [idealRadiusBase, e]
    rw [step_of_le (t := θ) (by norm_num : (19 : ℝ) / 10 < 2) (by linarith [hθ.2]),
      step_of_le (t := θ) (by norm_num : (28 : ℝ) / 10 < 29 / 10) (by linarith [hθ.2]),
      step_of_le (t := θ + 1) (by norm_num : (28 : ℝ) / 10 < 29 / 10) (by linarith [hθ.2]),
      step_of_ge (t := θ + 1) (by norm_num : (9 : ℝ) / 10 < 1) (by linarith [hθ.1])]
    linarith
  · rw [idealRadius_eq ⟨by linarith [hθ.1], by linarith [hθ.2]⟩,
      idealRadius_eq ⟨by linarith [hθ.1], by linarith [hθ.2]⟩]
    simp only [idealRadiusBase]
    rw [step_of_ge (t := θ + 1) (by norm_num : (9 : ℝ) / 10 < 1) (by linarith [hθ.1]),
      step_of_le (t := θ + 1) (by norm_num : (19 : ℝ) / 10 < 2) (by linarith [hθ.2]),
      step_of_le (t := θ + 1) (by norm_num : (28 : ℝ) / 10 < 29 / 10) (by linarith [hθ.2]),
      step_of_ge (t := θ + 2) (by norm_num : (9 : ℝ) / 10 < 1) (by linarith [hθ.1]),
      step_of_ge (t := θ + 2) (by norm_num : (19 : ℝ) / 10 < 2) (by linarith [hθ.1]),
      step_of_le (t := θ + 2) (by norm_num : (28 : ℝ) / 10 < 29 / 10) (by linarith [hθ.2])]
    norm_num
  · obtain ⟨h0, h1⟩ := hθ
    rw [idealAngle_eq n ⟨by linarith, by linarith⟩, idealAngle_eq n ⟨by linarith, by linarith⟩,
      idealAngle_eq n ⟨by linarith, by linarith⟩]
    simp only [idealAngleBase]
    rw [step_of_ge (t := θ) (by norm_num : (0 : ℝ) < 1 / 10) (by linarith),
      step_of_ge (t := θ) (by norm_num : (12 : ℝ) / 100 < 22 / 100) (by linarith),
      step_of_le (t := θ) (by norm_num : (125 : ℝ) / 100 < 135 / 100) (by linarith),
      step_of_le (t := θ) (by norm_num : (240 : ℝ) / 100 < 245 / 100) (by linarith),
      step_of_ge (t := θ + 1) (by norm_num : (0 : ℝ) < 1 / 10) (by linarith),
      step_of_ge (t := θ + 1) (by norm_num : (12 : ℝ) / 100 < 22 / 100) (by linarith),
      step_of_ge (t := θ + 1) (by norm_num : (125 : ℝ) / 100 < 135 / 100) (by linarith),
      step_of_le (t := θ + 1) (by norm_num : (240 : ℝ) / 100 < 245 / 100) (by linarith),
      step_of_ge (t := θ + 2) (by norm_num : (0 : ℝ) < 1 / 10) (by linarith),
      step_of_ge (t := θ + 2) (by norm_num : (12 : ℝ) / 100 < 22 / 100) (by linarith),
      step_of_ge (t := θ + 2) (by norm_num : (125 : ℝ) / 100 < 135 / 100) (by linarith),
      step_of_ge (t := θ + 2) (by norm_num : (240 : ℝ) / 100 < 245 / 100) (by linarith)]
    exact ⟨by norm_num, by ring, ⟨by linarith, by linarith⟩⟩

/-- The pushed motion of the three points. -/
def idealMotion (n : ℤ) (θ : ℝ) : ℝ × ℝ := polarPoint (idealRadius θ) (idealAngle n θ)

lemma isCyclicMotion_idealMotion (n : ℤ) : IsCyclicMotion (idealMotion n) :=
  (isSeparated_ideal n).isCyclicMotion

/-- The model knot is isotopic to the link of the pushed motion. -/
theorem isIsotopic_idealSystem (n : ℤ) : (modelKnot n).1.IsIsotopic
    (cyclicSystem (idealMotion n) (isCyclicMotion_idealMotion n)).toLink := by
  refine (isIsotopic_discSystem n).trans (isIsotopic_cyclicSystem_of_family _ _
    (F := fun s θ => polarPoint ((1 - s) * discRadius θ + s * idealRadius θ)
      ((1 - s) * discAngle n θ + s * idealAngle n θ)) ?_
    (fun s hs => ((isSeparated_disc n).mix (isSeparated_ideal n) hs).isCyclicMotion)
    (fun θ => by simp [discMotion]) (fun θ => by simp [idealMotion]))
  have h1 := (isSeparated_disc n).smooth.1
  have h2 := (isSeparated_disc n).smooth.2
  have h3 := (isSeparated_ideal n).smooth.1
  have h4 := (isSeparated_ideal n).smooth.2
  unfold polarPoint
  fun_prop

/-- The places of the three points at a time of a unit interval. -/
lemma idealMotion_eq (n : ℤ) {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 4 / 10) :
    idealMotion n u = polarPoint 3 (1 / 2 + step 0 (1 / 10) u / 2 +
        step (12 / 100) (22 / 100) u) ∧
      idealMotion n (u + 1) = polarPoint 2 (2 + n * step (25 / 100) (35 / 100) u) ∧
      idealMotion n (u + 2) = (1, 0) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    rw [idealMotion, idealRadius_eq ⟨by linarith, by linarith⟩,
      idealAngle_eq n ⟨by linarith, by linarith⟩] <;>
    simp only [idealRadiusBase, idealAngleBase]
  · rw [step_of_le (t := u) (by norm_num : (9 : ℝ) / 10 < 1) (by linarith),
      step_of_le (t := u) (by norm_num : (19 : ℝ) / 10 < 2) (by linarith),
      step_of_le (t := u) (by norm_num : (28 : ℝ) / 10 < 29 / 10) (by linarith),
      step_of_le (t := u) (by norm_num : (125 : ℝ) / 100 < 135 / 100) (by linarith),
      step_of_le (t := u) (by norm_num : (240 : ℝ) / 100 < 245 / 100) (by linarith)]
    norm_num
  · have e : step (125 / 100) (135 / 100) (u + 1) = step (25 / 100) (35 / 100) u := by
      simp only [step]; congr 1; ring
    rw [e, step_of_ge (t := u + 1) (by norm_num : (9 : ℝ) / 10 < 1) (by linarith),
      step_of_le (t := u + 1) (by norm_num : (19 : ℝ) / 10 < 2) (by linarith),
      step_of_le (t := u + 1) (by norm_num : (28 : ℝ) / 10 < 29 / 10) (by linarith),
      step_of_ge (t := u + 1) (by norm_num : (0 : ℝ) < 1 / 10) (by linarith),
      step_of_ge (t := u + 1) (by norm_num : (12 : ℝ) / 100 < 22 / 100) (by linarith),
      step_of_le (t := u + 1) (by norm_num : (240 : ℝ) / 100 < 245 / 100) (by linarith)]
    norm_num
  · rw [step_of_ge (t := u + 2) (by norm_num : (9 : ℝ) / 10 < 1) (by linarith),
      step_of_ge (t := u + 2) (by norm_num : (19 : ℝ) / 10 < 2) (by linarith),
      step_of_le (t := u + 2) (by norm_num : (28 : ℝ) / 10 < 29 / 10) (by linarith),
      step_of_ge (t := u + 2) (by norm_num : (0 : ℝ) < 1 / 10) (by linarith),
      step_of_ge (t := u + 2) (by norm_num : (12 : ℝ) / 100 < 22 / 100) (by linarith),
      step_of_ge (t := u + 2) (by norm_num : (125 : ℝ) / 100 < 135 / 100) (by linarith),
      step_of_le (t := u + 2) (by norm_num : (240 : ℝ) / 100 < 245 / 100) (by linarith)]
    rw [show (1 : ℝ) / 2 + 1 / 2 + 1 + n * 1 - 0 / 2 = 0 + ((2 + n : ℤ) : ℝ) by push_cast; ring,
      polarPoint_add_int]
    norm_num [polarPoint]

/-- After the turns the three points never stand over one another. -/
lemma idealMotion_late (n : ℤ) {u : ℝ} (h0 : 235 / 1000 ≤ u) (h1 : u ≤ 1)
    (hn : n = 0 ∨ 35 / 100 ≤ u) :
    (idealMotion n (u + 1)).1 < (idealMotion n u).1 ∧
      (idealMotion n (u + 2)).1 < (idealMotion n (u + 1)).1 := by
  have hA : idealMotion n u = (idealRadius u, 0) := by
    rw [idealMotion, idealAngle_eq n ⟨by linarith, by linarith⟩, idealAngleBase,
      step_of_ge (t := u) (by norm_num : (0 : ℝ) < 1 / 10) (by linarith),
      step_of_ge (t := u) (by norm_num : (12 : ℝ) / 100 < 22 / 100) (by linarith),
      step_of_le (t := u) (by norm_num : (125 : ℝ) / 100 < 135 / 100) (by linarith),
      step_of_le (t := u) (by norm_num : (240 : ℝ) / 100 < 245 / 100) (by linarith),
      show (1 : ℝ) / 2 + 1 / 2 + 1 + n * 0 - 0 / 2 = 0 + ((2 : ℤ) : ℝ) by push_cast; ring,
      polarPoint_add_int]
    simp [polarPoint]
  have hB : idealMotion n (u + 1) = (idealRadius (u + 1), 0) := by
    obtain ⟨m, hm⟩ : ∃ m : ℤ, idealAngle n (u + 1) = m := by
      refine ⟨2 + n, ?_⟩
      rw [idealAngle_eq n ⟨by linarith, by linarith⟩, idealAngleBase,
        step_of_ge (t := u + 1) (by norm_num : (0 : ℝ) < 1 / 10) (by linarith),
        step_of_ge (t := u + 1) (by norm_num : (12 : ℝ) / 100 < 22 / 100) (by linarith),
        step_of_le (t := u + 1) (by norm_num : (240 : ℝ) / 100 < 245 / 100) (by linarith)]
      rcases hn with rfl | hn
      · norm_num
      · rw [step_of_ge (by norm_num) (by linarith)]; push_cast; ring
    rw [idealMotion, hm, show (m : ℝ) = 0 + (m : ℝ) by ring, polarPoint_add_int]
    simp [polarPoint]
  refine ⟨?_, ?_⟩
  · rw [hA, hB]
    exact (isSeparated_ideal n).radius u ⟨by linarith, h1⟩
  · rw [hB]
    rcases le_or_gt u (8 / 10) with h | h
    · have hr : idealRadius (u + 2) = 1 := by
        rw [idealRadius_eq ⟨by linarith, by linarith⟩, idealRadiusBase,
          step_of_ge (t := u + 2) (by norm_num : (9 : ℝ) / 10 < 1) (by linarith),
          step_of_ge (t := u + 2) (by norm_num : (19 : ℝ) / 10 < 2) (by linarith),
          step_of_le (t := u + 2) (by norm_num : (28 : ℝ) / 10 < 29 / 10) (by linarith)]
        norm_num
      have hr' : idealRadius (u + 1) = 2 := by
        rw [idealRadius_eq ⟨by linarith, by linarith⟩, idealRadiusBase,
          step_of_ge (t := u + 1) (by norm_num : (9 : ℝ) / 10 < 1) (by linarith),
          step_of_le (t := u + 1) (by norm_num : (19 : ℝ) / 10 < 2) (by linarith),
          step_of_le (t := u + 1) (by norm_num : (28 : ℝ) / 10 < 29 / 10) (by linarith)]
        norm_num
      simp only [idealMotion, polarPoint, hr, hr']
      linarith [cos_le_one (2 * π * idealAngle n (u + 2))]
    · have hC : idealMotion n (u + 2) = (-idealRadius (u + 2), 0) := by
        rcases h1.eq_or_lt with rfl | h1'
        · rw [show (1 : ℝ) + 2 = 0 + 3 by norm_num, (isCyclicMotion_idealMotion n).periodic 0,
            (idealMotion_eq n le_rfl (by norm_num)).1, ((isSeparated_ideal n).periodic 0).1,
            idealRadius_eq ⟨le_rfl, by norm_num⟩]
          simp only [idealRadiusBase]
          rw [step_of_le (by norm_num) le_rfl, step_of_le (by norm_num) (by norm_num),
            step_of_le (by norm_num) (by norm_num), step_of_le (by norm_num) (by norm_num),
            step_of_le (by norm_num) (by norm_num)]
          simp [polarPoint, show 2 * π * 2⁻¹ = π by ring]
        · rw [idealMotion, idealAngle_eq n ⟨by linarith, by linarith⟩, idealAngleBase,
            step_of_ge (t := u + 2) (by norm_num : (0 : ℝ) < 1 / 10) (by linarith),
            step_of_ge (t := u + 2) (by norm_num : (12 : ℝ) / 100 < 22 / 100) (by linarith),
            step_of_ge (t := u + 2) (by norm_num : (125 : ℝ) / 100 < 135 / 100) (by linarith),
            step_of_ge (t := u + 2) (by norm_num : (240 : ℝ) / 100 < 245 / 100) (by linarith),
            show (1 : ℝ) / 2 + 1 / 2 + 1 + n * 1 - 1 / 2 = 1 / 2 + ((1 + n : ℤ) : ℝ) by
              push_cast; ring, polarPoint_add_int]
          simp [polarPoint, show 2 * π * 2⁻¹ = π by ring]
      rw [hC]
      show -idealRadius (u + 2) < idealRadius (u + 1)
      linarith [(isSeparated_ideal n).pos (u + 1), (isSeparated_ideal n).pos (u + 2)]

end Canon.PretzelTwoThree

end
