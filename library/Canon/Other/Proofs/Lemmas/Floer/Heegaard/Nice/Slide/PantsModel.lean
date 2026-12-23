import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.Slide.Hole
import Canon.Other.Proofs.Lemmas.Manifold.HandlebodyModel.Planar
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# The pants of the model loop

The strip `-δ ≤ y ≤ 3` outside the insides of the loops, taken up to integer translations, is
carried onto the disc with two holes: polar coordinates about the first hole turn the first
coordinate into the angle, and the second into the radius, affinely between the breaks.

## Main definitions

* `Canon.Floer.Heegaard.Slide.pants`: the strip;
* `Canon.Floer.Heegaard.Slide.pantsMap`: the map to the disc with holes.

## Main results

* `Canon.Floer.Heegaard.Slide.image_pantsMap`, `Canon.Floer.Heegaard.Slide.pantsMap_eq_iff`: it is
  onto and has the fibres of the translations;
* `Canon.Floer.Heegaard.Slide.pantsMap_mem_spheres_iff`: the three circles.
-/

open Set Filter Function Metric
open scoped Topology Real

noncomputable section

namespace Canon.Floer.Heegaard.Slide

variable {r δ : ℝ}

/-- The strip outside the insides of the loops. -/
def pants (r δ : ℝ) : Set (ℝ × ℝ) := {q | q.2 ∈ Icc (-δ) 3} \ openHole r

/-- One period of the strip. -/
def pantsPeriod (r δ : ℝ) : Set (ℝ × ℝ) := {q | q.1 ∈ Icc (0 : ℝ) 1} ∩ pants r δ

/-- The cosine of the angle of the rays which touch the second hole. -/
def tangentCos : ℝ := 2 * √2 / 3

theorem tangentCos_mem : tangentCos ∈ Ioo (0 : ℝ) 1 := by
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h0 : 0 < √2 := by positivity
  constructor <;> rw [tangentCos]
  · positivity
  · nlinarith

theorem tangentCos_sq : 9 * tangentCos ^ 2 = 8 := by
  rw [tangentCos, div_pow, mul_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  norm_num

/-- The tangent angle. -/
def tangentAngle : ℝ := Real.arccos tangentCos

theorem tangentAngle_mem : tangentAngle ∈ Ioo 0 π := by
  obtain ⟨h0, h1⟩ := tangentCos_mem
  refine ⟨Real.arccos_pos.2 h1, lt_of_le_of_ne (Real.arccos_le_pi _) fun h => ?_⟩
  have := Real.arccos_eq_pi.1 h
  linarith

theorem tangentCos_lt_cos_iff {t : ℝ} (ht : |t| ≤ π) :
    (tangentCos < Real.cos t ↔ |t| < tangentAngle) ∧
      (tangentCos ≤ Real.cos t ↔ |t| ≤ tangentAngle) := by
  have h : Real.cos tangentAngle = tangentCos :=
    Real.cos_arccos (by linarith [tangentCos_mem.1]) tangentCos_mem.2.le
  rw [← Real.cos_abs t, ← h]
  exact ⟨Real.strictAntiOn_cos.lt_iff_gt ⟨tangentAngle_mem.1.le, tangentAngle_mem.2.le⟩
      ⟨abs_nonneg t, ht⟩,
    Real.strictAntiOn_cos.le_iff_ge ⟨tangentAngle_mem.1.le, tangentAngle_mem.2.le⟩
      ⟨abs_nonneg t, ht⟩⟩

/-- The angle over a first coordinate. -/
def turn (r x : ℝ) : ℝ :=
  max (-amplitude r) (min (amplitude r) (x - 1 / 2)) * (tangentAngle / amplitude r) +
    (x - 1 / 2 - max (-amplitude r) (min (amplitude r) (x - 1 / 2))) *
      ((π - tangentAngle) / (1 / 2 - amplitude r))

theorem continuous_turn : Continuous (turn r) := by unfold turn; fun_prop

theorem turn_strictMono (hr : 0 < r) (hr' : r ≤ 1 / 8) : StrictMono (turn r) := by
  intro x y hxy
  have ha := amplitude_pos hr'
  obtain ⟨h0, h1⟩ := tangentAngle_mem
  have hc : 0 < (π - tangentAngle) / (1 / 2 - amplitude r) :=
    div_pos (by linarith) (by rw [amplitude]; linarith)
  have hk : 0 < tangentAngle / amplitude r := div_pos h0 ha
  set c := fun z : ℝ => max (-amplitude r) (min (amplitude r) (z - 1 / 2)) with hcdef
  have hmono : c x ≤ c y := max_le_max le_rfl (min_le_min le_rfl (by linarith))
  have hlip : c y - c x ≤ y - x := by
    refine (le_abs_self _).trans ((abs_max_sub_max_le_max _ _ _ _).trans ?_)
    rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
    refine (abs_min_sub_min_le_max _ _ _ _).trans (le_of_eq ?_)
    rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
    rw [show y - 1 / 2 - (x - 1 / 2) = y - x by ring, abs_of_pos (sub_pos.2 hxy)]
  rcases hmono.eq_or_lt with he | hlt
  · simp only [turn]
    simp only [hcdef] at he
    rw [he]
    nlinarith
  · simp only [turn]
    simp only [hcdef] at hlt hlip
    nlinarith

theorem turn_zero (hr : 0 < r) (hr' : r ≤ 1 / 8) : turn r 0 = -π := by
  have ha := amplitude_pos hr'
  have hlt : amplitude r < 1 / 2 := by rw [amplitude]; linarith
  have h1 : 1 / 2 - amplitude r ≠ 0 := by linarith
  rw [turn, min_eq_right (by linarith), max_eq_left (by linarith),
    show (0 - 1 / 2 - -amplitude r : ℝ) = -(1 / 2 - amplitude r) by ring, neg_mul, neg_mul,
    mul_div_cancel₀ _ ha.ne', mul_div_cancel₀ _ h1]
  ring

theorem turn_one (hr : 0 < r) (hr' : r ≤ 1 / 8) : turn r 1 = π := by
  have ha := amplitude_pos hr'
  have hlt : amplitude r < 1 / 2 := by rw [amplitude]; linarith
  have h1 : 1 / 2 - amplitude r ≠ 0 := by linarith
  rw [turn, min_eq_left (by linarith), max_eq_right (by linarith),
    show (1 - 1 / 2 - amplitude r : ℝ) = 1 / 2 - amplitude r by ring,
    mul_div_cancel₀ _ ha.ne', mul_div_cancel₀ _ h1]
  ring

theorem abs_turn_le (hr : 0 < r) (hr' : r ≤ 1 / 8) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |turn r x| ≤ π := by
  have h := (turn_strictMono hr hr').monotone
  exact abs_le.2 ⟨(turn_zero hr hr').symm.trans_le (h hx.1), (h hx.2).trans_eq (turn_one hr hr')⟩

theorem abs_turn_lt_iff (hr : 0 < r) (hr' : r ≤ 1 / 8) {x : ℝ} :
    (|turn r x| < tangentAngle ↔ x ∈ Ioo (r / 4) (1 - r / 4)) ∧
      (|turn r x| ≤ tangentAngle ↔ x ∈ Icc (r / 4) (1 - r / 4)) := by
  have ha := amplitude_pos hr'
  have h := turn_strictMono hr hr'
  have e : ∀ z : ℝ, |z - 1 / 2| ≤ amplitude r →
      turn r z = (z - 1 / 2) * (tangentAngle / amplitude r) := fun z hz => by
    rw [turn, min_eq_right (abs_le.1 hz).2, max_eq_right (abs_le.1 hz).1]
    ring
  have e0 : turn r (r / 4) = -tangentAngle := by
    rw [e _ (by rw [show r / 4 - 1 / 2 = -amplitude r by rw [amplitude]; ring, abs_neg,
      abs_of_pos ha]), show r / 4 - 1 / 2 = -amplitude r by rw [amplitude]; ring, neg_mul,
      mul_div_cancel₀ _ ha.ne']
  have e1 : turn r (1 - r / 4) = tangentAngle := by
    rw [e _ (by rw [show 1 - r / 4 - 1 / 2 = amplitude r by rw [amplitude]; ring,
      abs_of_pos ha]), show 1 - r / 4 - 1 / 2 = amplitude r by rw [amplitude]; ring,
      mul_div_cancel₀ _ ha.ne']
  rw [abs_lt, abs_le, ← e0, ← e1, h.lt_iff_lt, h.lt_iff_lt, h.le_iff_le, h.le_iff_le]
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- The cosine, raised to the cosine of the tangent angle. -/
def clipCos (c : ℝ) : ℝ := max tangentCos c

/-- Where a ray from the first hole enters the second hole. -/
def innerRadius (c : ℝ) : ℝ := 3 * clipCos c - √(9 * clipCos c ^ 2 - 8)

/-- Where a ray from the first hole leaves the second hole. -/
def outerRadius (c : ℝ) : ℝ := 3 * clipCos c + √(9 * clipCos c ^ 2 - 8)

/-- Where a ray from the first hole leaves the disc. -/
def rimRadius (c : ℝ) : ℝ := -3 * c + √(9 * c ^ 2 + 55)

theorem radii_le {c : ℝ} (hc : c ≤ 1) :
    1 < innerRadius c ∧ innerRadius c ≤ outerRadius c ∧ outerRadius c < rimRadius c := by
  have h1 : clipCos c ≤ 1 := max_le tangentCos_mem.2.le hc
  have h0 : tangentCos ≤ clipCos c := le_max_left _ _
  have h8 : 0 ≤ 9 * clipCos c ^ 2 - 8 := by nlinarith [tangentCos_mem.1, tangentCos_sq]
  have hs := Real.sqrt_nonneg (9 * clipCos c ^ 2 - 8)
  have hsq := Real.sq_sqrt h8
  have h55 := Real.sq_sqrt (show (0 : ℝ) ≤ 9 * c ^ 2 + 55 by positivity)
  have h55' := Real.sqrt_nonneg (9 * c ^ 2 + 55)
  have hd := tangentCos_mem.1
  have hsq2 : 2 / 3 < clipCos c := by nlinarith [tangentCos_sq]
  have h4 : √(9 * clipCos c ^ 2 - 8) ≤ 4 - 3 * clipCos c :=
    Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  have h5 : 5 + 3 * c ≤ √(9 * c ^ 2 + 55) := Real.le_sqrt_of_sq_le (by nlinarith)
  refine ⟨?_, ?_, ?_⟩ <;> simp only [innerRadius, outerRadius, rimRadius] <;> nlinarith

theorem innerRadius_lt_iff {c : ℝ} : innerRadius c < outerRadius c ↔ tangentCos < c := by
  constructor
  · intro h
    by_contra! hc
    have e : clipCos c = tangentCos := max_eq_left hc
    simp [innerRadius, outerRadius, e, tangentCos_sq] at h
  · intro h
    have e : clipCos c = c := max_eq_right h.le
    have hp : 0 < √(9 * c ^ 2 - 8) :=
      Real.sqrt_pos.2 (by nlinarith [tangentCos_mem.1, tangentCos_sq])
    simp only [innerRadius, outerRadius, e]
    linarith

/-- Outside the radii of the second hole a point is outside that hole. -/
theorem one_le_hole_iff {c ρ : ℝ} (hρ : 0 ≤ ρ) (hc : |c| ≤ 1) :
    1 ≤ ρ ^ 2 - 6 * ρ * c + 9 ↔ ρ ≤ innerRadius c ∨ outerRadius c ≤ ρ := by
  by_cases h : tangentCos < c
  · have e : clipCos c = c := max_eq_right h.le
    have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 9 * c ^ 2 - 8 by
      nlinarith [tangentCos_mem.1, tangentCos_sq])
    have hs' := Real.sqrt_nonneg (9 * c ^ 2 - 8)
    simp only [innerRadius, outerRadius, e]
    constructor
    · intro hle
      by_contra! hh
      nlinarith
    · rintro (hh | hh) <;> nlinarith
  · have hl : innerRadius c = outerRadius c :=
      le_antisymm (radii_le (abs_le.1 hc).2).2.1 (not_lt.1 fun hh => h (innerRadius_lt_iff.1 hh))
    refine iff_of_true ?_ (hl ▸ le_total _ _)
    have hc' := not_lt.1 h
    nlinarith [sq_nonneg (ρ - 3 * tangentCos), tangentCos_sq,
      mul_le_mul_of_nonneg_left hc' (by linarith : 0 ≤ 6 * ρ)]

/-- A ray meets the rim of the second hole at the two radii. -/
theorem hole_eq_iff {c ρ : ℝ} (hρ : 0 < ρ) :
    ρ ^ 2 - 6 * ρ * c + 9 = 1 ↔
      tangentCos ≤ c ∧ (ρ = innerRadius c ∨ ρ = outerRadius c) := by
  constructor
  · intro h
    have hc : tangentCos ≤ c := by
      by_contra! hc
      nlinarith [sq_nonneg (ρ - 3 * tangentCos), tangentCos_sq,
        mul_lt_mul_of_pos_left hc (by linarith : 0 < 6 * ρ)]
    refine ⟨hc, ?_⟩
    have e : clipCos c = c := max_eq_right hc
    have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 9 * c ^ 2 - 8 by
      nlinarith [tangentCos_mem.1, tangentCos_sq])
    simp only [innerRadius, outerRadius, e]
    have hp : (ρ - (3 * c - √(9 * c ^ 2 - 8))) * (ρ - (3 * c + √(9 * c ^ 2 - 8))) = 0 := by
      linear_combination h - hs
    exact (mul_eq_zero.1 hp).imp sub_eq_zero.1 sub_eq_zero.1
  · rintro ⟨hc, h⟩
    have e : clipCos c = c := max_eq_right hc
    have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 9 * c ^ 2 - 8 by
      nlinarith [tangentCos_mem.1, tangentCos_sq])
    simp only [innerRadius, outerRadius, e] at h
    rcases h with rfl | rfl <;> linear_combination hs

theorem le_rim_iff {c ρ : ℝ} (hρ : 0 ≤ ρ) (hc : |c| ≤ 1) :
    ρ ^ 2 + 6 * ρ * c + 9 ≤ 64 ↔ ρ ≤ rimRadius c := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 9 * c ^ 2 + 55 by positivity)
  have hs' := Real.sqrt_nonneg (9 * c ^ 2 + 55)
  obtain ⟨h1, h2⟩ := abs_le.1 hc
  have hpos : 0 < ρ + 3 * c + √(9 * c ^ 2 + 55) := by
    nlinarith [Real.le_sqrt_of_sq_le (show (-3 * c + 1) ^ 2 ≤ 9 * c ^ 2 + 55 by nlinarith)]
  simp only [rimRadius]
  constructor <;> intro h
  · by_contra! hlt
    nlinarith [mul_pos (sub_pos.2 hlt) hpos]
  · nlinarith [mul_nonneg (sub_nonneg.2 h) hpos.le]

theorem rim_eq_iff {c ρ : ℝ} (hρ : 0 ≤ ρ) (hc : |c| ≤ 1) :
    ρ ^ 2 + 6 * ρ * c + 9 = 64 ↔ ρ = rimRadius c := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 9 * c ^ 2 + 55 by positivity)
  obtain ⟨h1, h2⟩ := abs_le.1 hc
  have hpos : 0 < ρ + 3 * c + √(9 * c ^ 2 + 55) := by
    nlinarith [Real.le_sqrt_of_sq_le (show (-3 * c + 1) ^ 2 ≤ 9 * c ^ 2 + 55 by nlinarith)]
  simp only [rimRadius]
  constructor <;> intro h
  · have hp : (ρ - (-3 * c + √(9 * c ^ 2 + 55))) * (ρ + 3 * c + √(9 * c ^ 2 + 55)) = 0 := by
      linear_combination h - hs
    exact sub_eq_zero.1 ((mul_eq_zero.1 hp).resolve_right hpos.ne')
  · subst h
    linear_combination hs

/-- The radius over a point of the strip. -/
def radius (r δ : ℝ) (q : ℝ × ℝ) : ℝ :=
  if q.2 ≤ loopLow r q.1 then
    1 + (q.2 + δ) / (loopLow r q.1 + δ) * (innerRadius (Real.cos (turn r q.1)) - 1)
  else
    outerRadius (Real.cos (turn r q.1)) + (q.2 - loopHigh r q.1) / (3 - loopHigh r q.1) *
      (rimRadius (Real.cos (turn r q.1)) - outerRadius (Real.cos (turn r q.1)))

/-- The map of the strip onto the disc with two holes. -/
def pantsMap (r δ : ℝ) (q : ℝ × ℝ) : ℂ :=
  3 + ⟨radius r δ q * Real.cos (turn r q.1), radius r δ q * Real.sin (turn r q.1)⟩

theorem loopLow_lt_iff_cos (hr : 0 < r) (hr' : r ≤ 1 / 8) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    loopLow r x < loopHigh r x ↔ innerRadius (Real.cos (turn r x)) <
      outerRadius (Real.cos (turn r x)) := by
  rw [innerRadius_lt_iff, (tangentCos_lt_cos_iff (abs_turn_le hr hr' hx)).1,
    (abs_turn_lt_iff hr hr').1,
    loopLow_lt_loopHigh_iff hr hr']
  rcases hx.2.lt_or_eq with h | rfl
  · rw [Int.fract_eq_self.2 ⟨hx.1, h⟩]
  · rw [Int.fract_one]
    exact iff_of_false (fun h => by linarith [h.1]) fun h => by linarith [h.2]

/-- On each of the two parts of the strip the radius is affine in the height, between its ends. -/
theorem radius_facts (hr : 0 < r) (hr' : r ≤ 1 / 8) (hδ : 0 < δ) {q : ℝ × ℝ}
    (hq : q ∈ pantsPeriod r δ) :
    (q.2 ≤ loopLow r q.1 ∧ radius r δ q ∈ Icc 1 (innerRadius (Real.cos (turn r q.1))) ∧
      q.2 + δ = (radius r δ q - 1) / (innerRadius (Real.cos (turn r q.1)) - 1) *
        (loopLow r q.1 + δ)) ∨
    (loopHigh r q.1 ≤ q.2 ∧ radius r δ q ∈ Icc (outerRadius (Real.cos (turn r q.1)))
        (rimRadius (Real.cos (turn r q.1))) ∧
      q.2 - loopHigh r q.1 = (radius r δ q - outerRadius (Real.cos (turn r q.1))) /
        (rimRadius (Real.cos (turn r q.1)) - outerRadius (Real.cos (turn r q.1))) *
          (3 - loopHigh r q.1)) := by
  obtain ⟨hx, ⟨hy0, hy1⟩, hh⟩ := hq
  obtain ⟨h1, h2, h3⟩ := radii_le (Real.cos_le_one (turn r q.1))
  obtain ⟨hl0, -⟩ := loopLow_mem_Icc hr q.1
  obtain ⟨-, hh1⟩ := loopHigh_mem_Icc hr q.1
  by_cases h : q.2 ≤ loopLow r q.1
  · refine Or.inl ⟨h, ?_, ?_⟩
    · rw [radius, if_pos h]
      constructor
      · exact le_add_of_nonneg_right
          (mul_nonneg (div_nonneg (by linarith) (by linarith)) (by linarith))
      · have : (q.2 + δ) / (loopLow r q.1 + δ) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
        nlinarith
    · rw [radius, if_pos h, add_sub_cancel_left, mul_div_assoc, div_self (by linarith), mul_one,
        div_mul_cancel₀]
      linarith
  · have hhy : loopHigh r q.1 ≤ q.2 := not_lt.1 fun h' => hh ⟨not_le.1 h, h'⟩
    refine Or.inr ⟨hhy, ?_, ?_⟩
    · rw [radius, if_neg h]
      have h0 : 0 ≤ (q.2 - loopHigh r q.1) / (3 - loopHigh r q.1) :=
        div_nonneg (by linarith) (by linarith)
      have : (q.2 - loopHigh r q.1) / (3 - loopHigh r q.1) ≤ 1 :=
        (div_le_one (by linarith)).2 (by linarith)
      constructor <;> nlinarith
    · rw [radius, if_neg h, add_sub_cancel_left, mul_div_assoc, div_self (by linarith), mul_one,
        div_mul_cancel₀]
      linarith

theorem continuousOn_radius (hr : 0 < r) (hr' : r ≤ 1 / 8) (hδ : 0 < δ) :
    ContinuousOn (radius r δ) (pantsPeriod r δ) := by
  have hl : Continuous fun q : ℝ × ℝ => loopLow r q.1 :=
    (continuous_loopLow hr').comp continuous_fst
  have hh : Continuous fun q : ℝ × ℝ => loopHigh r q.1 :=
    (continuous_loopHigh hr').comp continuous_fst
  have hc : Continuous fun q : ℝ × ℝ => Real.cos (turn r q.1) :=
    Real.continuous_cos.comp (continuous_turn.comp continuous_fst)
  have hK : pantsPeriod r δ ⊆ {q | q.1 ∈ Icc (0 : ℝ) 1 ∧ q.2 ≤ loopLow r q.1} ∪
      {q | q.1 ∈ Icc (0 : ℝ) 1 ∧ loopHigh r q.1 ≤ q.2} := fun q hq => by
    rcases radius_facts hr hr' hδ hq with h | h
    exacts [Or.inl ⟨hq.1, h.1⟩, Or.inr ⟨hq.1, h.1⟩]
  refine ContinuousOn.mono (ContinuousOn.union_of_isClosed ?_ ?_
    ((isClosed_Icc.preimage continuous_fst).inter (isClosed_le continuous_snd hl))
    ((isClosed_Icc.preimage continuous_fst).inter (isClosed_le hh continuous_snd))) hK
  · refine ContinuousOn.congr (f := fun q : ℝ × ℝ =>
      1 + (q.2 + δ) / (loopLow r q.1 + δ) * (innerRadius (Real.cos (turn r q.1)) - 1)) ?_
      fun q hq => if_pos hq.2
    refine Continuous.continuousOn (continuous_const.add (((continuous_snd.add continuous_const).div
      (hl.add continuous_const) fun q => show loopLow r q.1 + δ ≠ 0 by
        linarith [(loopLow_mem_Icc hr q.1).1]).mul ?_))
    unfold innerRadius clipCos
    fun_prop
  · refine ContinuousOn.congr (f := fun q : ℝ × ℝ => outerRadius (Real.cos (turn r q.1)) +
      (q.2 - loopHigh r q.1) / (3 - loopHigh r q.1) *
        (rimRadius (Real.cos (turn r q.1)) - outerRadius (Real.cos (turn r q.1)))) ?_ fun q hq => ?_
    · refine Continuous.continuousOn (Continuous.add ?_ (((continuous_snd.sub hh).div
        (continuous_const.sub hh) fun q => show (3 : ℝ) - loopHigh r q.1 ≠ 0 by
          linarith [(loopHigh_mem_Icc hr q.1).2]).mul ?_)) <;>
      · simp only [outerRadius, rimRadius, clipCos]
        fun_prop
    · rw [radius]
      split_ifs with h
      · have he : loopLow r q.1 = loopHigh r q.1 := le_antisymm (by
          linarith [(loopLow_mem_Icc hr q.1).2, (loopHigh_mem_Icc hr q.1).1]) (hq.2.trans h)
        have hio : innerRadius (Real.cos (turn r q.1)) = outerRadius (Real.cos (turn r q.1)) :=
          le_antisymm (radii_le (Real.cos_le_one _)).2.1
            (not_lt.1 fun h' => he.not_lt ((loopLow_lt_iff_cos hr hr' hq.1).2 h'))
        have hy : q.2 = loopLow r q.1 := le_antisymm h (he.trans_le hq.2)
        show _ = outerRadius _ + _
        rw [← he, ← hy, hio, div_self (by linarith [(loopLow_mem_Icc hr q.1).1]), sub_self,
          zero_div]
        ring
      · rfl

theorem continuousOn_pantsMap (hr : 0 < r) (hr' : r ≤ 1 / 8) (hδ : 0 < δ) :
    ContinuousOn (pantsMap r δ) (pantsPeriod r δ) := by
  have ht : Continuous fun q : ℝ × ℝ => turn r q.1 := continuous_turn.comp continuous_fst
  have h := continuousOn_radius hr hr' hδ
  exact continuousOn_const.add (Complex.equivRealProdCLM.symm.continuous.comp_continuousOn
    ((h.mul (Real.continuous_cos.comp ht).continuousOn).prodMk
      (h.mul (Real.continuous_sin.comp ht).continuousOn)))

theorem isCompact_pantsPeriod (hr' : r ≤ 1 / 8) : IsCompact (pantsPeriod r δ) := by
  refine (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset ?_
    (fun q hq => (⟨hq.1, hq.2.1⟩ : q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-δ) 3))
  refine (isClosed_Icc.preimage continuous_fst).inter
    ((isClosed_Icc.preimage continuous_snd).inter ?_)
  exact ((isOpen_lt ((continuous_loopLow hr').comp continuous_fst) continuous_snd).inter
    (isOpen_lt continuous_snd ((continuous_loopHigh hr').comp continuous_fst))).isClosed_compl

/-- The coordinates of the map. -/
theorem pantsMap_re_im (r δ : ℝ) (q : ℝ × ℝ) :
    (pantsMap r δ q).re = 3 + radius r δ q * Real.cos (turn r q.1) ∧
      (pantsMap r δ q).im = radius r δ q * Real.sin (turn r q.1) := by
  simp [pantsMap]

/-- The map is onto the disc with two holes. -/
theorem image_pantsMap (hr : 0 < r) (hr' : r ≤ 1 / 8) (hδ : 0 < δ) :
    pantsMap r δ '' pantsPeriod r δ = discWithHoles 2 := by
  have hcore : ∀ z : ℂ, ∀ ρ t : ℝ, z.re = 3 + ρ * Real.cos t → z.im = ρ * Real.sin t → 0 ≤ ρ →
      (z ∈ discWithHoles 2 ↔ 1 ≤ ρ ∧ ρ ≤ rimRadius (Real.cos t) ∧
        (ρ ≤ innerRadius (Real.cos t) ∨ outerRadius (Real.cos t) ≤ ρ)) := by
    intro z ρ t hre him hρ
    have hc := Real.abs_cos_le_one t
    have hsc : (ρ * Real.cos t) ^ 2 + (ρ * Real.sin t) ^ 2 = ρ ^ 2 := by
      linear_combination ρ ^ 2 * Real.sin_sq_add_cos_sq t
    rw [HandlebodyModel.mem_discWithHoles_iff, ← le_rim_iff hρ hc, ← one_le_hole_iff hρ hc,
      Fin.forall_fin_two]
    simp only [HandlebodyModel.radius, HandlebodyModel.centre, Fin.val_zero, Fin.val_one, hre, him]
    push_cast
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨?_, by nlinarith, by nlinarith⟩
      nlinarith
    · rintro ⟨h1, h2, h3⟩
      refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
  ext z
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨h1, h2, h3⟩ := radii_le (Real.cos_le_one (turn r q.1))
    obtain ⟨hre, him⟩ := pantsMap_re_im r δ q
    rcases radius_facts hr hr' hδ hq with ⟨-, ⟨ha, hb⟩, -⟩ | ⟨-, ⟨ha, hb⟩, -⟩
    · exact (hcore _ _ _ hre him (by linarith)).2 ⟨ha, by linarith, Or.inl hb⟩
    · exact (hcore _ _ _ hre him (by linarith)).2 ⟨by linarith, hb, Or.inr ha⟩
  · intro hz
    set ρ := ‖z - 3‖ with hρ
    have hre : z.re = 3 + ρ * Real.cos (Complex.arg (z - 3)) := by
      rw [Complex.norm_mul_cos_arg]; simp
    have him : z.im = ρ * Real.sin (Complex.arg (z - 3)) := by
      rw [Complex.norm_mul_sin_arg]; simp
    obtain ⟨x, hx, hxt⟩ := intermediate_value_Icc zero_le_one
      (continuous_turn (r := r)).continuousOn
      (show Complex.arg (z - 3) ∈ Icc (turn r 0) (turn r 1) by
        rw [turn_zero hr hr', turn_one hr hr']
        exact ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩)
    rw [← hxt] at hre him
    obtain ⟨hρ1, hρ2, hρ3⟩ := (hcore z ρ (turn r x) hre him (norm_nonneg _)).1 hz
    obtain ⟨h1, h2, h3⟩ := radii_le (Real.cos_le_one (turn r x))
    obtain ⟨hl0, hl1⟩ := loopLow_mem_Icc hr x
    obtain ⟨hh0, hh1⟩ := loopHigh_mem_Icc hr x
    suffices ∃ y, (x, y) ∈ pantsPeriod r δ ∧ radius r δ (x, y) = ρ by
      obtain ⟨y, hy, he⟩ := this
      refine ⟨(x, y), hy, Complex.ext ?_ ?_⟩ <;> simp [pantsMap, he, hre, him]
    by_cases h : ρ ≤ innerRadius (Real.cos (turn r x))
    · refine ⟨(ρ - 1) / (innerRadius (Real.cos (turn r x)) - 1) * (loopLow r x + δ) - δ, ?_, ?_⟩
      · have h0 : 0 ≤ (ρ - 1) / (innerRadius (Real.cos (turn r x)) - 1) :=
          div_nonneg (by linarith) (by linarith)
        have h4 : (ρ - 1) / (innerRadius (Real.cos (turn r x)) - 1) ≤ 1 :=
          (div_le_one (by linarith)).2 (by linarith)
        refine ⟨hx, ⟨by show -δ ≤ _ - δ; nlinarith, by show _ - δ ≤ 3; nlinarith⟩, fun h' => ?_⟩
        have := h'.1
        simp only at this
        nlinarith
      · have h4 : (ρ - 1) / (innerRadius (Real.cos (turn r x)) - 1) * (loopLow r x + δ) - δ ≤
            loopLow r x := by
          have : (ρ - 1) / (innerRadius (Real.cos (turn r x)) - 1) ≤ 1 :=
            (div_le_one (by linarith)).2 (by linarith)
          nlinarith
        rw [radius, if_pos h4, sub_add_cancel, mul_div_assoc, div_self (by linarith), mul_one,
          div_mul_cancel₀ _ (by linarith)]
        ring
    · have ho : outerRadius (Real.cos (turn r x)) ≤ ρ := hρ3.resolve_left h
      have h0 : 0 ≤ (ρ - outerRadius (Real.cos (turn r x))) /
          (rimRadius (Real.cos (turn r x)) - outerRadius (Real.cos (turn r x))) :=
        div_nonneg (by linarith) (by linarith)
      have h4 : (ρ - outerRadius (Real.cos (turn r x))) /
          (rimRadius (Real.cos (turn r x)) - outerRadius (Real.cos (turn r x))) ≤ 1 :=
        (div_le_one (by linarith)).2 (by linarith)
      set u := (ρ - outerRadius (Real.cos (turn r x))) /
          (rimRadius (Real.cos (turn r x)) - outerRadius (Real.cos (turn r x))) with hu
      refine ⟨loopHigh r x + u * (3 - loopHigh r x), ?_, ?_⟩
      · refine ⟨hx, ⟨by show -δ ≤ loopHigh r x + _; nlinarith,
          by show loopHigh r x + _ ≤ 3; nlinarith⟩, fun h' => ?_⟩
        have := h'.2
        simp only at this
        nlinarith
      · have hn : ¬loopHigh r x + u * (3 - loopHigh r x) ≤ loopLow r x := fun hle => by
          have he : loopLow r x = loopHigh r x := le_antisymm (by linarith) (by nlinarith)
          refine h (le_of_eq ?_)
          have hu0 : u = 0 := by nlinarith
          rw [hu, div_eq_zero_iff, sub_eq_zero, sub_eq_zero] at hu0
          rcases hu0 with hu0 | hu0
          · rw [hu0]
            exact le_antisymm (not_lt.1 fun h' => he.not_lt ((loopLow_lt_iff_cos hr hr' hx).2 h'))
              h2
          · linarith
        rw [radius, if_neg hn, add_sub_cancel_left, mul_div_assoc, div_self (by linarith), mul_one,
          hu, div_mul_cancel₀ _ (by linarith)]
        ring

/-- The map identifies exactly the integer translates. -/
theorem pantsMap_eq_iff (hr : 0 < r) (hr' : r ≤ 1 / 8) (hδ : 0 < δ) {p q : ℝ × ℝ}
    (hp : p ∈ pantsPeriod r δ) (hq : q ∈ pantsPeriod r δ) :
    pantsMap r δ p = pantsMap r δ q ↔ p.2 = q.2 ∧ ∃ n : ℤ, q.1 = p.1 + n := by
  have hend : ∀ y, radius r δ (0, y) = radius r δ (1, y) ∧
      pantsMap r δ (0, y) = pantsMap r δ (1, y) := fun y => by
    have e : radius r δ (0, y) = radius r δ (1, y) := by
      simp [radius, loopLow, loopHigh, turn_zero hr hr', turn_one hr hr']
    exact ⟨e, by simp [pantsMap, e, turn_zero hr hr', turn_one hr hr']⟩
  have hcases : ∀ (n : ℤ), q.1 = p.1 + n →
      q.1 = p.1 ∨ (p.1 = 0 ∧ q.1 = 1) ∨ (p.1 = 1 ∧ q.1 = 0) := fun n hn => by
    rcases lt_trichotomy n 0 with h | rfl | h
    · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
      exact Or.inr (Or.inr ⟨by linarith [hp.1.2, hq.1.1], by linarith [hp.1.2, hq.1.1]⟩)
    · exact Or.inl (by simpa using hn)
    · have : (1 : ℝ) ≤ n := by exact_mod_cast h
      exact Or.inr (Or.inl ⟨by linarith [hp.1.1, hq.1.2], by linarith [hp.1.1, hq.1.2]⟩)
  constructor
  · intro he
    have hp0 := Real.abs_cos_le_one (turn r p.1)
    have hρ : radius r δ p = radius r δ q ∧ Real.cos (turn r p.1) = Real.cos (turn r q.1) ∧
        Real.sin (turn r p.1) = Real.sin (turn r q.1) := by
      have h1 := congrArg Complex.re he
      have h2 := congrArg Complex.im he
      rw [(pantsMap_re_im r δ p).1, (pantsMap_re_im r δ q).1, add_right_inj] at h1
      rw [(pantsMap_re_im r δ p).2, (pantsMap_re_im r δ q).2] at h2
      have pos : ∀ {z}, z ∈ pantsPeriod r δ → 1 ≤ radius r δ z := fun {z} hz => by
        have := radii_le (Real.cos_le_one (turn r z.1))
        rcases radius_facts hr hr' hδ hz with ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> linarith [h.1]
      have hsq : radius r δ p ^ 2 = radius r δ q ^ 2 := by
        linear_combination (radius r δ p * Real.cos (turn r p.1) +
          radius r δ q * Real.cos (turn r q.1)) * h1 +
          (radius r δ p * Real.sin (turn r p.1) + radius r δ q * Real.sin (turn r q.1)) * h2 -
          radius r δ p ^ 2 * Real.sin_sq_add_cos_sq (turn r p.1) +
          radius r δ q ^ 2 * Real.sin_sq_add_cos_sq (turn r q.1)
      have hr0 : radius r δ p = radius r δ q :=
        (sq_eq_sq₀ (by linarith [pos hp]) (by linarith [pos hq])).1 hsq
      have hne : radius r δ q ≠ 0 := by linarith [pos hq]
      rw [hr0] at h1 h2
      exact ⟨hr0, mul_left_cancel₀ hne h1, mul_left_cancel₀ hne h2⟩
    obtain ⟨n, hn⟩ : ∃ n : ℤ, q.1 = p.1 + n := by
      have ha : (turn r p.1 : Real.Angle) = turn r q.1 := Real.Angle.cos_sin_inj hρ.2.1 hρ.2.2
      obtain ⟨l, hl⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 ha
      obtain ⟨a, b⟩ := abs_le.1 (abs_turn_le hr hr' hp.1)
      obtain ⟨c, d⟩ := abs_le.1 (abs_turn_le hr hr' hq.1)
      have hpi := Real.pi_pos
      have hm := (turn_strictMono hr hr').injective
      rcases lt_trichotomy l 0 with h | rfl | h
      · have hl' : (l : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
        refine ⟨1, ?_⟩
        rw [hm (show turn r p.1 = turn r 0 by rw [turn_zero hr hr']; nlinarith),
          hm (show turn r q.1 = turn r 1 by rw [turn_one hr hr']; nlinarith)]
        simp
      · exact ⟨0, by rw [hm
            (show turn r q.1 = turn r p.1 by simp only [Int.cast_zero, mul_zero] at hl; linarith)]
                     simp⟩
      · have hl' : (1 : ℝ) ≤ l := by exact_mod_cast h
        refine ⟨-1, ?_⟩
        rw [hm (show turn r p.1 = turn r 1 by rw [turn_one hr hr']; nlinarith),
          hm (show turn r q.1 = turn r 0 by rw [turn_zero hr hr']; nlinarith)]
        simp
    refine ⟨?_, n, hn⟩
    obtain ⟨q', hq', hq1, hq2, hqr⟩ : ∃ q' ∈ pantsPeriod r δ,
        q'.1 = p.1 ∧ q'.2 = q.2 ∧ radius r δ q' = radius r δ p := by
      rcases hcases n hn with h | ⟨h0, h1⟩ | ⟨h0, h1⟩
      · exact ⟨q, hq, h, rfl, hρ.1.symm⟩
      · refine ⟨(0, q.2), ⟨by simp, hq.2.1, fun hh => hq.2.2 ?_⟩, h0.symm, rfl, ?_⟩
        · simpa [openHole, loopLow, loopHigh, h1] using hh
        · rw [(hend q.2).1, hρ.1]
          exact congrArg _ (Prod.ext h1.symm rfl)
      · refine ⟨(1, q.2), ⟨by simp, hq.2.1, fun hh => hq.2.2 ?_⟩, h0.symm, rfl, ?_⟩
        · simpa [openHole, loopLow, loopHigh, h1] using hh
        · rw [← (hend q.2).1, hρ.1]
          exact congrArg _ (Prod.ext h1.symm rfl)
    have fp := radius_facts hr hr' hδ hp
    have fq := radius_facts hr hr' hδ hq'
    rw [hqr, hq1, hq2] at fq
    obtain ⟨-, h2, h3⟩ := radii_le (Real.cos_le_one (turn r p.1))
    have hmeet : ∀ {ρ}, ρ ≤ innerRadius (Real.cos (turn r p.1)) →
        outerRadius (Real.cos (turn r p.1)) ≤ ρ → ρ = innerRadius (Real.cos (turn r p.1)) ∧
        ρ = outerRadius (Real.cos (turn r p.1)) ∧ loopLow r p.1 = loopHigh r p.1 := fun h h' =>
      ⟨by linarith, by linarith, le_antisymm
        (by linarith [(loopLow_mem_Icc hr p.1).2, (loopHigh_mem_Icc hr p.1).1])
        (not_lt.1 fun hh => absurd ((loopLow_lt_iff_cos hr hr' hp.1).1 hh) (by linarith))⟩
    have d1 := (radii_le (Real.cos_le_one (turn r p.1))).1
    rcases fp with ⟨-, g1, e1⟩ | ⟨-, g1, e1⟩ <;> rcases fq with ⟨-, g2, e2⟩ | ⟨-, g2, e2⟩
    · linarith
    · obtain ⟨m1, m2, m3⟩ := hmeet g1.2 g2.1
      rw [m1, div_self (by linarith), one_mul] at e1
      rw [m2, sub_self, zero_div, zero_mul] at e2
      linarith
    · obtain ⟨m1, m2, m3⟩ := hmeet g2.2 g1.1
      rw [m1, div_self (by linarith), one_mul] at e2
      rw [m2, sub_self, zero_div, zero_mul] at e1
      linarith
    · linarith
  · rintro ⟨hy, n, hn⟩
    rcases hcases n hn with h | ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact congrArg _ (Prod.ext h.symm hy)
    · rw [show p = (0, q.2) from Prod.ext h0 hy, show q = (1, q.2) from Prod.ext h1 rfl]
      exact (hend _).2
    · rw [show p = (1, q.2) from Prod.ext h0 hy, show q = (0, q.2) from Prod.ext h1 rfl]
      exact (hend _).2.symm

/-- The three circles of the disc with holes in the coordinates of the strip. -/
theorem pantsMap_mem_spheres_iff (hr : 0 < r) (hr' : r ≤ 1 / 8) (hδ : 0 < δ) {q : ℝ × ℝ}
    (hq : q ∈ pantsPeriod r δ) :
    (pantsMap r δ q ∈ sphere (3 : ℂ) 1 ↔ q.2 = -δ) ∧
      (pantsMap r δ q ∈ sphere (6 : ℂ) 1 ↔ q.1 ∈ Icc (r / 4) (1 - r / 4) ∧
        (q.2 = loopHigh r q.1 ∨ q.2 = loopLow r q.1)) ∧
      (pantsMap r δ q ∈ sphere (0 : ℂ) 8 ↔ q.2 = 3) := by
  set c := Real.cos (turn r q.1) with hc
  set ρ := radius r δ q with hρ
  have hcl := Real.abs_cos_le_one (turn r q.1)
  obtain ⟨d1, d2, d3⟩ := radii_le (Real.cos_le_one (turn r q.1))
  obtain ⟨hl0, hl1⟩ := loopLow_mem_Icc hr q.1
  obtain ⟨hh0, hh1⟩ := loopHigh_mem_Icc hr q.1
  have hfacts := radius_facts hr hr' hδ hq
  rw [← hc, ← hρ] at hfacts
  obtain ⟨hre, him⟩ := pantsMap_re_im r δ q
  have hn : ∀ (a : ℝ) (R : ℝ), 0 ≤ R → (pantsMap r δ q ∈ sphere (a : ℂ) R ↔
      (3 - a) ^ 2 + 2 * (3 - a) * ρ * c + ρ ^ 2 = R ^ 2) := fun a R hR => by
    rw [mem_sphere, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) hR, Complex.sq_norm,
      Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, hre, him,
      ← hc, ← hρ, sub_zero]
    constructor <;> intro h
    · linear_combination h - ρ ^ 2 * Real.sin_sq_add_cos_sq (turn r q.1)
    · linear_combination h + ρ ^ 2 * Real.sin_sq_add_cos_sq (turn r q.1)
  have hρ0 : 0 < ρ := by
    rcases hfacts with ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> linarith [h.1]
  refine ⟨?_, ?_, ?_⟩
  · rw [show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_num, hn 3 1 zero_le_one, sub_self]
    rcases hfacts with ⟨-, h, e⟩ | ⟨hy, h, e⟩
    · constructor
      · intro h'
        have h1 : ρ = 1 := by nlinarith [h.1]
        rw [h1, sub_self, zero_div, zero_mul] at e
        linarith
      · intro h'
        have h1 : (ρ - 1) / (innerRadius c - 1) * (loopLow r q.1 + δ) = 0 := by linarith
        rcases mul_eq_zero.1 h1 with h2 | h2
        · rw [show ρ = 1 by
            rcases div_eq_zero_iff.1 h2 with h3 | h3 <;> linarith [d1]]
          norm_num
        · linarith
    · exact iff_of_false (fun h' => by nlinarith [h.1]) fun h' => by linarith
  · rw [show (6 : ℂ) = ((6 : ℝ) : ℂ) by norm_num, hn 6 1 zero_le_one,
      show (3 - 6 : ℝ) ^ 2 + 2 * (3 - 6) * ρ * c + ρ ^ 2 = ρ ^ 2 - 6 * ρ * c + 9 by ring,
      one_pow, hole_eq_iff hρ0, hc, (tangentCos_lt_cos_iff (abs_turn_le hr hr' hq.1)).2,
      (abs_turn_lt_iff hr hr').2, ← hc]
    refine and_congr_right fun _ => ?_
    rcases hfacts with ⟨hy, h, e⟩ | ⟨hy, h, e⟩
    · constructor
      · intro h'
        have h1 : ρ = innerRadius c := h'.elim id fun h'' => le_antisymm h.2 (h''.symm ▸ d2)
        rw [h1, div_self (by linarith), one_mul] at e
        exact Or.inr (by linarith)
      · intro h'
        have h1 : q.2 = loopLow r q.1 := h'.elim (fun h'' => le_antisymm hy (by linarith)) id
        have h2 : (ρ - 1) / (innerRadius c - 1) = 1 :=
          mul_right_cancel₀ (b := loopLow r q.1 + δ) (by linarith) (by linarith)
        rw [div_eq_one_iff_eq (by linarith)] at h2
        exact Or.inl (by linarith)
    · constructor
      · intro h'
        have h1 : ρ = outerRadius c := h'.elim (fun h'' => le_antisymm (h''.symm ▸ d2) h.1) id
        rw [h1, sub_self, zero_div, zero_mul] at e
        exact Or.inl (by linarith)
      · intro h'
        have h1 : q.2 = loopHigh r q.1 := h'.elim id fun h'' => le_antisymm (by linarith) hy
        rw [h1, sub_self, eq_comm, mul_eq_zero] at e
        rcases e with e | e
        · rcases div_eq_zero_iff.1 e with h3 | h3
          · exact Or.inr (by linarith)
          · linarith
        · linarith
  · rw [show (0 : ℂ) = ((0 : ℝ) : ℂ) by norm_num, hn 0 8 (by norm_num),
      show (3 - 0 : ℝ) ^ 2 + 2 * (3 - 0) * ρ * c + ρ ^ 2 = ρ ^ 2 + 6 * ρ * c + 9 by ring,
      show (8 : ℝ) ^ 2 = 64 by norm_num, rim_eq_iff hρ0.le hcl]
    rcases hfacts with ⟨hy, h, e⟩ | ⟨hy, h, e⟩
    · exact iff_of_false (fun h' => by linarith [h.2]) fun h' => by linarith
    · constructor
      · intro h1
        rw [h1, div_self (by linarith), one_mul] at e
        linarith
      · intro h'
        have h2 : (ρ - outerRadius c) / (rimRadius c - outerRadius c) = 1 :=
          mul_right_cancel₀ (b := 3 - loopHigh r q.1) (by linarith) (by rw [one_mul, ← e, h'])
        rwa [div_eq_one_iff_eq (by linarith), sub_left_inj] at h2

end Canon.Floer.Heegaard.Slide

end
