/-
Ends of sides and sectors at the corners of the polygons of a presentation.
-/
import Canon.Lemmas.NormalSurfaces.Surface.SideChart
import Canon.Lemmas.Surface.PolygonSurface.Fold

/-!
# Corners of polygons

An end of a side, a side with a Boolean that says whether it is the second end, has a corner of the
disc, the centre, and runs away from it at an angular speed.  The sector at a corner is swept by
the chords between the two points at equal time on the two sides at the corner, and the chords at
different times are disjoint.

## Main definitions

* `NormalSurfaces.endPoint`, `NormalSurfaces.cornerSwap`, `NormalSurfaces.glueEnd`: ends, the other
  end at the corner, the end across a side glued inside a set of polygons.
* `NormalSurfaces.JoinedCorners`: ends with one image are joined by these two steps.
* `NormalSurfaces.capPoint`: the point of a chord.
-/

open Set Metric Topology Surface Complex
open scoped Real ComplexConjugate

namespace NormalSurfaces

variable {X : Type} [TopologicalSpace X] {ι : Type} (P : PolygonPresentation X ι)

/-- The point at time `r` from an end of a side. -/
noncomputable def endPoint (e : P.Side × Bool) (r : ℝ) : X :=
  P.point e.1 (turnParam e.2 r)

/-- The corner of the disc at an end of a side. -/
noncomputable def endCentre (e : P.Side × Bool) : ℂ :=
  rim (P.sides e.1.1) (e.1.2 + turnParam e.2 0)

/-- The angular speed away from an end of a side. -/
noncomputable def endSpeed (e : P.Side × Bool) : ℝ :=
  (if e.2 then -1 else 1) * (2 * π / P.sides e.1.1)

/-- The side before a side in its polygon. -/
noncomputable def prevSide [Fintype ι] : P.Side → P.Side :=
  (Equiv.ofBijective P.next ⟨P.next_injective, P.next_surjective⟩).symm

/-- The other end at the corner of an end. -/
noncomputable def cornerSwap [Fintype ι] (e : P.Side × Bool) : P.Side × Bool :=
  if e.2 then (P.next e.1, false) else (prevSide P e.1, true)

open scoped Classical in
/-- The end glued to an end when the partner side is in `κ`. -/
noncomputable def glueEnd (κ : Set ι) (e : P.Side × Bool) : P.Side × Bool :=
  if (P.partner e.1).1 ∈ κ then (P.partner e.1, xor e.2 (P.flipped e.1)) else e

/-- Ends of the polygons in `κ` with one image are joined by corners and sides glued in `κ`. -/
def JoinedCorners [Fintype ι] (κ : Set ι) : Prop :=
  ∀ e e' : P.Side × Bool, e.1.1 ∈ κ → e'.1.1 ∈ κ → endPoint P e 0 = endPoint P e' 0 →
    Relation.ReflTransGen (fun c d => d = cornerSwap P c ∨ d = glueEnd P κ c) e e'

/-- The point at the fraction `θ` of the chord at time `r` in the sector at an end. -/
noncomputable def capPoint (e : P.Side × Bool) (r θ : ℝ) : ℂ :=
  endCentre P e *
    ((Real.cos (endSpeed P e * r) : ℂ) + ((1 - 2 * θ) * Real.sin (endSpeed P e * r) : ℝ) * I)

variable {P}

/-- The centre has norm one. -/
theorem norm_endCentre (e : P.Side × Bool) : ‖endCentre P e‖ = 1 :=
  norm_rim _ _

/-- The speed is not zero. -/
theorem endSpeed_ne_zero (e : P.Side × Bool) : endSpeed P e ≠ 0 := by
  have h : (0 : ℝ) < 2 * π / P.sides e.1.1 :=
    div_pos Real.two_pi_pos (by exact_mod_cast (sides_ne_zero P _).bot_lt)
  cases hb : e.2 <;> simp [endSpeed, hb, h.ne']

/-- The chord starts on the side. -/
theorem capPoint_zero (e : P.Side × Bool) (r : ℝ) :
    capPoint P e r 0 = rim (P.sides e.1.1) (e.1.2 + turnParam e.2 r) := by
  have h : turnParam e.2 r = turnParam e.2 0 + (if e.2 then -1 else 1) * r := by
    cases e.2 <;> simp [turnParam, sub_eq_add_neg]
  rw [h, ← add_assoc, rim_add, capPoint, endCentre]
  congr 1
  rw [rim, Circle.coe_exp, exp_mul_I, ← ofReal_cos, ← ofReal_sin, endSpeed,
    show 2 * π * ((if e.2 then -1 else 1) * r) / (P.sides e.1.1 : ℝ) =
      (if e.2 then -1 else 1) * (2 * π / P.sides e.1.1) * r by ring]
  push_cast
  ring

/-- The image of a point of the side. -/
theorem map_capPoint_zero (e : P.Side × Bool) (r : ℝ) :
    P.map e.1.1 (capPoint P e r 0) = endPoint P e r := by
  rw [capPoint_zero]
  rfl

/-- At time zero every chord is the corner. -/
theorem capPoint_time_zero (e : P.Side × Bool) (θ : ℝ) : capPoint P e 0 θ = endCentre P e := by
  simp [capPoint]

/-- The chords are continuous. -/
theorem continuous_capPoint (e : P.Side × Bool) :
    Continuous fun p : ℝ × ℝ => capPoint P e p.1 p.2 := by
  unfold capPoint
  fun_prop

/-- The norm of a point of a chord. -/
theorem normSq_capPoint (e : P.Side × Bool) (r θ : ℝ) :
    ‖capPoint P e r θ‖ ^ 2 = Real.cos (endSpeed P e * r) ^ 2 +
      ((1 - 2 * θ) * Real.sin (endSpeed P e * r)) ^ 2 := by
  rw [capPoint, norm_mul, norm_endCentre, one_mul, Complex.sq_norm, normSq_add_mul_I]

/-- The chords lie in the disc. -/
theorem capPoint_mem_closedBall (e : P.Side × Bool) (r : ℝ) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    capPoint P e r θ ∈ closedBall (0 : ℂ) 1 := by
  have h : (1 - 2 * θ) ^ 2 ≤ 1 := by nlinarith [hθ.1, hθ.2]
  have := Real.sin_sq_add_cos_sq (endSpeed P e * r)
  rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg _), normSq_capPoint, mul_pow]
  nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg (Real.sin (endSpeed P e * r)))]

/-- An inner point of a chord is inside the disc. -/
theorem capPoint_mem_ball (e : P.Side × Bool) {r θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hr : 0 < |endSpeed P e| * r) (hr' : |endSpeed P e| * r < π / 2) :
    capPoint P e r θ ∈ ball (0 : ℂ) 1 := by
  have h : (1 - 2 * θ) ^ 2 < 1 := by nlinarith [hθ.1, hθ.2]
  have hsin : 0 < Real.sin (endSpeed P e * r) ^ 2 := by
    have h1 : 0 < Real.sin (|endSpeed P e| * r) :=
      Real.sin_pos_of_pos_of_lt_pi hr (by linarith [Real.pi_pos])
    rcases abs_choice (endSpeed P e) with h2 | h2 <;> rw [h2] at h1
    · positivity
    · rw [neg_mul, Real.sin_neg] at h1
      nlinarith
  have := Real.sin_sq_add_cos_sq (endSpeed P e * r)
  rw [mem_ball_zero_iff, ← sq_lt_one_iff₀ (norm_nonneg _), normSq_capPoint, mul_pow]
  nlinarith [mul_lt_mul_of_pos_right h hsin]

/-- A point of a chord is near the corner. -/
theorem norm_capPoint_sub_le (e : P.Side × Bool) {r θ : ℝ} (hr : 0 ≤ r) (hθ : θ ∈ Icc (0 : ℝ) 1) :
    ‖capPoint P e r θ - endCentre P e‖ ≤ |endSpeed P e| * r := by
  set x := endSpeed P e * r with hx
  have h : (1 - 2 * θ) ^ 2 ≤ 1 := by nlinarith [hθ.1, hθ.2]
  rw [show capPoint P e r θ - endCentre P e = endCentre P e *
      (((Real.cos x - 1 : ℝ) : ℂ) + ((1 - 2 * θ) * Real.sin x : ℝ) * I) by
    simp only [capPoint, hx]; push_cast; ring, norm_mul, norm_endCentre, one_mul]
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (abs_nonneg _) hr)).1 ?_
  rw [Complex.sq_norm, normSq_add_mul_I,
    show (|endSpeed P e| * r) ^ 2 = x ^ 2 by rw [mul_pow, sq_abs, ← mul_pow]]
  have := Real.one_sub_sq_div_two_le_cos (x := x)
  have := Real.sin_sq_add_cos_sq x
  nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg (Real.sin x))]

/-- The cosine of a chord. -/
theorem re_capPoint (e : P.Side × Bool) (r θ : ℝ) :
    (capPoint P e r θ * conj (endCentre P e)).re = Real.cos (|endSpeed P e| * r) := by
  rw [capPoint, mul_comm (endCentre P e), mul_assoc, mul_conj, ← Complex.sq_norm, norm_endCentre]
  rcases abs_choice (endSpeed P e) with h | h <;>
    simp only [h, neg_mul, Real.cos_neg, mul_re, add_re, add_im, ofReal_re, ofReal_im, I_re, I_im,
      mul_im, one_pow, mul_zero, mul_one, sub_zero, add_zero, zero_add]

/-- The chords at one corner are disjoint, and each is run through once. -/
theorem capPoint_inj (e : P.Side × Bool) {r r' θ θ' : ℝ} (hr : 0 ≤ r) (hr' : 0 ≤ r')
    (hb : |endSpeed P e| * r ≤ π / 2) (hb' : |endSpeed P e| * r' ≤ π / 2)
    (h : capPoint P e r θ = capPoint P e r' θ') : r = r' ∧ (0 < r → θ = θ') := by
  have hs : 0 < |endSpeed P e| := abs_pos.2 (endSpeed_ne_zero e)
  have hc := congrArg (fun w => (w * conj (endCentre P e)).re) h
  simp only [re_capPoint] at hc
  have := Real.injOn_cos ⟨by positivity, by linarith [Real.pi_pos]⟩
    ⟨by positivity, by linarith [Real.pi_pos]⟩ hc
  obtain rfl := mul_left_cancel₀ hs.ne' this
  refine ⟨rfl, fun hr0 => ?_⟩
  have h0 : endCentre P e ≠ 0 := norm_ne_zero_iff.1 (by rw [norm_endCentre]; norm_num)
  have h2 := congrArg Complex.im (mul_left_cancel₀ h0 h)
  simp only [add_im, ofReal_im, mul_im, I_re, I_im, ofReal_re, mul_zero, mul_one, zero_add,
    add_zero] at h2
  have hsin : Real.sin (endSpeed P e * r) ≠ 0 := by
    have h1 : 0 < Real.sin (|endSpeed P e| * r) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos hs hr0) (by linarith [Real.pi_pos])
    rcases abs_choice (endSpeed P e) with h3 | h3 <;> rw [h3] at h1
    · exact h1.ne'
    · rw [neg_mul, Real.sin_neg] at h1
      linarith
  have := mul_right_cancel₀ hsin h2
  linarith

/-- The cap cut off by a chord is swept by the chords before it. -/
theorem exists_capPoint_eq (e : P.Side × Bool) {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) 1) {ρ : ℝ}
    (hρ : 0 < ρ) (hρ' : |endSpeed P e| * ρ ≤ π / 2)
    (h : Real.cos (|endSpeed P e| * ρ) < (w * conj (endCentre P e)).re) :
    ∃ r ∈ Ico (0 : ℝ) ρ, ∃ θ ∈ Icc (0 : ℝ) 1, capPoint P e r θ = w := by
  have hs : 0 < |endSpeed P e| := abs_pos.2 (endSpeed_ne_zero e)
  set v := w * conj (endCentre P e) with hv
  have hn : ‖v‖ ≤ 1 := by
    rw [hv, norm_mul, Complex.norm_conj, norm_endCentre, mul_one]
    exact mem_closedBall_zero_iff.1 hw
  have hsq : v.re ^ 2 + v.im ^ 2 ≤ 1 := by
    have := pow_le_one₀ (n := 2) (norm_nonneg v) hn
    rwa [Complex.sq_norm, normSq_apply, ← pow_two, ← pow_two] at this
  have hre1 : v.re ≤ 1 := by nlinarith [sq_nonneg v.im]
  have hre0 : 0 ≤ v.re := le_trans (Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [Real.pi_pos, mul_pos hs hρ], hρ'⟩) h.le
  set r := Real.arccos v.re / |endSpeed P e| with hr
  have hx : |endSpeed P e| * r = Real.arccos v.re := by rw [hr]; field_simp
  have hcos : Real.cos (endSpeed P e * r) = v.re := by
    have h1 : Real.cos (|endSpeed P e| * r) = v.re := by
      rw [hx, Real.cos_arccos (by linarith) hre1]
    rcases abs_choice (endSpeed P e) with h2 | h2 <;> simpa [h2] using h1
  have hrρ : r < ρ := by
    rw [hr, div_lt_iff₀' hs]
    by_contra hle
    have h2 := Real.strictAntiOn_cos.antitoneOn ⟨by positivity, by linarith [Real.pi_pos]⟩
      ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩ (not_lt.1 hle)
    rw [Real.cos_arccos (by linarith) hre1] at h2
    linarith
  set S := Real.sin (endSpeed P e * r) with hS
  have hvS : v.im ^ 2 ≤ S ^ 2 := by
    have := Real.sin_sq_add_cos_sq (endSpeed P e * r)
    rw [hcos] at this
    nlinarith
  obtain ⟨θ, hθ, hθv⟩ : ∃ θ ∈ Icc (0 : ℝ) 1, (1 - 2 * θ) * S = v.im := by
    rcases eq_or_ne S 0 with h0 | h0
    · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      rw [h0] at hvS
      rw [h0, mul_zero]
      nlinarith
    · have hq : (v.im / S) ^ 2 ≤ 1 := by
        rw [div_pow, div_le_one (by positivity)]
        exact hvS
      have hq' := abs_le.1 ((sq_le_one_iff_abs_le_one _).1 hq)
      refine ⟨(1 - v.im / S) / 2, ⟨by linarith [hq'.2], by linarith [hq'.1]⟩, ?_⟩
      field_simp
      ring
  refine ⟨r, ⟨div_nonneg (Real.arccos_nonneg _) hs.le, hrρ⟩, θ, hθ, ?_⟩
  rw [capPoint, hcos, ← hS, hθv, re_add_im, hv, ← mul_assoc, mul_comm (endCentre P e),
    mul_assoc, mul_conj, ← Complex.sq_norm, norm_endCentre]
  simp

variable [Fintype ι]

/-- A side follows the one before it. -/
theorem next_prevSide (s : P.Side) : P.next (prevSide P s) = s :=
  (Equiv.ofBijective P.next ⟨P.next_injective, P.next_surjective⟩).apply_symm_apply s

/-- The side before the next is the side. -/
theorem prevSide_next (s : P.Side) : prevSide P (P.next s) = s :=
  P.next_injective (next_prevSide _)

/-- The polygon of the side before is the same. -/
theorem fst_prevSide (s : P.Side) : (prevSide P s).1 = s.1 :=
  (congrArg Sigma.fst (next_prevSide s) :)

/-- The other end at a corner is in the same polygon. -/
theorem fst_cornerSwap (e : P.Side × Bool) : (cornerSwap P e).1.1 = e.1.1 := by
  obtain ⟨s, _ | _⟩ := e
  · exact fst_prevSide s
  · rfl

/-- Swapping twice. -/
theorem cornerSwap_cornerSwap (e : P.Side × Bool) : cornerSwap P (cornerSwap P e) = e := by
  obtain ⟨s, _ | _⟩ := e <;> simp [cornerSwap, next_prevSide, prevSide_next]

/-- The other end is another one. -/
theorem cornerSwap_ne (e : P.Side × Bool) : cornerSwap P e ≠ e := by
  obtain ⟨s, _ | _⟩ := e <;> simp [cornerSwap]

omit [Fintype ι] in
/-- The corner of a side and that of the next one. -/
theorem endCentre_next (s : P.Side) : endCentre P (P.next s, false) = endCentre P (s, true) := by
  simp only [endCentre, PolygonPresentation.next, turnParam, Bool.false_eq_true, if_false, if_true,
    sub_zero]
  rw [rim_mod_add (sides_ne_zero P _), add_zero, Nat.cast_add, Nat.cast_one]

/-- The two ends at a corner have one centre. -/
theorem endCentre_cornerSwap (e : P.Side × Bool) :
    endCentre P (cornerSwap P e) = endCentre P e := by
  obtain ⟨s, _ | _⟩ := e
  · simp only [cornerSwap, Bool.false_eq_true, if_false]
    conv_rhs => rw [← next_prevSide s]
    exact (endCentre_next _).symm
  · exact endCentre_next s

/-- The two ends at a corner run away in opposite directions. -/
theorem endSpeed_cornerSwap (e : P.Side × Bool) :
    endSpeed P (cornerSwap P e) = -endSpeed P e := by
  obtain ⟨s, _ | _⟩ := e
  · simp [cornerSwap, endSpeed, fst_prevSide]
  · simp [cornerSwap, endSpeed]
    rfl

/-- A chord seen from its other end. -/
theorem capPoint_cornerSwap (e : P.Side × Bool) (r θ : ℝ) :
    capPoint P (cornerSwap P e) r θ = capPoint P e r (1 - θ) := by
  simp only [capPoint, endCentre_cornerSwap, endSpeed_cornerSwap, neg_mul, Real.cos_neg,
    Real.sin_neg]
  push_cast
  ring

omit [Fintype ι] in
/-- The image of a corner is that of its centre. -/
theorem endPoint_zero (e : P.Side × Bool) : endPoint P e 0 = P.map e.1.1 (endCentre P e) :=
  rfl

/-- The two ends at a corner have one image. -/
theorem endPoint_cornerSwap (e : P.Side × Bool) :
    endPoint P (cornerSwap P e) 0 = endPoint P e 0 := by
  rw [endPoint_zero, endPoint_zero, fst_cornerSwap, endCentre_cornerSwap]

/-- Ends in one polygon with one centre are at one corner. -/
theorem eq_or_eq_cornerSwap {e e' : P.Side × Bool} (hi : e'.1.1 = e.1.1)
    (hc : endCentre P e' = endCentre P e) : e' = e ∨ e' = cornerSwap P e := by
  have key : ∀ e : P.Side × Bool, ∃ s : P.Side, s.1 = e.1.1 ∧
      endCentre P (s, false) = endCentre P e ∧ (e = (s, false) ∨ e = cornerSwap P (s, false)) := by
    rintro ⟨s, _ | _⟩
    · exact ⟨s, rfl, rfl, Or.inl rfl⟩
    · refine ⟨P.next s, rfl, endCentre_next s, Or.inr ?_⟩
      simp [cornerSwap, prevSide_next]
  obtain ⟨s, hs, hsc, hse⟩ := key e
  obtain ⟨s', hs', hsc', hse'⟩ := key e'
  have hss : s' = s := by
    obtain ⟨i, k⟩ := s
    obtain ⟨i', k'⟩ := s'
    obtain rfl : i' = i := hs'.trans (hi.trans hs.symm)
    have h := hsc'.trans (hc.trans hsc.symm)
    simp only [endCentre, turnParam, Bool.false_eq_true, if_false, add_zero] at h
    obtain ⟨m, hm⟩ := (rim_eq_rim_iff (sides_ne_zero P _)).1 h
    have hk : ((k' : ℕ) : ℤ) = (k : ℕ) + m * P.sides i' := by exact_mod_cast hm
    have hm0 : m = 0 := by
      rcases lt_trichotomy m 0 with h0 | h0 | h0
      · nlinarith [k.2, k'.2]
      · exact h0
      · nlinarith [k.2, k'.2]
    rw [hm0, zero_mul, add_zero, Int.ofNat_inj] at hk
    rw [Fin.ext hk]
  subst hss
  rcases hse with rfl | rfl <;> rcases hse' with rfl | rfl <;> simp [cornerSwap_cornerSwap]

omit [Fintype ι] in
/-- The end across a glued side. -/
theorem glueEnd_of_mem {κ : Set ι} {e : P.Side × Bool} (h : (P.partner e.1).1 ∈ κ) :
    glueEnd P κ e = (P.partner e.1, xor e.2 (P.flipped e.1)) := by
  rw [glueEnd, if_pos h]

omit [Fintype ι] in
/-- Gluing keeps the set of polygons. -/
theorem fst_glueEnd_mem {κ : Set ι} {e : P.Side × Bool} (he : e.1.1 ∈ κ) :
    (glueEnd P κ e).1.1 ∈ κ := by
  unfold glueEnd
  split_ifs with h
  · exact h
  · exact he

omit [Fintype ι] in
/-- Gluing twice. -/
theorem glueEnd_glueEnd {κ : Set ι} {e : P.Side × Bool} (he : e.1.1 ∈ κ) :
    glueEnd P κ (glueEnd P κ e) = e := by
  by_cases h : (P.partner e.1).1 ∈ κ
  · rw [glueEnd_of_mem h, glueEnd_of_mem (by simpa [P.partner_partner] using he)]
    simp [P.partner_partner, P.flipped_partner]
  · simp [glueEnd, h]

omit [Fintype ι] in
/-- Glued ends run along one arc. -/
theorem endPoint_glueEnd (κ : Set ι) (e : P.Side × Bool) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    endPoint P (glueEnd P κ e) r = endPoint P e r := by
  by_cases h : (P.partner e.1).1 ∈ κ
  · rw [glueEnd_of_mem h]
    simp only [endPoint]
    rw [P.point_partner e.1 (turnParam_mem_Icc.2 hr), turnParam_turnParam, Bool.xor_comm]
  · simp [glueEnd, h]

end NormalSurfaces
