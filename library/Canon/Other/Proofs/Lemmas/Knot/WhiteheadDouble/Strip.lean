import Canon.Other.Proofs.Lemmas.Knot.CapMoves
import Canon.Other.Proofs.Lemmas.Knot.ProjectionPlanar
import Canon.Other.Proofs.Lemmas.Knot.SatelliteClosure.BlackboardFrame
import Canon.Other.Proofs.Lemmas.Knot.Framing.ShiftedShadow
import Canon.Other.Proofs.Lemmas.Knot.WhiteheadDouble.Pattern
import Canon.Other.Proofs.Lemmas.Knot.WhiteheadDouble.SineTime

/-!
# The flattened pattern in the strip beside a shadow

In the blackboard coordinates of a knot the thin copies of the flattened pattern lie over a narrow
strip beside its shadow. The pattern is moved along the knot until the two strands alone lie over
the crossings and the clasp over a place without crossings.

## Main definitions

* `Canon.DoublePattern.bandReparam`: the change of level with the clasp at `c`.
* `Canon.DoublePattern.strandTime`, `Canon.DoublePattern.claspTimes`: the parameters of a level of
  the two strands, and of the four passes through the clasp.

## Main results

* `Canon.Link.eventually_shiftedShadow_meet`: a narrow strip meets itself over crossings only.
* `Canon.DoublePattern.planeCross_clasp`: the sign of the crossings of the clasp.
-/

noncomputable section

open Set Filter Function Real
open scoped Topology ContDiff

namespace Canon

namespace Link

variable (L : Link) (i : Fin L.numComponents)

lemma shadowNormal_add_int (s : ℝ) (k : ℤ) : L.shadowNormal i (s + k) = L.shadowNormal i s := by
  simp [shadowNormal, deriv_shadow_add_int]

/-- A narrow strip beside an immersed shadow is immersed, and it meets itself only near the double
points of the shadow. -/
theorem eventually_shiftedShadow_meet (himm : ∀ t, deriv (L.shadow i) t ≠ 0) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∀ s, ∀ r ∈ Icc (-1 : ℝ) 0,
        0 < planeCross (deriv (L.shiftedShadow i (ε * r)) s) (L.shadowNormal i s)) ∧
      ∀ s t, ∀ r ∈ Icc (-1 : ℝ) 0, ∀ r' ∈ Icc (-1 : ℝ) 0,
        L.shiftedShadow i (ε * r) s = L.shiftedShadow i (ε * r') t →
          (r = r' ∧ ∃ k : ℤ, t = s + k) ∨
            ∃ (u : ℝ) (k : ℤ), L.IsDoublePoint (i, u) ∧ |s - u - k| < η := by
  have hcd : Continuous (deriv (L.shadow i)) :=
    (contDiff_infty_iff_deriv.mp (L.contDiff_shadow_infty i)).2.continuous
  have hcn : Continuous (deriv (L.shadowNormal i)) :=
    (contDiff_infty_iff_deriv.mp (L.contDiff_shadowNormal i)).2.continuous
  have hn := (L.contDiff_shadowNormal i).continuous
  have hsh := (L.contDiff_shadow_infty i).continuous
  have hI : ∀ t : ℝ, Int.fract t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  have h1 : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 0,
      0 < planeCross (deriv (L.shiftedShadow i (ε * z.2)) z.1) (L.shadowNormal i z.1) := by
    refine (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually fun z _ => ?_
    have hc : Continuous fun w : ℝ × ℝ × ℝ =>
        planeCross (deriv (L.shiftedShadow i (w.1 * w.2.2)) w.2.1) (L.shadowNormal i w.2.1) := by
      simp only [deriv_shiftedShadow, planeCross]
      fun_prop
    refine hc.continuousAt.eventually_const_lt ?_
    simp only [deriv_shiftedShadow, zero_mul, zero_smul, add_zero, planeCross, shadowNormal]
    rcases not_and_or.1 (fun h : (deriv (L.shadow i) z.1).1 = 0 ∧ (deriv (L.shadow i) z.1).2 = 0 =>
      himm z.1 (Prod.ext h.1 h.2)) with h | h
    · nlinarith [mul_self_pos.2 h, mul_self_nonneg (deriv (L.shadow i) z.1).2]
    · nlinarith [mul_self_pos.2 h, mul_self_nonneg (deriv (L.shadow i) z.1).1]
  have h2 : ∀ᶠ ε in 𝓝 (0 : ℝ),
      ∀ z ∈ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ×ˢ (Icc (-1 : ℝ) 0 ×ˢ Icc (-1 : ℝ) 0), ε ≠ 0 →
        L.shiftedShadow i (ε * z.2.1) z.1.1 = L.shiftedShadow i (ε * z.2.2) z.1.2 →
          (z.2.1 = z.2.2 ∧ ∃ k : ℤ, z.1.2 = z.1.1 + k) ∨
            ∃ (u : ℝ) (k : ℤ), L.IsDoublePoint (i, u) ∧ |z.1.1 - u - k| < η := by
    refine ((isCompact_Icc.prod isCompact_Icc).prod
      (isCompact_Icc.prod isCompact_Icc)).eventually_forall_of_forall_eventually ?_
    rintro ⟨⟨s₀, t₀⟩, r₀, r₀'⟩ -
    by_cases h0 : L.shadow i s₀ = L.shadow i t₀
    swap
    · have hc : Continuous fun w : ℝ × (ℝ × ℝ) × ℝ × ℝ =>
          L.shiftedShadow i (w.1 * w.2.2.1) w.2.1.1 -
            L.shiftedShadow i (w.1 * w.2.2.2) w.2.1.2 := by
        unfold shiftedShadow
        fun_prop
      filter_upwards [hc.continuousAt.eventually_ne
        (show _ ≠ (0 : ℝ × ℝ) by simpa [shiftedShadow, sub_eq_zero] using h0)] with w hw _ h
      exact absurd (sub_eq_zero.2 h) hw
    by_cases hd : ∃ m : ℤ, t₀ = s₀ + m
    · obtain ⟨m, rfl⟩ := hd
      obtain ⟨U, hU, hinj⟩ := L.exists_injOn_shiftedShadow (himm s₀)
      have t1 : Tendsto (fun w : ℝ × (ℝ × ℝ) × ℝ × ℝ => (w.2.1.1, w.1 * w.2.2.1))
          (𝓝 (0, (s₀, s₀ + (m : ℝ)), r₀, r₀')) (𝓝 (s₀, (0 : ℝ))) :=
        Continuous.tendsto' (by fun_prop) _ _ (by simp)
      have t2 : Tendsto (fun w : ℝ × (ℝ × ℝ) × ℝ × ℝ => (w.2.1.2 - m, w.1 * w.2.2.2))
          (𝓝 (0, (s₀, s₀ + (m : ℝ)), r₀, r₀')) (𝓝 (s₀, (0 : ℝ))) :=
        Continuous.tendsto' (by fun_prop) _ _ (by simp)
      filter_upwards [t1.eventually_mem hU, t2.eventually_mem hU] with w hw₁ hw₂ hε h
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (hinj hw₁ hw₂ (by
        show L.shiftedShadow i (w.1 * w.2.2.1) w.2.1.1 =
          L.shiftedShadow i (w.1 * w.2.2.2) (w.2.1.2 - (m : ℝ))
        rw [h, ← L.shiftedShadow_add_int i _ (w.2.1.2 - (m : ℝ)) m, sub_add_cancel]))
      exact .inl ⟨mul_left_cancel₀ hε e2, m, by linarith [e1]⟩
    · have hdp : L.IsDoublePoint (i, s₀) := L.isDoublePoint_of_eq (q := (i, t₀)) h0.symm
        fun ⟨_, k, hk⟩ => hd ⟨-k, by simp only at hk; push_cast; linarith⟩
      have hc : Continuous fun w : ℝ × (ℝ × ℝ) × ℝ × ℝ => |w.2.1.1 - s₀ - ((0 : ℤ) : ℝ)| := by
        fun_prop
      filter_upwards [(hc.tendsto ((0 : ℝ), (s₀, t₀), r₀, r₀')).eventually_lt_const
        (show |s₀ - s₀ - ((0 : ℤ) : ℝ)| < η by simpa using hη)] with w hw _ _
      exact .inr ⟨s₀, 0, hdp, hw⟩
  filter_upwards [h1.filter_mono nhdsWithin_le_nhds, h2.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with ε h1 h2 (hε : 0 < ε)
  refine ⟨fun s r hr => ?_, fun s t r hr r' hr' h => ?_⟩
  · rw [← Int.fract_add_floor s, L.deriv_shiftedShadow_add_int, shadowNormal_add_int]
    exact h1 (Int.fract s, r) ⟨hI s, hr⟩
  · rw [← Int.fract_add_floor s, ← Int.fract_add_floor t, L.shiftedShadow_add_int,
      L.shiftedShadow_add_int] at h
    rcases h2 ((Int.fract s, Int.fract t), r, r') ⟨⟨hI s, hI t⟩, hr, hr'⟩ hε.ne' h with
      ⟨e, k, hk⟩ | ⟨u, k, hu, hk⟩
    · refine .inl ⟨e, k - ⌊s⌋ + ⌊t⌋, ?_⟩
      simp only at hk
      push_cast
      linarith [Int.fract_add_floor s, Int.fract_add_floor t]
    · refine .inr ⟨u, k + ⌊s⌋, hu, ?_⟩
      simp only at hk
      push_cast
      rwa [show s - u - (k + ⌊s⌋) = Int.fract s - u - k by
        linarith [Int.fract_add_floor s]]

end Link

namespace DoublePattern

open DoubledCircle

/-- The change of level that spreads the middle tenth of a turn to either side over all but a short
arc about `c`, and puts the level of the clasp at `c`. -/
def bandReparam (c b : ℝ) (hb : 0 < b) (hb1 : b ≤ 1) : CircleReparam :=
  ((CircleReparam.shift (1 / 2)).trans (CapMoves.squeeze b hb hb1)).trans (CircleReparam.shift c)

lemma bandReparam_apply {c b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) (a : ℝ) :
    (bandReparam c b hb hb1).toFun a = (CapMoves.squeeze b hb hb1).toFun (a + 1 / 2) + c := rfl

/-- The middle of the swing goes onto the band. -/
lemma bandReparam_mem {c b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) {a : ℝ} (ha : |a| ≤ 1 / 10) :
    (bandReparam c b hb hb1).toFun a ∈ Icc (c + 2 * b / 5) (c + 1 - 2 * b / 5) := by
  obtain ⟨h1, h2⟩ := abs_le.1 ha
  have := CapMoves.squeeze_mem hb hb1 (t := a + 1 / 2) ⟨by linarith, by linarith⟩
  rw [bandReparam_apply]
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

lemma bandReparam_half {c b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) :
    (bandReparam c b hb hb1).toFun (1 / 2) = c + 1 ∧
      (bandReparam c b hb hb1).toFun (-1 / 2) = c := by
  have h0 : (CapMoves.squeeze b hb hb1).toFun 0 = 0 := by
    rw [CapMoves.squeeze_apply hb hb1 (by norm_num), mul_zero]
  constructor
  · rw [bandReparam_apply, show (1 / 2 : ℝ) + 1 / 2 = 0 + 1 by norm_num,
      CircleReparam.map_add_one, h0]
    ring
  · rw [bandReparam_apply, show (-1 / 2 : ℝ) + 1 / 2 = 0 by norm_num, h0, zero_add]

/-- The band comes from the middle of the swing only. -/
lemma exists_bandReparam_eq {c b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) {y : ℝ}
    (hy : y ∈ Ioo (c + 2 * b / 5) (c + 1 - 2 * b / 5)) :
    ∃ a, |a| ≤ 1 / 10 ∧ (bandReparam c b hb hb1).toFun a = y := by
  set h := bandReparam c b hb hb1 with hh
  have e : ∀ t : ℝ, (CapMoves.squeeze b hb hb1).toFun t = h.toFun (t - 1 / 2) - c := fun t => by
    rw [hh, bandReparam_apply, sub_add_cancel, add_sub_cancel_right]
  have hlo : h.toFun (-1 / 10) = c + 2 * b / 5 := by
    rw [hh, bandReparam_apply, show (-1 / 10 : ℝ) + 1 / 2 = 2 / 5 by norm_num,
      CapMoves.squeeze_apply hb hb1 (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 2 / 5)])]
    ring
  have hhi : h.toFun (1 / 10) = c + 1 - 2 * b / 5 := by
    rw [hh, bandReparam_apply, show (1 / 10 : ℝ) + 1 / 2 = -(2 / 5) + 1 by norm_num,
      CircleReparam.map_add_one,
      CapMoves.squeeze_apply hb hb1 (by rw [abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 5)])]
    ring
  obtain ⟨a, rfl⟩ := h.surjective y
  refine ⟨a, abs_le.2 ⟨?_, ?_⟩, rfl⟩
  · by_contra hlt
    linarith [hy.1, h.strictMono (show a < -1 / 10 by linarith [not_le.1 hlt])]
  · by_contra hlt
    linarith [hy.2, h.strictMono (not_le.1 hlt)]

lemma timeOfSin_neg (a : ℝ) : timeOfSin (-a) = -timeOfSin a := by
  simp [timeOfSin, arcsin_neg, neg_div]

/-- The parameter at which the left (`0`) or the right (`1`) strand is at the level `a`. -/
def strandTime (k : Fin 2) (a : ℝ) : ℝ :=
  ![1 / 2 - timeOfSin (3 * a / 2), 1 + timeOfSin (3 * a / 2)] k

/-- The four passes through the clasp, in the order along the pattern. -/
def claspTimes : Fin 4 → ℝ :=
  ![timeOfSin (3 / 4), 1 / 2 - timeOfSin (3 / 4), 1 / 2 + timeOfSin (3 / 4),
    1 - timeOfSin (3 / 4)]

lemma timeOfSin_bound {a : ℝ} (ha : |a| ≤ 1 / 10) :
    |timeOfSin (3 * a / 2)| < timeOfSin (3 / 4) := by
  obtain ⟨h1, h2⟩ := abs_le.1 ha
  rw [abs_lt, ← timeOfSin_neg]
  exact ⟨timeOfSin_lt (by norm_num) (by linarith) (by linarith),
    timeOfSin_lt (by linarith) (by linarith) (by norm_num)⟩

/-- Where the passes lie in one period. -/
lemma times_order {a : ℝ} (ha : |a| ≤ 1 / 10) :
    claspTimes 0 < claspTimes 1 ∧ claspTimes 1 < strandTime 0 a ∧ strandTime 0 a < claspTimes 2 ∧
      claspTimes 2 < claspTimes 3 ∧ claspTimes 3 < strandTime 1 a ∧
        strandTime 1 a < claspTimes 0 + 1 := by
  obtain ⟨h0, h1⟩ := timeOfSin_mem (a := 3 / 4) (by norm_num) (by norm_num)
  obtain ⟨h2, h3⟩ := abs_lt.1 (timeOfSin_bound ha)
  simp only [claspTimes, strandTime, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, show (2 : Fin 4) = Fin.succ (Fin.succ 0) from rfl,
    show (3 : Fin 4) = Fin.succ (Fin.succ (Fin.succ 0)) from rfl, Matrix.cons_val_succ]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

lemma trig_strandTime (k : Fin 2) {a : ℝ} (ha : |a| ≤ 1 / 10) :
    sin (2 * π * strandTime k a) = 3 * a / 2 ∧
      cos (2 * π * strandTime k a) = ![-√(1 - (3 * a / 2) ^ 2), √(1 - (3 * a / 2) ^ 2)] k := by
  obtain ⟨h1, h2⟩ := abs_le.1 ha
  obtain ⟨⟨s0, c0⟩, ⟨s1, c1⟩, -, -⟩ :=
    trig_timeOfSin (a := 3 * a / 2) (by linarith) (by linarith)
  match k with
  | 0 => exact ⟨s1, c1⟩
  | 1 =>
    simp only [strandTime, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_add, mul_one,
      add_comm (2 * π), sin_add_two_pi, cos_add_two_pi, s0, c0]
    simp

lemma trig_claspTimes (j : Fin 4) :
    sin (2 * π * claspTimes j) = ![3 / 4, 3 / 4, -(3 / 4), -(3 / 4)] j ∧
      cos (2 * π * claspTimes j) = ![√7 / 4, -(√7 / 4), -(√7 / 4), √7 / 4] j := by
  obtain ⟨h0, h1, h2, h3⟩ := trig_timeOfSin (a := 3 / 4) (by norm_num) (by norm_num)
  have e : √(1 - (3 / 4 : ℝ) ^ 2) = √7 / 4 := by
    rw [show (1 - (3 / 4 : ℝ) ^ 2) = 7 / 4 ^ 2 by norm_num, sqrt_div (by norm_num),
      sqrt_sq (by norm_num)]
  rw [e] at h0 h1 h2 h3
  fin_cases j <;> assumption

/-- On a strand over the band the place across the band is the number of the strand. -/
lemma spread_strandTime (k : Fin 2) {a : ℝ} (ha : |a| ≤ 1 / 10) :
    spread 1 (cos (2 * π * strandTime k a)) = ((k : ℕ) : ℝ) := by
  obtain ⟨h1, h2⟩ := abs_le.1 ha
  have h : (24 / 25 : ℝ) ≤ √(1 - (3 * a / 2) ^ 2) := le_sqrt_of_sq_le (by nlinarith)
  rw [(trig_strandTime k ha).2]
  match k with
  | 0 => simp only [Matrix.cons_val_zero]; rw [spread_one_of_le (by linarith)]; simp
  | 1 => simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]; rw [spread_one_of_ge h]; simp

/-- A parameter at the middle of the swing is that of a strand. -/
theorem exists_strandTime {t : ℝ} (ha : |2 / 3 * sin (2 * π * t)| ≤ 1 / 10) :
    ∃ (k : Fin 2) (m : ℤ), t = strandTime k (2 / 3 * sin (2 * π * t)) + m := by
  set a := 2 / 3 * sin (2 * π * t) with hadef
  have hs : sin (2 * π * t) = 3 * a / 2 := by rw [hadef]; ring
  have hsq := sin_sq_add_cos_sq (2 * π * t)
  rw [hs] at hsq
  have hc : cos (2 * π * t) ^ 2 = √(1 - (3 * a / 2) ^ 2) ^ 2 := by
    rw [sq_sqrt (by nlinarith)]; linarith
  have key : ∀ k, cos (2 * π * t) = cos (2 * π * strandTime k a) →
      ∃ (k : Fin 2) (m : ℤ), t = strandTime k a + m := fun k hk => by
    obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
      (Real.Angle.cos_sin_inj hk (hs.trans (trig_strandTime k ha).1.symm))
    exact ⟨k, m, mul_left_cancel₀ two_pi_pos.ne' (by rw [mul_add]; linarith)⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hc with h | h
  · exact key 1 (h.trans (by rw [(trig_strandTime 1 ha).2]; rfl))
  · exact key 0 (h.trans (by rw [(trig_strandTime 0 ha).2]; rfl))

/-- A parameter at the clasp is one of the four passes. -/
theorem exists_claspTimes {t : ℝ} (h : |sin (2 * π * t)| = 3 / 4) :
    ∃ (j : Fin 4) (m : ℤ), t = claspTimes j + m := by
  have hsq := sin_sq_add_cos_sq (2 * π * t)
  rw [← sq_abs (sin _), h] at hsq
  have hc : cos (2 * π * t) ^ 2 = (√7 / 4) ^ 2 := by
    rw [div_pow, sq_sqrt (by norm_num)]; linarith
  have key : ∀ j, sin (2 * π * t) = sin (2 * π * claspTimes j) →
      cos (2 * π * t) = cos (2 * π * claspTimes j) →
        ∃ (j : Fin 4) (m : ℤ), t = claspTimes j + m := fun j hs hc => by
    obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hc hs)
    exact ⟨j, m, mul_left_cancel₀ two_pi_pos.ne' (by rw [mul_add]; linarith)⟩
  rcases abs_eq (by norm_num : (0 : ℝ) ≤ 3 / 4) |>.1 h with hs | hs <;>
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hc with hc' | hc'
  · exact key 0 (by rw [(trig_claspTimes 0).1, hs]; rfl) (by rw [(trig_claspTimes 0).2, hc']; rfl)
  · exact key 1 (by rw [(trig_claspTimes 1).1, hs]; rfl) (by rw [(trig_claspTimes 1).2, hc']; rfl)
  · exact key 3 (by rw [(trig_claspTimes 3).1, hs]; rfl) (by rw [(trig_claspTimes 3).2, hc']; rfl)
  · exact key 2 (by rw [(trig_claspTimes 2).1, hs]; rfl) (by rw [(trig_claspTimes 2).2, hc']; rfl)

variable {L : Link} {i : Fin L.numComponents}

/-- The velocity of a curve in the strip. -/
lemma hasDerivAt_strip (ε : ℝ) {X r : ℝ → ℝ} {x' r' t : ℝ} (hX : HasDerivAt X x' t)
    (hr : HasDerivAt r r' t) :
    HasDerivAt (fun t => L.shiftedShadow i (ε * r t) (X t))
      (x' • deriv (L.shiftedShadow i (ε * r t)) (X t) + (ε * r') • L.shadowNormal i (X t)) t := by
  have h1 : HasDerivAt (fun t => L.shadow i (X t)) (x' • deriv (L.shadow i) (X t)) t :=
    ((L.contDiff_shadow_infty i).differentiable (by simp) _).hasDerivAt.scomp t hX
  have h2 : HasDerivAt (fun t => L.shadowNormal i (X t))
      (x' • deriv (L.shadowNormal i) (X t)) t :=
    ((L.contDiff_shadowNormal i).differentiable (by simp) _).hasDerivAt.scomp t hX
  refine (h1.add ((hr.const_mul ε).smul h2)).congr_deriv ?_
  rw [L.deriv_shiftedShadow, smul_add, smul_comm x' (ε * r t)]
  abel

lemma planeCross_smul_add (a a' p q : ℝ) (u n : ℝ × ℝ) :
    Link.planeCross (a • u + p • n) (a' • u + q • n) = (a * q - a' * p) * Link.planeCross u n := by
  simp [Link.planeCross]
  ring

/-- Two passes through the clasp at one place, the first above the second, cross with the sign
opposite to that of the clasp. -/
theorem planeCross_clasp {s ε d d' D n : ℝ} (hd : 0 < d) (hd' : 0 < d') (hD : 0 < D)
    (hn : 0 < n) (hε : 0 < ε) (S C : ℝ) (hup : 0 < s * S * C) :
    let x₁ := d * (2 / 3 * (C * (2 * π)))
    let x₂ := d' * (2 / 3 * (C * (2 * π)))
    let r₁ := -(D * (-S * (2 * π)))
    let r₂ := -(D * (S * (2 * π)))
    0 < -s * ((x₁ * (ε * r₂) - x₂ * (ε * r₁)) * n) := by
  intro x₁ x₂ r₁ r₂
  have e : -s * ((x₁ * (ε * r₂) - x₂ * (ε * r₁)) * n) =
      s * S * C * (8 / 3 * π ^ 2 * D * ε * n * (d + d')) := by
    simp only [x₁, x₂, r₁, r₂]; ring
  rw [e]
  positivity

end DoublePattern

end Canon
