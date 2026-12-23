/-
An isotopy of the box at the wall which straightens the ends of a trivial arc at the wall.
-/
import Canon.Lemmas.Skein.SLnCounit.WallStraightening

/-!
# Straight ends of a trivial arc at the wall

The trivial arc at the wall is the curve `(1/4 - t², t, t)`.  An isotopy which keeps the distance
from the wall, fixes the wall and moves points along the diagonal of the two other coordinates
carries it to the curve `(1/4 - t², U t, U t)`, where `U` is `±1/2` near the ends and increasing
in between.  Vertical vectors along the arc are kept.

## Main definitions

* `Skein.SLnCounit.capShift`, `Skein.SLnCounit.capSign`: the size of the shift at each distance
  from the wall and its sign along the diagonal.
* `Skein.SLnCounit.capProfile`: the function `U`.

## Main results

* `Skein.SLnCounit.exists_capStraightening`: the isotopy.
-/

open Set Filter RibbonGraphB
open scoped ContDiff Topology

noncomputable section

namespace Skein.SLnCounit

/-- How far the arc at the distance `x` from the wall is moved: to `1/2` up to the distance `ε`,
not at all from `2 ε` on. -/
def capShift (ε x : ℝ) : ℝ :=
  1 / 2 - √(1 / 4 - x * evenCutoff ε (2 * ε) x)

/-- The direction of the move: `1` above, `-1` below, none far from the arc. -/
def capSign (u : ℝ) : ℝ :=
  (2 * smoothStep (-1 / 4) (1 / 4) u - 1) * evenCutoff 1 (6 / 5) u

/-- The straightened arc as a function of its parameter. -/
def capProfile (ε t : ℝ) : ℝ :=
  t + capShift ε (1 / 4 - t ^ 2) * capSign t

/-- The cutoff is smooth. -/
theorem contDiff_evenCutoff (a b : ℝ) : ContDiff ℝ ∞ (evenCutoff a b) :=
  contDiff_const.sub ((contDiff_smoothStep a b).add ((contDiff_smoothStep a b).comp contDiff_neg))

/-- Where the cutoff is constant near zero its derivative vanishes. -/
theorem deriv_evenCutoff_of_abs_lt {a b t : ℝ} (hab : a < b) (ht : |t| < a) :
    deriv (evenCutoff a b) t = 0 := by
  have h : evenCutoff a b =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
    filter_upwards [continuous_abs.continuousAt.eventually_lt_const ht] with x hx
    exact evenCutoff_of_abs_le hab hx.le
  rw [h.deriv_eq, deriv_const]

/-- Far from zero the derivative of the cutoff vanishes. -/
theorem deriv_evenCutoff_of_lt_abs {a b t : ℝ} (ha : 0 ≤ a) (hab : a < b) (ht : b < |t|) :
    deriv (evenCutoff a b) t = 0 := by
  have h : evenCutoff a b =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
    filter_upwards [continuous_abs.continuousAt.eventually_const_lt ht] with x hx
    exact evenCutoff_of_le_abs ha hab hx.le
  rw [h.deriv_eq, deriv_const]

/-- The derivative of the cutoff is bounded. -/
theorem exists_abs_deriv_evenCutoff_le {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∃ M, ∀ t, |deriv (evenCutoff a b) t| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -b) (b := b)).exists_bound_of_continuousOn
    ((contDiff_evenCutoff a b).continuous_deriv (by simp)).continuousOn
  refine ⟨max M 0, fun t => ?_⟩
  rcases le_or_gt |t| b with h | h
  · exact (hM t (abs_le.1 h)).trans (le_max_left _ _)
  · rw [deriv_evenCutoff_of_lt_abs ha hab h, abs_zero]
    exact le_max_right _ _

/-- The root of the shift stays away from zero. -/
theorem abs_mul_evenCutoff_le {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    |x * evenCutoff ε (2 * ε) x| ≤ 2 * ε := by
  obtain ⟨h0, h1⟩ := evenCutoff_mem hε.le (show ε < 2 * ε by linarith) x
  rcases le_or_gt |x| (2 * ε) with h | h
  · rw [abs_mul, abs_of_nonneg h0]
    exact (mul_le_of_le_one_right (abs_nonneg x) h1).trans h
  · rw [evenCutoff_of_le_abs hε.le (by linarith) h.le, mul_zero, abs_zero]
    linarith

/-- The shift is smooth. -/
theorem contDiff_capShift {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 16) :
    ContDiff ℝ ∞ (capShift ε) :=
  contDiff_const.sub ((contDiff_const.sub (contDiff_id.mul (contDiff_evenCutoff _ _))).sqrt
    fun x => by
      have := abs_le.1 (abs_mul_evenCutoff_le hε x)
      simp only [id_eq]
      linarith)

/-- The shift is small. -/
theorem abs_capShift_le {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 16) (x : ℝ) :
    |capShift ε x| ≤ 4 * ε := by
  have hy := abs_le.1 (abs_mul_evenCutoff_le hε x)
  set y := x * evenCutoff ε (2 * ε) x with hydef
  have hr := Real.sq_sqrt (show (0 : ℝ) ≤ 1 / 4 - y by linarith)
  have hr0 := Real.sqrt_nonneg (1 / 4 - y)
  rw [capShift, abs_le]
  constructor <;> nlinarith

/-- The wall and points far from it are not moved. -/
theorem capShift_eq_zero {ε x : ℝ} (hε : 0 < ε) (h : x = 0 ∨ 2 * ε ≤ |x|) :
    capShift ε x = 0 := by
  have hy : x * evenCutoff ε (2 * ε) x = 0 := by
    rcases h with h | h
    · rw [h, zero_mul]
    · rw [evenCutoff_of_le_abs hε.le (by linarith) h, mul_zero]
  rw [capShift, hy, sub_zero, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num), sub_self]

/-- The sign is smooth. -/
theorem contDiff_capSign : ContDiff ℝ ∞ capSign :=
  ((contDiff_const.mul (contDiff_smoothStep _ _)).sub contDiff_const).mul (contDiff_evenCutoff _ _)

/-- The sign is at most one in size. -/
theorem abs_capSign_le (u : ℝ) : |capSign u| ≤ 1 := by
  obtain ⟨h0, h1⟩ := evenCutoff_mem zero_le_one (show (1 : ℝ) < 6 / 5 by norm_num) u
  rw [capSign, abs_mul, abs_of_nonneg h0]
  refine mul_le_one₀ (abs_le.2 ⟨?_, ?_⟩) h0 h1
  · linarith [smoothStep_nonneg (-1 / 4) (1 / 4) u]
  · linarith [smoothStep_le_one (-1 / 4) (1 / 4) u]

/-- Above the middle of the arc the sign is one. -/
theorem capSign_of_mem_upper {u : ℝ} (hu : u ∈ Icc (1 / 4 : ℝ) 1) : capSign u = 1 := by
  rw [capSign, smoothStep_of_ge (by norm_num) hu.1, evenCutoff_of_abs_le (by norm_num)
    (abs_le.2 ⟨by linarith [hu.1], hu.2⟩)]
  norm_num

/-- Below the middle of the arc the sign is minus one. -/
theorem capSign_of_mem_lower {u : ℝ} (hu : u ∈ Icc (-1 : ℝ) (-1 / 4)) : capSign u = -1 := by
  rw [capSign, smoothStep_of_le (by norm_num) hu.2, evenCutoff_of_abs_le (by norm_num)
    (abs_le.2 ⟨hu.1, by linarith [hu.2]⟩)]
  norm_num

/-- The sign keeps the side of the middle. -/
theorem capSign_mul_nonneg (u : ℝ) : 0 ≤ capSign u * u := by
  have h0 := (evenCutoff_mem zero_le_one (show (1 : ℝ) < 6 / 5 by norm_num) u).1
  have hmid : smoothStep (-1 / 4) (1 / 4) 0 = 1 / 2 := by
    rw [smoothStep, show (0 - -1 / 4 : ℝ) / (1 / 4 - -1 / 4) = 1 / 2 by norm_num,
      Real.smoothTransition, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
    have : 0 < expNegInvGlue (1 / 2) := expNegInvGlue.pos_of_pos (by norm_num)
    field_simp
    ring
  have hm := monotone_smoothStep (show (-1 / 4 : ℝ) < 1 / 4 by norm_num)
  rw [capSign, mul_right_comm]
  refine mul_nonneg ?_ h0
  rcases le_total 0 u with h | h
  · exact mul_nonneg (by linarith [hm h]) h
  · exact mul_nonneg_of_nonpos_of_nonpos (by linarith [hm h]) h

/-- The profile is smooth. -/
theorem contDiff_capProfile {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 16) :
    ContDiff ℝ ∞ (capProfile ε) :=
  contDiff_id.add (((contDiff_capShift hε hε').comp
    (contDiff_const.sub (contDiff_id.pow 2))).mul contDiff_capSign)

/-- Near its upper end the arc is straight. -/
theorem capProfile_upper {ε t : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 16) (ht : t ∈ Icc (0 : ℝ) (1 / 2))
    (hx : 1 / 4 - t ^ 2 ≤ ε) : capProfile ε t = 1 / 2 := by
  have h4 : 1 / 4 ≤ t := by nlinarith [ht.1]
  have hx0 : 0 ≤ 1 / 4 - t ^ 2 := by nlinarith [ht.2]
  rw [capProfile, capShift, evenCutoff_of_abs_le (by linarith) (by rwa [abs_of_nonneg hx0]),
    mul_one, sub_sub_cancel, Real.sqrt_sq ht.1, capSign_of_mem_upper ⟨h4, by linarith [ht.2]⟩]
  ring

/-- Near its lower end the arc is straight. -/
theorem capProfile_lower {ε t : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 16)
    (ht : t ∈ Icc (-1 / 2 : ℝ) 0) (hx : 1 / 4 - t ^ 2 ≤ ε) : capProfile ε t = -1 / 2 := by
  have h4 : t ≤ -1 / 4 := by nlinarith [ht.2]
  have hx0 : 0 ≤ 1 / 4 - t ^ 2 := by nlinarith [ht.1]
  rw [capProfile, capShift, evenCutoff_of_abs_le (by linarith) (by rwa [abs_of_nonneg hx0]),
    mul_one, sub_sub_cancel, ← neg_sq, Real.sqrt_sq (neg_nonneg.2 ht.2),
    capSign_of_mem_lower ⟨by linarith [ht.1], h4⟩]
  ring

/-- Between the straight ends the profile increases. -/
theorem deriv_capProfile_pos {ε t : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 16)
    (hx : ε < 1 / 4 - t ^ 2) : 0 < deriv (capProfile ε) t := by
  set x := 1 / 4 - t ^ 2 with hxdef
  set c := evenCutoff ε (2 * ε) with hc
  have hy := abs_le.1 (abs_mul_evenCutoff_le hε x)
  rw [← hc] at hy
  have hR : 0 < √(1 / 4 - x * c x) := Real.sqrt_pos.2 (by linarith)
  have hdc : HasDerivAt c (deriv c x) x :=
    ((contDiff_evenCutoff _ _).differentiable (by simp) x).hasDerivAt
  set dA := (c x + x * deriv c x) / (2 * √(1 / 4 - x * c x)) with hdA
  have hA : HasDerivAt (capShift ε) dA x := by
    refine ((((hasDerivAt_id x).mul hdc).const_sub (1 / 4)).sqrt
      (by simp only [id_eq, Pi.mul_apply]; linarith)).const_sub (1 / 2) |>.congr_deriv ?_
    simp only [id_eq, Pi.mul_apply, hdA]
    ring
  have hsq : HasDerivAt (fun u : ℝ => 1 / 4 - u ^ 2) (-(2 * t)) t := by
    simpa using (hasDerivAt_pow 2 t).const_sub (1 / 4 : ℝ)
  have hη : HasDerivAt capSign (deriv capSign t) t :=
    (contDiff_capSign.differentiable (by simp) t).hasDerivAt
  have hzero : capShift ε x * deriv capSign t = 0 := by
    rcases le_or_gt (2 * ε) x with h | h
    · rw [capShift_eq_zero hε (Or.inr (h.trans (le_abs_self x))), zero_mul]
    · have ht1 : |t| < 1 / 2 := abs_lt.2 ⟨by nlinarith, by nlinarith⟩
      have ht2 : 1 / 4 < |t| := by nlinarith [sq_abs t, abs_nonneg t]
      suffices deriv capSign t = 0 by rw [this, mul_zero]
      rcases lt_abs.1 ht2 with h4 | h4
      · have : capSign =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
          filter_upwards [Icc_mem_nhds h4 (show t < 1 by linarith [le_abs_self t])] with u hu
          exact capSign_of_mem_upper hu
        rw [this.deriv_eq, deriv_const]
      · have : capSign =ᶠ[𝓝 t] fun _ => (-1 : ℝ) := by
          filter_upwards [Icc_mem_nhds (show (-1 : ℝ) < t by linarith [neg_abs_le t])
            (show t < -1 / 4 by linarith)] with u hu
          exact capSign_of_mem_lower hu
        rw [this.deriv_eq, deriv_const]
  rw [show deriv (capProfile ε) t = _ from
    ((hasDerivAt_id t).add ((hA.comp_of_eq t hsq rfl).mul hη)).deriv]
  simp only [Function.comp_apply, ← hxdef, hzero, add_zero]
  set w := capSign t * t with hw
  have hw0 : 0 ≤ w := capSign_mul_nonneg t
  have hx0 : 0 < x := by linarith
  obtain ⟨c0, -⟩ := evenCutoff_mem hε.le (show ε < 2 * ε by linarith) x
  rw [← hc] at c0
  have hc1 : c x < 1 := by
    rw [hc, evenCutoff, smoothStep_of_le (show ε < 2 * ε by linarith) (show -x ≤ ε by linarith)]
    have : 0 < smoothStep ε (2 * ε) x :=
      Real.smoothTransition.pos_of_pos (div_pos (by linarith) (by linarith))
    linarith
  have hd := mul_deriv_evenCutoff_nonpos hε (show ε < 2 * ε by linarith) x
  rw [← hc] at hd
  have hwR : w ≤ √(1 / 4 - x * c x) := by
    refine (le_abs_self w).trans ?_
    rw [hw, abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg t) (abs_capSign_le t)).trans ?_
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have e : dA * -(2 * t) * capSign t =
      -((c x + x * deriv c x) * (w / √(1 / 4 - x * c x))) := by
    rw [hdA, hw]
    field_simp
  rw [e]
  have hq0 : 0 ≤ w / √(1 / 4 - x * c x) := div_nonneg hw0 hR.le
  have hq1 : w / √(1 / 4 - x * c x) ≤ 1 := (div_le_one hR).2 hwR
  nlinarith

/-- **Straightening the ends of the trivial arc at the wall.**  An isotopy supported in the box of
half height `ρ`, which keeps the distance from the wall and fixes the wall, carries the arc
`(1/4 - t², t, t)` to `(1/4 - t², U t, U t)` with `U = capProfile ε`, and keeps vertical vectors
along it. -/
theorem exists_capStraightening {ρ : ℝ} (hρ : 1 / 2 < ρ) :
    ∃ (ε : ℝ) (C : Set (EuclideanSpace ℝ (Fin 2) × ℝ))
      (φ : ℝ → EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2) × ℝ),
      0 < ε ∧ ε ≤ 1 / 16 ∧ CompactFamily.IsIsotopy C φ ∧
      (∀ s z, φ s z ≠ z → z.1 0 ≠ 0 ∧ z.1 0 ≤ 11 / 4 ∧ |z.1 1| ≤ 6 / 5 ∧ |z.2| ≤ ρ) ∧
      (∀ s z, (φ s z).1 0 = z.1 0) ∧
      ∀ t ∈ Icc (-1 / 2 : ℝ) (1 / 2),
        φ 1 (!₂[1 / 4 - t ^ 2, t], t) =
          (!₂[1 / 4 - t ^ 2, capProfile ε t], capProfile ε t) ∧
        fderiv ℝ (φ 1) (!₂[1 / 4 - t ^ 2, t], t) (0, 1) = (0, 1) := by
  set a := (1 / 2 + ρ) / 2 with hadef
  have ha : 0 ≤ a := by rw [hadef]; linarith
  have ha' : 1 / 2 < a := by rw [hadef]; linarith
  have hab : a < ρ := by rw [hadef]; linarith
  set χ := evenCutoff a ρ with hχ
  obtain ⟨M, hM⟩ := exists_abs_deriv_evenCutoff_le ha hab
  obtain ⟨N, hN⟩ : ∃ N, ∀ u, |deriv capSign u| ≤ N := by
    obtain ⟨N, hN⟩ := (isCompact_Icc (a := (-6 / 5 : ℝ)) (b := 6 / 5)).exists_bound_of_continuousOn
      (contDiff_capSign.continuous_deriv (by simp)).continuousOn
    refine ⟨max N 0, fun u => ?_⟩
    rcases le_or_gt |u| (6 / 5) with h | h
    · exact (hN u ⟨by linarith [neg_abs_le u], (le_abs_self u).trans h⟩).trans (le_max_left _ _)
    · have : capSign =ᶠ[𝓝 u] fun _ => (0 : ℝ) := by
        filter_upwards [continuous_abs.continuousAt.eventually_const_lt h] with v hv
        rw [capSign, evenCutoff_of_le_abs zero_le_one (by norm_num) hv.le, mul_zero]
      rw [this.deriv_eq, deriv_const, abs_zero]
      exact le_max_right _ _
  have hMN : 0 ≤ M + N :=
    add_nonneg ((abs_nonneg _).trans (hM 0)) ((abs_nonneg _).trans (hN 0))
  set ε := min (1 / 16) (1 / (8 * (M + N + 1))) with hεdef
  have hε : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε' : ε ≤ 1 / 16 := min_le_left _ _
  have hεMN : 4 * ε * (M + N) < 1 := by
    have h := mul_le_mul_of_nonneg_right (min_le_right (1 / 16) (1 / (8 * (M + N + 1))))
      (show 0 ≤ 8 * (M + N + 1) by linarith)
    rw [← hεdef, one_div_mul_cancel (by linarith)] at h
    nlinarith
  set p0 : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] ℝ :=
    (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).comp
      (ContinuousLinearMap.fst ℝ _ _)
  set p1 : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] ℝ :=
    (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).comp
      (ContinuousLinearMap.fst ℝ _ _)
  set p2 : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ _ _
  set e : EuclideanSpace ℝ (Fin 2) × ℝ := (EuclideanSpace.single 1 1, 1)
  set g : ℝ → EuclideanSpace ℝ (Fin 2) × ℝ → ℝ := fun s z =>
    s * capShift ε (p0 z) * (capSign (p1 z) * χ (p2 z))
  set Φ : ℝ → EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2) × ℝ := fun s z =>
    z + g s z • e
  have hg : ContDiff ℝ ∞ fun q : ℝ × (EuclideanSpace ℝ (Fin 2) × ℝ) => g q.1 q.2 :=
    (contDiff_fst.mul ((contDiff_capShift hε hε').comp (p0.contDiff.comp contDiff_snd))).mul
      ((contDiff_capSign.comp (p1.contDiff.comp contDiff_snd)).mul
        ((contDiff_evenCutoff _ _).comp (p2.contDiff.comp contDiff_snd)))
  have hΦ : ContDiff ℝ ∞ fun q : ℝ × (EuclideanSpace ℝ (Fin 2) × ℝ) => Φ q.1 q.2 :=
    contDiff_snd.add (hg.smul contDiff_const)
  have hmoved : ∀ s z, Φ s z ≠ z →
      z.1 0 ≠ 0 ∧ |z.1 0| ≤ 2 * ε ∧ |z.1 1| ≤ 6 / 5 ∧ |z.2| ≤ ρ := by
    intro s z hne
    by_contra hn
    refine hne ?_
    have : g s z = 0 := by
      simp only [not_and_or, not_le, not_not] at hn
      rcases hn with h | h | h | h
      · simp [g, p0, capShift_eq_zero hε (x := z.1 0) (Or.inl h)]
      · simp [g, p0, capShift_eq_zero hε (x := z.1 0) (Or.inr h.le)]
      · simp [g, p1, capSign, evenCutoff_of_le_abs zero_le_one
          (show (1 : ℝ) < 6 / 5 by norm_num) h.le]
      · simp [g, p2, hχ, evenCutoff_of_le_abs ha hab h.le]
    simp [Φ, this]
  set C : Set (EuclideanSpace ℝ (Fin 2) × ℝ) :=
    ((fun v : Fin 2 → ℝ => WithLp.toLp 2 v) '' pi univ fun _ => Icc (-2) 2) ×ˢ Icc (-ρ) ρ
  have hC : IsCompact C :=
    ((isCompact_univ_pi fun _ => isCompact_Icc).image (PiLp.continuous_toLp 2 _)).prod isCompact_Icc
  have hfix : ∀ s z, z ∉ C → Φ s z = z := fun s z hz => by
    by_contra hne
    obtain ⟨-, h0, h1, h2⟩ := hmoved s z hne
    refine hz ⟨⟨WithLp.ofLp z.1, fun i _ => abs_le.1 ?_, rfl⟩, abs_le.1 h2⟩
    fin_cases i
    · exact h0.trans (by linarith)
    · exact h1.trans (by norm_num)
  have hline : ∀ s z (v : EuclideanSpace ℝ (Fin 2) × ℝ), p0 v = 0 → fderiv ℝ (g s) z v =
      s * capShift ε (p0 z) *
        (deriv capSign (p1 z) * p1 v * χ (p2 z) + capSign (p1 z) * (deriv χ (p2 z) * p2 v)) := by
    intro s z v hv
    have hgs : ContDiff ℝ ∞ (g s) := hg.comp (contDiff_const.prodMk contDiff_id)
    have hl : ∀ p : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] ℝ,
        HasDerivAt (fun t : ℝ => p z + t * p v) (p v) 0 := fun p => by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (p v)).const_add (p z)
    have h1 : HasDerivAt (fun t : ℝ => capSign (p1 z + t * p1 v))
        (deriv capSign (p1 z) * p1 v) 0 :=
      ((contDiff_capSign.differentiable (by simp) _).hasDerivAt).comp_of_eq 0 (hl p1) (by simp)
    have h2 : HasDerivAt (fun t : ℝ => χ (p2 z + t * p2 v)) (deriv χ (p2 z) * p2 v) 0 :=
      (((contDiff_evenCutoff _ _).differentiable (by simp) _).hasDerivAt).comp_of_eq 0 (hl p2)
        (by simp)
    have h3 : HasDerivAt (fun t : ℝ => g s (z + t • v)) (s * capShift ε (p0 z) *
        (deriv capSign (p1 z) * p1 v * χ (p2 z) + capSign (p1 z) * (deriv χ (p2 z) * p2 v))) 0 := by
      refine (((h1.mul h2).const_mul (s * capShift ε (p0 z))).congr_of_eventuallyEq
        (Eventually.of_forall fun t => ?_)).congr_deriv (by simp)
      simp [g, map_add, map_smul, hv]
    have h4 : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
    exact ((hgs.differentiable (by simp) z).hasFDerivAt.comp_hasDerivAt_of_eq 0 h4
      (by simp)).unique h3
  have hd : ∀ s z, HasFDerivAt (Φ s)
      (ContinuousLinearMap.id ℝ _ + (fderiv ℝ (g s) z).smulRight e) z := fun s z =>
    (hasFDerivAt_id z).add (((hg.comp (contDiff_const.prodMk contDiff_id)).differentiable
      (by simp) z).hasFDerivAt.smul_const e)
  have hdet : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z, 0 < (fderiv ℝ (Φ s) z).det := by
    intro s hs z
    rw [(hd s z).fderiv, ContinuousLinearMap.det,
      show ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) +
          (fderiv ℝ (g s) z).smulRight e : _ →L[ℝ] _) : _ →ₗ[ℝ] _) =
        LinearMap.id + ((fderiv ℝ (g s) z : _ →ₗ[ℝ] ℝ)).smulRight e from rfl,
      LinearMap.det_id_add_smulRight]
    show 0 < 1 + fderiv ℝ (g s) z e
    rw [hline s z e (by simp [p0, e]), show p1 e = 1 by simp [p1, e],
      show p2 e = 1 by simp [p2, e], mul_one, mul_one]
    obtain ⟨c0, c1⟩ := evenCutoff_mem ha hab (p2 z)
    have hbr : |deriv capSign (p1 z) * χ (p2 z) + capSign (p1 z) * deriv χ (p2 z)| ≤ M + N := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ χ (p2 z) from c0), add_comm M N]
      exact add_le_add
        ((mul_le_of_le_one_right (abs_nonneg _) (show χ (p2 z) ≤ 1 from c1)).trans (hN _))
        ((mul_le_of_le_one_left (abs_nonneg _) (abs_capSign_le _)).trans (hM _))
    have hsA : |s * capShift ε (p0 z)| ≤ 4 * ε := by
      rw [abs_mul, abs_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hs.2).trans (abs_capShift_le hε hε' _)
    have hp := mul_le_mul hsA hbr (abs_nonneg _) (by linarith)
    rw [← abs_mul] at hp
    linarith [(abs_le.1 hp).1]
  obtain ⟨hiso, hend⟩ := CompactFamily.exists_isIsotopy hΦ (fun z => by simp [Φ, g]) hC hfix
    fun s hs => ⟨CompactFamily.bijective hΦ hC hfix (fun z => by simp [Φ, g])
      (fun u hu z => (hdet u hu z).ne') hs, hdet s hs⟩
  refine ⟨ε, C, _, hε, hε', hiso, fun s z hne => ?_, fun s z => by simp [Φ, e], fun t ht => ?_⟩
  · obtain ⟨hn, h0, h1, h2⟩ := hmoved _ z hne
    exact ⟨hn, (le_abs_self _).trans (h0.trans (by linarith)), h1, h2⟩
  have hta : |t| < a := lt_of_le_of_lt (abs_le.2 ⟨by linarith [ht.1], ht.2⟩) ha'
  have hgval : g 1 (!₂[1 / 4 - t ^ 2, t], t) = capShift ε (1 / 4 - t ^ 2) * capSign t := by
    simp [g, p0, p1, p2, hχ, evenCutoff_of_abs_le hab hta.le]
  refine ⟨?_, ?_⟩
  · show Φ (Real.smoothTransition 1) _ = _
    rw [Real.smoothTransition.one_of_one_le le_rfl]
    simp only [Φ, hgval]
    refine Prod.ext (PiLp.ext fun i => ?_) (by simp [e, capProfile])
    fin_cases i <;> simp [e, capProfile]
  · show fderiv ℝ (Φ (Real.smoothTransition 1)) _ _ = _
    rw [Real.smoothTransition.one_of_one_le le_rfl, (hd 1 _).fderiv]
    simp only [add_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply]
    rw [hline 1 _ _ (by simp [p0]),
      show deriv χ (p2 (!₂[1 / 4 - t ^ 2, t], t)) = 0 from deriv_evenCutoff_of_abs_lt hab hta]
    simp [p1]

end Skein.SLnCounit

end
