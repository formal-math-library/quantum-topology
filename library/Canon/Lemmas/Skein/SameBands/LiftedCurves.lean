/-
Curves going once around a Möbius band, lifted into a tube around the band: when the lifted curve
is embedded, and a reparametrisation which spends half of the time on the last bit of the way.
-/
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Lifted curves around a Möbius band

A neighbourhood of the core of a Möbius band in an oriented three-manifold is the quotient of
`ℝ × ℝ × ℝ` by the glide `(s, u, v) ↦ (s + 2π, -u, -v)`, the band being the plane `v = 0`.  A
plane curve `γ` with `γ (t + 1) = (γ t).1 + 2π, -(γ t).2)`, which goes once around the band
while `t` runs over `[0, 1]`, is lifted to the curve `t ↦ (γ t, ε sin (π t))` of the tube, which
closes up in the quotient.  The lifted curve can be embedded although `γ` crosses itself and its
translates: the height `ε sin (π t)` takes the same value only at the times `t` and `1 - t`, up
to two full turns.

## Main definitions and results

* `Skein.apply_add_int_of_add_one`, `Skein.apply_add_int_of_neg`, `Skein.deriv_add_one_of_neg`:
  going `k` times around.
* `Skein.injective_lift_of_lt`: the lifted curve is injective as soon as the width coordinate of
  `γ` is greater at `t` than at `1 - t`, for `0 ≤ t < 1/2`.  This condition is convex in `γ`.
* `Skein.lateParam δ`: a smooth increasing reparametrisation of the line which commutes with the
  translation by `1` and reaches `1 - δ` at the time `1/2`.
-/

open Set Function
open scoped ContDiff

noncomputable section

namespace Skein

/-! ### Going around -/

/-- A function which increases by `c` when its argument increases by `1` increases by `k * c`
when its argument increases by the integer `k`. -/
theorem apply_add_int_of_add_one {g : ℝ → ℝ} {c : ℝ} (h : ∀ t, g (t + 1) = g t + c) (k : ℤ)
    (t : ℝ) : g (t + k) = g t + k * c := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [show t + ((n : ℤ) + 1 : ℤ) = t + (n : ℤ) + 1 by push_cast; ring, h, ih]
    push_cast
    ring
  | pred n ih =>
    have h1 := h (t + ((-(n : ℤ) - 1 : ℤ) : ℝ))
    rw [show t + ((-(n : ℤ) - 1 : ℤ) : ℝ) + 1 = t + ((-(n : ℤ) : ℤ) : ℝ) by push_cast; ring, ih]
      at h1
    rw [eq_sub_of_add_eq h1.symm]
    push_cast
    ring

/-- A function which changes its sign when its argument increases by `1` is multiplied by
`(-1) ^ k` when its argument increases by the integer `k`. -/
theorem apply_add_int_of_neg {g : ℝ → ℝ} (h : ∀ t, g (t + 1) = -g t) (k : ℤ) (t : ℝ) :
    g (t + k) = (-1) ^ k * g t := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [show t + ((n : ℤ) + 1 : ℤ) = t + (n : ℤ) + 1 by push_cast; ring, h, ih,
      zpow_add_one₀ (by norm_num : (-1 : ℝ) ≠ 0)]
    ring
  | pred n ih =>
    have h1 := h (t + ((-(n : ℤ) - 1 : ℤ) : ℝ))
    rw [show t + ((-(n : ℤ) - 1 : ℤ) : ℝ) + 1 = t + ((-(n : ℤ) : ℤ) : ℝ) by push_cast; ring, ih]
      at h1
    have h3 : g (t + ((-(n : ℤ) - 1 : ℤ) : ℝ)) = -((-1) ^ (-(n : ℤ)) * g t) := by
      rw [h1, neg_neg]
    rw [h3, zpow_sub_one₀ (by norm_num : (-1 : ℝ) ≠ 0), show ((-1 : ℝ))⁻¹ = -1 by norm_num]
    ring

/-- The derivative of a function which changes its sign when its argument increases by `1`
changes its sign when the argument increases by `1`. -/
theorem deriv_add_one_of_neg {g : ℝ → ℝ} (h : ∀ t, g (t + 1) = -g t) (t : ℝ) :
    deriv g (t + 1) = -deriv g t := by
  rw [← deriv_comp_add_const, show (fun x => g (x + 1)) = -g from funext h]
  exact deriv.neg

/-! ### Lifted curves -/

/-- **The lifted curve is injective.**  Let `γ` be a plane curve which commutes with the glide:
`γ (t + 1) = ((γ t).1 + 2π, -(γ t).2)`.  If the second coordinate of `γ` is greater at `t` than
at `1 - t` for all `0 ≤ t < 1/2`, then the curve `t ↦ (γ t, ε sin (π t))`, `ε ≠ 0`, is
injective. -/
theorem injective_lift_of_lt {γ : ℝ → ℝ × ℝ} {ε : ℝ} (hε : ε ≠ 0)
    (h1 : ∀ t, (γ (t + 1)).1 = (γ t).1 + 2 * Real.pi) (h2 : ∀ t, (γ (t + 1)).2 = -(γ t).2)
    (hQ : ∀ t ∈ Ico (0 : ℝ) (1 / 2), (γ (1 - t)).2 < (γ t).2) :
    Injective fun t => (γ t, ε * Real.sin (Real.pi * t)) := by
  have hπ := Real.pi_pos
  intro t t' h
  have hγ : γ t = γ t' := congrArg Prod.fst h
  have hs : Real.sin (Real.pi * t) = Real.sin (Real.pi * t') :=
    mul_left_cancel₀ hε (congrArg Prod.snd h)
  obtain ⟨k, hk | hk⟩ := Real.sin_eq_sin_iff.1 hs
  · -- the same time up to full double turns
    have ht' : t' = t + ((2 * k : ℤ) : ℝ) := by
      have : Real.pi * t' = Real.pi * (t + ((2 * k : ℤ) : ℝ)) := by
        rw [hk]
        push_cast
        ring
      exact mul_left_cancel₀ hπ.ne' this
    have h3 := apply_add_int_of_add_one (g := fun t => (γ t).1) h1 (2 * k) t
    rw [← ht', ← hγ] at h3
    have h4 : ((2 * k : ℤ) : ℝ) * (2 * Real.pi) = 0 := by linarith
    have h5 : ((2 * k : ℤ) : ℝ) = 0 := by
      rcases mul_eq_zero.1 h4 with h | h
      · exact h
      · exact absurd h (by positivity)
    rw [ht', h5, add_zero]
  · -- the mirror time
    have ht' : t' = 1 - t + ((2 * k : ℤ) : ℝ) := by
      have : Real.pi * t' = Real.pi * (1 - t + ((2 * k : ℤ) : ℝ)) := by
        rw [hk]
        push_cast
        ring
      exact mul_left_cancel₀ hπ.ne' this
    have hev : ((-1 : ℝ)) ^ (2 * k) = 1 := Even.neg_one_zpow (even_two_mul k)
    -- the second coordinates at `t` and `1 - t` agree
    have h3 : (γ (1 - t)).2 = (γ t).2 := by
      have := apply_add_int_of_neg (g := fun t => (γ t).2) h2 (2 * k) (1 - t)
      rw [← ht', hev, one_mul, ← hγ] at this
      exact this.symm
    -- so `t` is a half-integer
    set m : ℤ := ⌊t⌋ with hm
    set τ : ℝ := Int.fract t with hτ
    have htm : t = τ + (m : ℝ) := by
      rw [hτ, hm]
      exact (Int.fract_add_floor t).symm
    have h0τ : 0 ≤ τ := Int.fract_nonneg t
    have hτ1 : τ < 1 := Int.fract_lt_one t
    have hpm : ((-1 : ℝ)) ^ m ≠ 0 := zpow_ne_zero _ (by norm_num)
    have e1 : (γ t).2 = (-1) ^ m * (γ τ).2 := by
      rw [htm]
      exact apply_add_int_of_neg (g := fun t => (γ t).2) h2 m τ
    have e2 : (γ (1 - t)).2 = (-1) ^ m * (γ (1 - τ)).2 := by
      have := apply_add_int_of_neg (g := fun t => (γ t).2) h2 (-m) (1 - τ)
      rw [show 1 - τ + ((-m : ℤ) : ℝ) = 1 - t by rw [htm]; push_cast; ring, zpow_neg] at this
      rw [this]
      rcases Int.even_or_odd m with hm' | hm'
      · rw [hm'.neg_one_zpow, inv_one]
      · rw [hm'.neg_one_zpow]
        norm_num
    have h4 : (γ (1 - τ)).2 = (γ τ).2 := by
      rw [e1, e2] at h3
      exact mul_left_cancel₀ hpm h3
    have hτhalf : τ = 1 / 2 := by
      rcases lt_trichotomy τ (1 / 2) with hlt | heq | hgt
      · exact absurd h4 (hQ τ ⟨h0τ, hlt⟩).ne
      · exact heq
      · have := hQ (1 - τ) ⟨by linarith, by linarith⟩
        rw [sub_sub_cancel] at this
        exact absurd h4.symm this.ne
    -- compare the first coordinates
    have e3 : (γ t).1 = (γ (1 / 2)).1 + m * (2 * Real.pi) := by
      rw [htm, hτhalf]
      exact apply_add_int_of_add_one (g := fun t => (γ t).1) h1 m (1 / 2)
    have e4 : (γ t').1 = (γ (1 / 2)).1 + ((2 * k - m : ℤ) : ℝ) * (2 * Real.pi) := by
      rw [ht', htm, hτhalf,
        show (1 : ℝ) - (1 / 2 + (m : ℝ)) + ((2 * k : ℤ) : ℝ) = 1 / 2 + ((2 * k - m : ℤ) : ℝ) by
          push_cast; ring]
      exact apply_add_int_of_add_one (g := fun t => (γ t).1) h1 (2 * k - m) (1 / 2)
    rw [← hγ, e3] at e4
    have h5 : (m : ℝ) = ((2 * k - m : ℤ) : ℝ) := by
      have : (m : ℝ) * (2 * Real.pi) = ((2 * k - m : ℤ) : ℝ) * (2 * Real.pi) := by linarith
      exact mul_right_cancel₀ (by positivity) this
    rw [ht', htm, hτhalf]
    push_cast at h5 ⊢
    linarith

/-! ### A reparametrisation which is late -/

/-- A smooth nonnegative function of period `1` which is positive exactly on the first halves of
the periods. -/
def lateBump (x : ℝ) : ℝ :=
  Real.smoothTransition (Real.sin (2 * Real.pi * x))

/-- The bump is smooth. -/
theorem contDiff_lateBump : ContDiff ℝ ∞ lateBump :=
  Real.smoothTransition.contDiff.comp (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))

/-- The bump is nonnegative. -/
theorem lateBump_nonneg (x : ℝ) : 0 ≤ lateBump x :=
  Real.smoothTransition.nonneg _

/-- The bump has period `1`. -/
theorem periodic_lateBump : Periodic lateBump 1 := fun x => by
  unfold lateBump
  rw [mul_add, mul_one, Real.sin_add_two_pi]

/-- The bump is positive on the first half of the period. -/
theorem lateBump_pos {x : ℝ} (h0 : 0 < x) (h1 : x < 1 / 2) : 0 < lateBump x := by
  have hπ := Real.pi_pos
  exact Real.smoothTransition.pos_of_pos
    (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith))

/-- The bump vanishes on the second half of the period. -/
theorem lateBump_eq_zero {x : ℝ} (h0 : 1 / 2 ≤ x) (h1 : x ≤ 1) : lateBump x = 0 := by
  have hπ := Real.pi_pos
  refine Real.smoothTransition.zero_of_nonpos ?_
  have h := Real.sin_nonneg_of_nonneg_of_le_pi (x := 2 * Real.pi * x - Real.pi) (by nlinarith)
    (by nlinarith)
  rw [Real.sin_sub_pi] at h
  linarith

/-- The integral of the bump over the first half of a period is its integral over the period. -/
theorem integral_lateBump_half :
    ∫ x in (0 : ℝ)..1 / 2, lateBump x = ∫ x in (0 : ℝ)..1, lateBump x := by
  have hint : ∀ a b : ℝ, IntervalIntegrable lateBump MeasureTheory.volume a b := fun a b =>
    contDiff_lateBump.continuous.intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 (1 / 2)) (hint (1 / 2) 1)]
  have h0 : ∫ x in (1 / 2 : ℝ)..1, lateBump x = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
    · simp
    · intro x hx
      rw [uIcc_of_le (by norm_num)] at hx
      exact lateBump_eq_zero hx.1 hx.2
  rw [h0, add_zero]

/-- The integral of the bump over a period is positive. -/
theorem integral_lateBump_pos : 0 < ∫ x in (0 : ℝ)..1, lateBump x := by
  rw [← integral_lateBump_half]
  exact intervalIntegral.intervalIntegral_pos_of_pos_on
    (contDiff_lateBump.continuous.intervalIntegrable _ _) (fun x hx => lateBump_pos hx.1 hx.2)
    (by norm_num)

/-- A reparametrisation of the line which commutes with the translation by `1` and, for
`0 < δ ≤ 1/2`, increases: on the first half `[0, 1/2]` of the period it climbs from `0` to
`1 - δ`, on the second half it climbs the remaining `δ` with the constant speed `2δ`.  For
`δ = 1/2` it is the identity. -/
def lateParam (δ t : ℝ) : ℝ :=
  2 * δ * t + (1 - 2 * δ) * ((∫ x in (0 : ℝ)..t, lateBump x) / ∫ x in (0 : ℝ)..1, lateBump x)

/-- The derivative of the reparametrisation. -/
theorem hasDerivAt_lateParam (δ t : ℝ) : HasDerivAt (lateParam δ)
    (2 * δ + (1 - 2 * δ) * (lateBump t / ∫ x in (0 : ℝ)..1, lateBump x)) t := by
  have h1 : HasDerivAt (fun t : ℝ => ∫ x in (0 : ℝ)..t, lateBump x) (lateBump t) t :=
    intervalIntegral.integral_hasDerivAt_right
      (contDiff_lateBump.continuous.intervalIntegrable _ _)
      (contDiff_lateBump.continuous.stronglyMeasurableAtFilter _ _)
      contDiff_lateBump.continuous.continuousAt
  have h2 : HasDerivAt (fun t : ℝ => 2 * δ * t) (2 * δ) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * δ)
  exact h2.add ((h1.div_const _).const_mul (1 - 2 * δ))

/-- The reparametrisation is smooth. -/
theorem contDiff_lateParam (δ : ℝ) : ContDiff ℝ ∞ (lateParam δ) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun t => (hasDerivAt_lateParam δ t).differentiableAt, ?_⟩
  rw [show deriv (lateParam δ) = fun t => 2 * δ + (1 - 2 * δ) *
    (lateBump t / ∫ x in (0 : ℝ)..1, lateBump x) from
      funext fun t => (hasDerivAt_lateParam δ t).deriv]
  exact contDiff_const.add (contDiff_const.mul (contDiff_lateBump.div_const _))

/-- The reparametrisations depend smoothly on `δ`. -/
theorem contDiff_lateParam_prod : ContDiff ℝ ∞ fun q : ℝ × ℝ => lateParam q.1 q.2 := by
  have h : ∀ q : ℝ × ℝ, lateParam q.1 q.2 = 2 * q.1 * q.2 + (1 - 2 * q.1) * lateParam 0 q.2 :=
    fun q => by
      unfold lateParam
      ring
  rw [funext h]
  have h0 : ContDiff ℝ ∞ fun q : ℝ × ℝ => lateParam 0 q.2 :=
    (contDiff_lateParam 0).comp contDiff_snd
  fun_prop

/-- The derivative of the reparametrisation is positive. -/
theorem deriv_lateParam_pos {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1 / 2) (t : ℝ) :
    0 < deriv (lateParam δ) t := by
  rw [(hasDerivAt_lateParam δ t).deriv]
  have h2 : 0 ≤ lateBump t / ∫ x in (0 : ℝ)..1, lateBump x :=
    div_nonneg (lateBump_nonneg t) integral_lateBump_pos.le
  nlinarith

/-- The reparametrisation is increasing. -/
theorem strictMono_lateParam {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1 / 2) : StrictMono (lateParam δ) :=
  strictMono_of_deriv_pos (deriv_lateParam_pos h0 h1)

/-- The reparametrisation commutes with the translation by `1`. -/
theorem lateParam_add_one (δ t : ℝ) : lateParam δ (t + 1) = lateParam δ t + 1 := by
  have hint : ∀ a b : ℝ, IntervalIntegrable lateBump MeasureTheory.volume a b := fun a b =>
    contDiff_lateBump.continuous.intervalIntegrable a b
  have hJ := integral_lateBump_pos
  have h1 : ∫ x in (0 : ℝ)..t + 1, lateBump x =
      (∫ x in (0 : ℝ)..t, lateBump x) + ∫ x in (0 : ℝ)..1, lateBump x := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 t) (hint t (t + 1)),
      periodic_lateBump.intervalIntegral_add_eq t 0, zero_add]
  unfold lateParam
  rw [h1, add_div, div_self hJ.ne']
  ring

@[simp]
theorem lateParam_zero (δ : ℝ) : lateParam δ 0 = 0 := by
  simp [lateParam]

/-- For `δ = 1/2` the reparametrisation is the identity. -/
theorem lateParam_one_half (t : ℝ) : lateParam (1 / 2) t = t := by
  unfold lateParam
  ring

/-- At the time `1/2` the reparametrisation has reached `1 - δ`. -/
theorem lateParam_half (δ : ℝ) : lateParam δ (1 / 2) = 1 - δ := by
  unfold lateParam
  rw [integral_lateBump_half, div_self integral_lateBump_pos.ne']
  ring

@[simp]
theorem lateParam_one (δ : ℝ) : lateParam δ 1 = 1 := by
  have := lateParam_add_one δ 0
  rwa [zero_add, lateParam_zero, zero_add] at this

end Skein
