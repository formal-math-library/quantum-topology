import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.CurledLoop
import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.StraightChart
import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.TurnWindow

/-!
# Knots turned at the angle zero

In straight coordinates a knot that winds round the inner circle once and passes the angle zero
around it once, vertically, may be turned there along the inner circle. The turned curves are knots
off the sides, and up to periods they differ from the knot in the band round the angle zero alone.

## Main definitions

* `Canon.PretzelTwoThree.IsTransversal`
* `Canon.PretzelTwoThree.turnedCurve`
* `Canon.PretzelTwoThree.crossingBump`

## Main results

* `Canon.PretzelTwoThree.isStraightKnot_turnedCurve`
* `Canon.PretzelTwoThree.avoidsSides_turnedCurve`
* `Canon.PretzelTwoThree.mem_periodShifts_turnedCurve`
-/

noncomputable section

open Real Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon.PretzelTwoThree

/-- A knot in straight coordinates that winds round once and `K` times along, runs up vertically
through `(c, 0)` at the time `θ`, and is otherwise off the band of width `2ε` at the angle zero.
It is used shifted by `0` or by half a turn round the inner circle. -/
structure IsTransversal (K : ℤ) (ε c θ : ℝ) (b : ℝ → ℝ × ℝ × ℝ) : Prop where
  knot : IsStraightKnot b
  add_one : ∀ t, b (t + 1) = b t + ((K : ℝ), 1, 0)
  cross : ∀ t, |t| < 2 * ε → b t = (c, t, θ)
  band : ∀ t, ∀ l : ℤ, |(b t).2.1 - l| ≤ ε → ∃ m : ℤ, |t - m| ≤ ε

/-- The curve turned by `κ` units along the inner circle in each of its windows, the share of the
turn being `f`. -/
def turnedCurve (κ : ℤ) (ε : ℝ) (f : ℝ → ℝ) (b : ℝ → ℝ × ℝ × ℝ) (t : ℝ) : ℝ × ℝ × ℝ :=
  b t + ((κ : ℝ) * risingLift f t, risingLift (windowStep ε) t - risingLift f t, 0)

/-- A bump of height `1 / 16` round the integers, supported within `s / 2`. -/
def crossingBump (s t : ℝ) : ℝ := Skein.bend (((t - ⌊t + 1 / 2⌋) / s) ^ 2)

variable {n K κ : ℤ} {ε c θ θ₀ θ₁ δ s : ℝ} {b : ℝ → ℝ × ℝ × ℝ} {f : ℝ → ℝ}

lemma crossingBump_mem (s t : ℝ) : crossingBump s t ∈ Icc (0 : ℝ) (1 / 16) :=
  ⟨Skein.bend_nonneg _, Skein.bend_le _⟩

lemma crossingBump_zero (s : ℝ) (m : ℤ) : crossingBump s m = 1 / 16 := by
  have : ⌊(m : ℝ) + 1 / 2⌋ = m := Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩
  rw [crossingBump, this]
  simp [Skein.bend]

lemma crossingBump_eq (hs : 0 < s) (hs' : s ≤ 1) {t : ℝ} {m : ℤ} (h : |t - m| ≤ 1 - s / 2) :
    crossingBump s t = Skein.bend (((t - m) / s) ^ 2) := by
  rw [crossingBump]
  set j := ⌊t + 1 / 2⌋
  have h1 := Int.floor_le (t + 1 / 2)
  have h2 := Int.lt_floor_add_one (t + 1 / 2)
  rcases eq_or_ne j m with rfl | hne
  · rfl
  have hfar : ∀ {x : ℝ}, s / 2 ≤ |x| → 1 / 4 ≤ (x / s) ^ 2 := fun {x} hx => by
    rw [← sq_abs, abs_div, abs_of_pos hs, div_pow, le_div_iff₀ (by positivity)]
    nlinarith
  have hjm : (1 : ℝ) ≤ |(j : ℝ) - m| := by
    rw [← Int.cast_sub, ← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hne)
  have htri : |(j : ℝ) - m| ≤ |t - m| + |t - j| := by
    rw [abs_sub_comm t j, add_comm]; exact abs_sub_le _ _ _
  have hj : |t - j| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
  rw [Skein.bend_eq_zero (hfar (by linarith)), Skein.bend_eq_zero (hfar (by linarith))]

lemma contDiff_crossingBump (hs : 0 < s) (hs' : s < 1) : ContDiff ℝ ∞ (crossingBump s) := by
  refine contDiff_iff_contDiffAt.2 fun t => ?_
  set m := ⌊t + 1 / 2⌋
  have h1 := Int.floor_le (t + 1 / 2)
  have h2 := Int.lt_floor_add_one (t + 1 / 2)
  refine (Skein.contDiff_bend.comp
    (((contDiff_id.sub (contDiff_const (c := (m : ℝ)))).div_const s).pow 2)).contDiffAt
    |>.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_lt ((continuous_id.sub continuous_const).abs) continuous_const).mem_nhds
    (show |t - m| < 1 - s / 2 from abs_lt.2 ⟨by linarith, by linarith⟩)] with u hu
  exact crossingBump_eq hs hs'.le (le_of_lt hu)

lemma crossingBump_add_int (s t : ℝ) (k : ℤ) : crossingBump s (t + k) = crossingBump s t := by
  simp only [crossingBump, show t + k + 1 / 2 = t + 1 / 2 + k by ring, Int.floor_add_intCast]
  congr 3
  push_cast
  ring

namespace IsTransversal

variable (hb : IsTransversal K ε c θ b)
include hb

lemma add_int (t : ℝ) (m : ℤ) : b (t + m) = b t + ((K * m : ℝ), (m : ℝ), 0) := by
  induction m using Int.induction_on with
  | zero => simp
  | succ i ih =>
    push_cast at ih ⊢
    rw [← add_assoc, hb.add_one, ih, add_assoc]
    simp [mul_add]
  | pred i ih =>
    push_cast at ih ⊢
    have e := hb.add_one (t + (-(i : ℝ) - 1))
    rw [show t + (-(i : ℝ) - 1) + 1 = t + -(i : ℝ) by ring, ih] at e
    rw [← sub_eq_iff_eq_add.2 e, add_sub_assoc]
    simp [mul_sub]

/-- The knot near a crossing. -/
lemma eq_of_near {t : ℝ} {m : ℤ} (h : |t - m| < 2 * ε) : b t = (c + K * m, t, θ) := by
  rw [show t = t - m + m by ring, hb.add_int, hb.cross _ h]
  simp

lemma time_mem (hε : 0 < ε) : θ ∈ Icc (3 / 20 : ℝ) (9 / 20) := by
  have := hb.knot.time_mem 0
  rwa [hb.cross 0 (by simpa using hε)] at this

end IsTransversal

variable (hb : IsTransversal K ε c θ b) (hf : IsTurn ε f) (hε : 0 < ε) (hε' : ε ≤ 1 / 8)
include hf hε hε'

/-- Between the windows the turned curve is a shift of the knot by whole turns. -/
lemma turnedCurve_of_off {t : ℝ} (h : ∀ m : ℤ, ε < |t - m|) :
    ∃ j : ℤ, ∀ᶠ u in 𝓝 t, turnedCurve κ ε f b u = b u + (((κ * j : ℤ) : ℝ), 0, 0) := by
  obtain ⟨j, hj, hg⟩ := hf.exists_int_of_off h
  refine ⟨j, ?_⟩
  have hopen : IsOpen {u : ℝ | |u - ⌊t + 1 / 2⌋| < 1 - ε ∧ ε < |u - ⌊t + 1 / 2⌋|} :=
    (isOpen_lt ((continuous_id.sub continuous_const).abs) continuous_const).inter
      (isOpen_lt continuous_const ((continuous_id.sub continuous_const).abs))
  set m := ⌊t + 1 / 2⌋
  have h1 := Int.floor_le (t + 1 / 2)
  have h2 := Int.lt_floor_add_one (t + 1 / 2)
  have ht : |t - m| < 1 - ε := abs_lt.2 ⟨by linarith, by linarith⟩
  have hsame : ∀ g, IsTurn ε g → ∀ᶠ u in 𝓝 t, risingLift g u = risingLift g t := by
    intro g hg
    rcases lt_abs.1 (h m) with a | a
    · filter_upwards [Ioo_mem_nhds (show (m : ℝ) + ε < t by linarith)
        (show t < m + (1 - ε) by linarith [(abs_lt.1 ht).2])] with u hu
      rw [hg.risingLift_eq (by linarith) (abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩),
        hg.risingLift_eq (by linarith) ht.le, hg.after _ (by linarith [hu.1]),
        hg.after _ a.le]
    · filter_upwards [Ioo_mem_nhds (show (m : ℝ) - (1 - ε) < t by linarith [(abs_lt.1 ht).1])
        (show t < m - ε by linarith)] with u hu
      rw [hg.risingLift_eq (by linarith) (abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩),
        hg.risingLift_eq (by linarith) ht.le, hg.before _ (by linarith [hu.2]),
        hg.before _ (by linarith)]
  filter_upwards [hsame f hf, hsame _ (isTurn_windowStep hε)] with u hu hu'
  rw [turnedCurve, hu, hu', hj, hg _ (isTurn_windowStep hε), sub_self]
  push_cast
  rfl

include hb

/-- In a window the turned curve runs up by its height and along by its share. -/
lemma turnedCurve_of_near {t : ℝ} {m : ℤ} (h : |t - m| < 2 * ε) :
    turnedCurve κ ε f b t = (c + κ * f (t - m) + ((K + κ) * m : ℝ),
      (t - m) + windowStep ε (t - m) - f (t - m) + m, θ) := by
  rw [turnedCurve, hb.eq_of_near h, hf.risingLift_eq (by linarith) (m := m) (by linarith),
    (isTurn_windowStep hε).risingLift_eq (by linarith) (m := m) (by linarith)]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> ring

omit hf hε hε' in
lemma turnedCurve_add_one (t : ℝ) :
    turnedCurve κ ε f b (t + 1) = turnedCurve κ ε f b t + (((K + κ : ℤ) : ℝ), 1, 0) := by
  have := risingLift_add_int f t 1
  have := risingLift_add_int (windowStep ε) t 1
  simp only [turnedCurve, hb.add_one, Int.cast_one] at *
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [*] <;> ring

lemma contDiff_turnedCurve : ContDiff ℝ ∞ (turnedCurve κ ε f b) :=
  hb.knot.smooth.add ((contDiff_const.mul (hf.contDiff_risingLift (by linarith))).prodMk
    ((((isTurn_windowStep hε).contDiff_risingLift (by linarith)).sub
      (hf.contDiff_risingLift (by linarith))).prodMk contDiff_const))

omit hb hf hε hε' in
lemma time_turnedCurve (t : ℝ) : (turnedCurve κ ε f b t).2.2 = (b t).2.2 := by
  simp [turnedCurve]

/-- The turned curve is a knot in straight coordinates. -/
theorem isStraightKnot_turnedCurve (hκ : κ = 1 ∨ κ = -1) :
    IsStraightKnot (turnedCurve κ ε f b) := by
  have hκ' : (κ : ℝ) ≠ 0 := by rcases hκ with rfl | rfl <;> norm_num
  have hmono : StrictMono fun t => t + windowStep ε t := fun x y hxy =>
    add_lt_add_of_lt_of_le hxy (step_mono (by linarith) hxy.le)
  have near : ∀ {t : ℝ} {m : ℤ}, |t - m| ≤ ε → |t - m| < 2 * ε := fun h => by linarith
  have small : ∀ {x : ℝ} {k : ℤ}, |x + k| ≤ ε → |x| ≤ ε → k = 0 := fun {x k} h h' => by
    have : |(k : ℝ)| < 1 := by
      calc |(k : ℝ)| = |x + k - x| := by ring_nf
        _ ≤ |x + k| + |x| := abs_sub _ _
        _ < 1 := by linarith
    rw [← Int.cast_abs] at this
    have : |k| < 1 := by exact_mod_cast this
    exact Int.abs_lt_one_iff.1 this
  have off_band : ∀ {t : ℝ}, (∀ m : ℤ, ε < |t - m|) → ∀ (j l : ℤ),
      turnedCurve κ ε f b t = b t + (((κ * j : ℤ) : ℝ), 0, 0) →
      ε < |(turnedCurve κ ε f b t).2.1 - l| := fun {t} h j l e => by
    refine not_le.1 fun hle => ?_
    rw [e] at hle
    obtain ⟨m, hm⟩ := hb.band t l (by simpa using hle)
    exact (h m).not_ge hm
  refine ⟨contDiff_turnedCurve hb hf hε hε', fun t => by
      rw [time_turnedCurve]; exact hb.knot.time_mem t,
    fun t => ⟨K + κ, 1, by rw [turnedCurve_add_one hb, Int.cast_one]⟩,
    fun p q e => ?_, fun t => ?_⟩
  · obtain ⟨i, j, e⟩ := e
    by_cases hp : ∃ m : ℤ, |p - m| ≤ ε <;> by_cases hq : ∃ m : ℤ, |q - m| ≤ ε
    · obtain ⟨mp, hmp⟩ := hp
      obtain ⟨mq, hmq⟩ := hq
      have b1 := hf.band _ hmp
      have b2 := hf.band _ hmq
      rw [turnedCurve_of_near hb hf hε hε' (near hmp),
        turnedCurve_of_near hb hf hε hε' (near hmq)] at e
      simp only [Prod.mk_add_mk, Prod.mk.injEq, add_zero, and_true] at e
      obtain ⟨e1, e2⟩ := e
      have hk : mq + j - mp = 0 := small (x := q - mq + windowStep ε (q - mq) - f (q - mq))
        (by
          refine le_of_eq_of_le ?_ b1
          congr 1
          push_cast
          linarith) b2
      have ew : p - mp + windowStep ε (p - mp) - f (p - mp) =
          q - mq + windowStep ε (q - mq) - f (q - mq) := by
        have : ((mq + j - mp : ℤ) : ℝ) = 0 := by exact_mod_cast hk
        push_cast at this
        linarith
      obtain ⟨d, hd⟩ : ∃ d : ℤ, f (p - mp) - f (q - mq) = d := by
        rcases hκ with rfl | rfl
        · exact ⟨i + (K + 1) * (mq - mp), by push_cast at e1 ⊢; linarith⟩
        · exact ⟨-(i + (K + -1) * (mq - mp)), by push_cast at e1 ⊢; linarith⟩
      obtain ⟨f0, f1⟩ := hf.mem (p - mp)
      obtain ⟨g0, g1⟩ := hf.mem (q - mq)
      have d1 : d ≤ 1 := by
        have : (d : ℝ) ≤ 1 := by linarith
        exact_mod_cast this
      have d2 : -1 ≤ d := by
        have : (-1 : ℝ) ≤ d := by linarith
        exact_mod_cast this
      obtain rfl | rfl | rfl : d = -1 ∨ d = 0 ∨ d = 1 := by omega
      · have := hf.zero (p - mp) (by push_cast at hd; linarith)
        have := hf.one (q - mq) (by push_cast at hd; linarith)
        push_cast at hd
        linarith
      · refine ⟨mq - mp, ?_⟩
        push_cast at hd
        have := hmono.injective (show (p - mp) + windowStep ε (p - mp) =
          (q - mq) + windowStep ε (q - mq) by linarith)
        push_cast
        linarith
      · have := hf.one (p - mp) (by push_cast at hd; linarith)
        have := hf.zero (q - mq) (by push_cast at hd; linarith)
        push_cast at hd
        linarith
    · push Not at hq
      obtain ⟨mp, hmp⟩ := hp
      obtain ⟨jq, hjq⟩ := turnedCurve_of_off (κ := κ) (b := b) hf hε hε' hq
      refine absurd ?_ (off_band hq jq (mp - j) hjq.self_of_nhds).not_ge
      have e2 := congrArg (fun x : ℝ × ℝ × ℝ => x.2.1) e
      rw [turnedCurve_of_near hb hf hε hε' (near hmp)] at e2
      simp only [Prod.fst_add, Prod.snd_add] at e2
      refine le_of_eq_of_le ?_ (hf.band _ hmp)
      congr 1
      push_cast
      linarith
    · push Not at hp
      obtain ⟨mq, hmq⟩ := hq
      obtain ⟨jp, hjp⟩ := turnedCurve_of_off (κ := κ) (b := b) hf hε hε' hp
      refine absurd ?_ (off_band hp jp (mq + j) hjp.self_of_nhds).not_ge
      have e2 := congrArg (fun x : ℝ × ℝ × ℝ => x.2.1) e
      rw [turnedCurve_of_near hb hf hε hε' (near hmq)] at e2
      simp only [Prod.fst_add, Prod.snd_add] at e2
      refine le_of_eq_of_le ?_ (hf.band _ hmq)
      congr 1
      push_cast
      linarith
    · push Not at hp hq
      obtain ⟨jp, hjp⟩ := turnedCurve_of_off (κ := κ) (b := b) hf hε hε' hp
      obtain ⟨jq, hjq⟩ := turnedCurve_of_off (κ := κ) (b := b) hf hε hε' hq
      rw [hjp.self_of_nhds, hjq.self_of_nhds] at e
      refine hb.knot.injective p q ⟨κ * jq + i - κ * jp, j, ?_⟩
      have e1 := congrArg (fun x : ℝ × ℝ × ℝ => x.1) e
      have e2 := congrArg (fun x : ℝ × ℝ × ℝ => x.2.1) e
      have e3 := congrArg (fun x : ℝ × ℝ × ℝ => x.2.2) e
      simp only [Prod.fst_add, Prod.snd_add, add_zero] at e1 e2 e3
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
        simp only [Prod.fst_add, Prod.snd_add, add_zero] <;> push_cast at * <;> linarith
  · by_cases h : ∃ m : ℤ, |t - m| ≤ ε
    · obtain ⟨m, hm⟩ := h
      have he : turnedCurve κ ε f b =ᶠ[𝓝 t] fun u => (c + κ * f (u - m) + ((K + κ) * m : ℝ),
          (u - m) + windowStep ε (u - m) - f (u - m) + m, θ) := by
        filter_upwards [(isOpen_lt ((continuous_id.sub continuous_const).abs)
          continuous_const).mem_nhds (near hm)] with u hu
        exact turnedCurve_of_near hb hf hε hε' hu
      have hF : HasDerivAt (fun u => f (u - m)) (deriv f (t - m)) t :=
        (hf.smooth.differentiable (by simp) _).hasDerivAt.comp_sub_const t (m : ℝ)
      have hS : HasDerivAt (fun u => windowStep ε (u - m)) (deriv (windowStep ε) (t - m)) t :=
        ((contDiff_step _ _).differentiable (by simp) _).hasDerivAt.comp_sub_const t (m : ℝ)
      have hd : HasDerivAt (fun u => (c + κ * f (u - m) + ((K + κ) * m : ℝ),
          (u - m) + windowStep ε (u - m) - f (u - m) + m, θ)) ((κ : ℝ) * deriv f (t - m),
          1 + deriv (windowStep ε) (t - m) - deriv f (t - m), 0) t :=
        (((hF.const_mul (κ : ℝ)).const_add c).add_const _).prodMk
          ((((((hasDerivAt_id t).sub_const (m : ℝ)).add hS).sub hF).add_const _).prodMk
            (hasDerivAt_const t θ))
      rw [he.deriv_eq, hd.deriv]
      by_contra hh
      push Not at hh
      obtain ⟨h1, h2⟩ := hh
      have hf0 : deriv f (t - m) = 0 := (mul_eq_zero.1 h1).resolve_left hκ'
      rw [hf0, sub_zero] at h2
      linarith [(step_mono (show -(ε / 2) < ε / 2 by linarith)).deriv_nonneg (x := t - m),
        show deriv (windowStep ε) (t - m) = deriv (step (-(ε / 2)) (ε / 2)) (t - m) from rfl]
    · push Not at h
      obtain ⟨j, hj⟩ := turnedCurve_of_off (κ := κ) (b := b) hf hε hε' h
      rw [Filter.EventuallyEq.deriv_eq hj, deriv_add_const]
      exact hb.knot.moving t

/-- Shifted by `0` or by half a turn round the inner circle the turned curve avoids the sides if
the knot does. -/
theorem avoidsSides_turnedCurve {w₀ : ℝ} (hw : w₀ = 0 ∨ w₀ = 1 / 2)
    (hav : AvoidsSides fun t => b t + (0, w₀, 0)) :
    AvoidsSides fun t => turnedCurve κ ε f b t + (0, w₀, 0) := fun t k l => by
  dsimp only
  by_cases h : ∃ m : ℤ, |t - m| ≤ ε
  · obtain ⟨m, hm⟩ := h
    rw [turnedCurve_of_near hb hf hε hε' (show |t - m| < 2 * ε by linarith)]
    obtain ⟨w1, w2⟩ := abs_le.1 (hf.band _ hm)
    have key : ∀ l : ℤ, ∀ q : ℝ, 1 / 8 < q → q < 7 / 8 →
        (t - m) + windowStep ε (t - m) - f (t - m) + m ≠ q + l := fun l q q0 q1 e => by
      have a1 : ((m - l : ℤ) : ℝ) < 1 := by push_cast; linarith
      have a2 : ((0 : ℤ) : ℝ) < ((m - l : ℤ) : ℝ) := by push_cast; linarith
      have : m - l < 1 := by exact_mod_cast a1
      have : 0 < m - l := by exact_mod_cast a2
      omega
    constructor <;> intro e <;> have e2 := congrArg Prod.snd e <;>
      simp only [Prod.snd_add, Prod.fst_add] at e2 <;> rcases hw with rfl | rfl
    · exact key l (1 / 4) (by norm_num) (by norm_num) (by linarith)
    · exact key (l - 1) (3 / 4) (by norm_num) (by norm_num) (by push_cast; linarith)
    · exact key l (3 / 4) (by norm_num) (by norm_num) (by linarith)
    · exact key l (1 / 4) (by norm_num) (by norm_num) (by linarith)
  · push Not at h
    obtain ⟨j, hj⟩ := turnedCurve_of_off (κ := κ) (b := b) hf hε hε' h
    rw [hj.self_of_nhds]
    refine ⟨fun e => ?_, fun e => ?_⟩
    · refine (hav t (k - κ * j) l).1 ?_
      simp only [Prod.mk.injEq, Prod.fst_add, Prod.snd_add] at e ⊢
      push_cast at *
      exact ⟨by linarith [e.1], by linarith [e.2]⟩
    · refine (hav t (k - κ * j) l).2 ?_
      simp only [Prod.mk.injEq, Prod.fst_add, Prod.snd_add] at e ⊢
      push_cast at *
      exact ⟨by linarith [e.1], by linarith [e.2]⟩

/-- The turned curves up to periods: in the band the turn, outside it the knot. -/
lemma mem_periodShifts_turnedCurve {y : ℝ × ℝ × ℝ} :
    y ∈ periodShifts (range (turnedCurve κ ε f b)) ↔
      (∀ l : ℤ, ε < |y.2.1 + l|) ∧ y ∈ periodShifts (range b) ∨
      ∃ (k l : ℤ) (t : ℝ), |t| ≤ ε ∧ y.1 + k = c + κ * f t ∧
        y.2.1 + l = t + windowStep ε t - f t ∧ y.2.2 = θ := by
  constructor
  · rintro ⟨k, l, t, e⟩
    by_cases h : ∃ m : ℤ, |t - m| ≤ ε
    · obtain ⟨m, hm⟩ := h
      rw [turnedCurve_of_near hb hf hε hε' (by linarith)] at e
      simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, add_zero] at e
      refine .inr ⟨k - (K + κ) * m, l - m, t - m, hm, ?_, ?_, e.2.2.symm⟩ <;>
        push_cast <;> linarith [e.1, e.2.1]
    · push Not at h
      obtain ⟨j, hj⟩ := turnedCurve_of_off (κ := κ) (b := b) hf hε hε' h
      rw [hj.self_of_nhds] at e
      simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, add_zero] at e
      obtain ⟨e1, e2, e3⟩ := e
      push_cast at e1
      refine .inl ⟨fun l' => not_le.1 fun hle => ?_, k - κ * j, l, t, ?_⟩
      · obtain ⟨m, hm⟩ := hb.band t (l - l') (by
          rwa [show (b t).2.1 - ((l - l' : ℤ) : ℝ) = y.2.1 + l' by push_cast; linarith])
        exact (h m).not_ge hm
      · refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> linarith
  · rintro (⟨hy, k, l, t, e⟩ | ⟨k, l, t, ht, e1, e2, e3⟩)
    · simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, add_zero] at e
      obtain ⟨f1, f2, f3⟩ := e
      have h : ∀ m : ℤ, ε < |t - m| := fun m => not_le.1 fun hm => by
        have := congrArg (fun x : ℝ × ℝ × ℝ => x.2.1) (hb.eq_of_near (t := t) (m := m)
          (by linarith))
        simp only at this
        refine (hy (l - m)).not_ge (le_of_eq_of_le ?_ hm)
        congr 1
        push_cast
        linarith
      obtain ⟨j, hj⟩ := turnedCurve_of_off (κ := κ) (b := b) hf hε hε' h
      refine ⟨k + κ * j, l, t, ?_⟩
      rw [hj.self_of_nhds]
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> linarith
    · refine ⟨k, l, t, ?_⟩
      rw [turnedCurve_of_near hb hf hε hε' (m := 0) (by simp; linarith)]
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> linarith

omit hf

omit hε' in
/-- The knot up to periods: in the band a vertical segment. -/
lemma mem_periodShifts_transversal {y : ℝ × ℝ × ℝ} :
    y ∈ periodShifts (range b) ↔ (∀ l : ℤ, ε < |y.2.1 + l|) ∧ y ∈ periodShifts (range b) ∨
      ∃ k l : ℤ, |y.2.1 + l| ≤ ε ∧ y.1 + k = c ∧ y.2.2 = θ := by
  constructor
  · intro hy
    by_cases h : ∀ l : ℤ, ε < |y.2.1 + l|
    · exact .inl ⟨h, hy⟩
    push Not at h
    obtain ⟨l', hl'⟩ := h
    obtain ⟨k, l, t, e⟩ := hy
    obtain ⟨m, hm⟩ := hb.band t (l - l') (by
      rw [e]
      simp only [Prod.fst_add, Prod.snd_add]
      rwa [show y.2.1 + l - ((l - l' : ℤ) : ℝ) = y.2.1 + l' by push_cast; ring])
    rw [hb.eq_of_near (m := m) (by linarith)] at e
    simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, add_zero] at e
    exact .inr ⟨k - K * m, l', hl', by push_cast; linarith [e.1], e.2.2.symm⟩
  · rintro (⟨-, h⟩ | ⟨k, l, hl, e1, e3⟩)
    · exact h
    · refine ⟨k, l, y.2.1 + l, ?_⟩
      rw [hb.cross _ (by linarith)]
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> linarith

end Canon.PretzelTwoThree

end
