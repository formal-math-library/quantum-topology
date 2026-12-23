/-
Loops that show a crossing in a narrow window, in logarithmic radii.
-/
import Canon.Lemmas.Homfly.Annulus.CrossingWindow
import Canon.Lemmas.SkeinStructure.AnnulusClosure.Juxtapose
import Canon.Lemmas.SkeinStructure.CrossingWindow.Chart
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# A narrow window in logarithmic radii

The windows of a crossing and of its smoothing are narrowed by a scale, and the radii are replaced
by `1` plus their logarithms, which makes them affine in the coordinate across the window.  The
bands of these loops, of a width proportional to the scale, are the closed braids.

## Main definitions

* `SkeinStructure.AnnulusClosure.crossLeft`, `crossRight`, `smoothLeft`, `smoothRight`: the
  narrow windows.
* `SkeinStructure.AnnulusClosure.logR`: the loop in logarithmic radii.

## Main results

* `SkeinStructure.AnnulusClosure.isWidth_window`: the width of the bands is good.
* `SkeinStructure.AnnulusClosure.closure_eq_mk_window`: the bands are the closed braids.
-/

noncomputable section

namespace SkeinStructure.AnnulusClosure

open Set Braid Braid.ClosedBraid Skein Homfly AnnulusLoop
open scoped Manifold ContDiff

variable {n : ℕ}

/-! ### Narrow windows -/

/-- The scale of the window: the chart of a crossing, shrunk by it, lies between the two slots. -/
def scale (n : ℕ) : ℝ :=
  1 / (((n : ℝ) + 1) * (CrossingWindow.radius + 2))

/-- The scale is positive. -/
theorem scale_pos (n : ℕ) : 0 < scale n := by
  have := CrossingWindow.six_le_radius
  unfold scale
  positivity

/-- The shrunk chart is at most `1` wide. -/
theorem scale_mul_le (n : ℕ) : scale n * (CrossingWindow.radius + 2) ≤ 1 := by
  have := CrossingWindow.six_le_radius
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [scale, div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
  exact le_mul_of_one_le_left (by linarith) (by linarith)

/-- The scale is at most `1`. -/
theorem scale_le_one (n : ℕ) : scale n ≤ 1 := by
  have := CrossingWindow.six_le_radius
  nlinarith [scale_mul_le n, scale_pos n]

/-- The scale is small against the number of slots. -/
theorem scale_mul_lt (n : ℕ) : scale n * n < 1 := by
  have := CrossingWindow.six_le_radius
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [scale, div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]
  nlinarith

/-- The path of the slot `i` through a narrow crossing, below the other one for `b = true`. -/
def crossLeft (μ : ℝ) (b : Bool) (u : ℝ) : ℝ × ℝ :=
  (-hold u, -(crossSign b * hill (u / μ)))

/-- The path of the slot `i + 1` through a narrow crossing. -/
def crossRight (μ : ℝ) (b : Bool) (u : ℝ) : ℝ × ℝ :=
  (hold u, crossSign b * hill (u / μ))

/-- The path of the slot `i` through a narrow smoothing. -/
def smoothLeft (μ u : ℝ) : ℝ × ℝ :=
  (hold (μ * smoothAbs (u / μ)), 0)

/-- The path of the slot `i + 1` through a narrow smoothing. -/
def smoothRight (μ u : ℝ) : ℝ × ℝ :=
  (-hold (μ * smoothAbs (u / μ)), 0)

/-- A number below `7` and an argument bound the bent identity from below. -/
theorem le_hold {c u : ℝ} (hc : c ≤ 7) (h : c ≤ u) (h0 : 0 ≤ c) : c ≤ hold u := by
  rcases le_total u 7 with hu | hu
  · rwa [hold_of_abs_le (abs_le.2 ⟨by linarith, hu⟩)]
  rcases le_total u 10 with hu' | hu'
  · rw [hold, Real.smoothTransition.zero_of_nonpos (x := (-u - 7) / 3) (by linarith)]
    nlinarith [Real.smoothTransition.nonneg ((u - 7) / 3),
      Real.smoothTransition.le_one ((u - 7) / 3)]
  · rw [hold_of_le hu']
    linarith

variable {μ : ℝ}

/-- Away from the narrow window its hill vanishes. -/
theorem hill_div_eq_zero (hμ : 0 < μ) {u : ℝ} (h : μ ≤ |u|) : hill (u / μ) = 0 :=
  hill_of_one_le (by rwa [abs_div, abs_of_pos hμ, one_le_div hμ])

/-- Away from the narrow smoothing its rounded absolute value is the absolute value. -/
theorem mul_smoothAbs_div (hμ : 0 < μ) {u : ℝ} (h : 3 / 2 * μ ≤ |u|) :
    μ * smoothAbs (u / μ) = |u| := by
  rw [smoothAbs_eq_abs_of_le (by rwa [abs_div, abs_of_pos hμ, le_div_iff₀ hμ]), abs_div,
    abs_of_pos hμ, mul_div_cancel₀ _ hμ.ne']

/-- The narrow crossing is a window that exchanges the slots. -/
theorem isWindow_crossScaled (hμ : 0 < μ) (hμ1 : μ ≤ 1) (b : Bool) :
    IsWindow (crossLeft μ b) (crossRight μ b) true where
  smooth_left :=
    contDiff_hold.neg.prodMk (contDiff_const.mul (contDiff_hill.comp (contDiff_id.div_const μ))).neg
  smooth_right :=
    contDiff_hold.prodMk (contDiff_const.mul (contDiff_hill.comp (contDiff_id.div_const μ)))
  abs_left u := by simpa [crossLeft] using abs_hold_le u
  abs_right u := by simpa [crossRight] using abs_hold_le u
  ne u he := by
    simp only [crossLeft, crossRight, Prod.mk.injEq] at he
    have h0 : hold u = 0 := by linarith [he.1]
    rcases lt_trichotomy u 0 with h | rfl | h
    · have := (hold_mem_of_pos (neg_pos.2 h)).1
      rw [hold_neg] at this
      linarith
    · rw [zero_div, hill_zero] at he
      cases b <;> simp [crossSign] at he <;> linarith [he.2]
    · linarith [(hold_mem_of_pos h).1]
  start u hu := by
    have h1 := hold_of_le (show (10 : ℝ) ≤ -u by linarith)
    rw [hold_neg] at h1
    have h2 := hill_div_eq_zero hμ (u := u) (by rw [abs_of_neg] <;> linarith)
    simp [crossLeft, crossRight, h2, show hold u = -10 by linarith]
  stop u hu := by
    have h2 := hill_div_eq_zero hμ (u := u) (by rw [abs_of_pos] <;> linarith)
    simp [crossLeft, crossRight, h2, hold_of_le hu]

/-- The narrow smoothing is a window that keeps the slots. -/
theorem isWindow_smoothScaled (hμ : 0 < μ) (hμ1 : μ ≤ 1) :
    IsWindow (smoothLeft μ) (smoothRight μ) false where
  smooth_left := (contDiff_hold.comp
    (contDiff_const.mul (contDiff_smoothAbs.comp (contDiff_id.div_const μ)))).prodMk contDiff_const
  smooth_right := (contDiff_hold.comp
    (contDiff_const.mul (contDiff_smoothAbs.comp (contDiff_id.div_const μ)))).neg.prodMk
      contDiff_const
  abs_left u := abs_hold_le _
  abs_right u := by simpa [smoothRight] using abs_hold_le (μ * smoothAbs (u / μ))
  ne u he := by
    simp only [smoothLeft, smoothRight, Prod.mk.injEq, and_true] at he
    linarith [(hold_mem_of_pos (mul_pos hμ (smoothAbs_pos (u / μ)))).1]
  start u hu := by
    rw [smoothLeft, smoothRight,
      mul_smoothAbs_div hμ (by rw [abs_of_neg] <;> linarith),
      hold_of_le (by rw [abs_of_neg] <;> linarith)]
    exact ⟨rfl, rfl⟩
  stop u hu := by
    rw [smoothLeft, smoothRight,
      mul_smoothAbs_div hμ (by rw [abs_of_pos] <;> linarith),
      hold_of_le (by rw [abs_of_pos] <;> linarith)]
    exact ⟨rfl, rfl⟩

variable {i : Fin (n - 1)} {v : List (Fin (n - 1) × Bool)}

/-- The narrow smoothing followed by a word reads the word. -/
theorem readsOn_smoothScaled (hμ : 0 < μ) (hμ1 : μ ≤ 1) :
    ReadsOn (winR i v (smoothLeft μ) (smoothRight μ) false)
      (winZ i v (smoothLeft μ) (smoothRight μ) false) v (Equiv.refl (Fin n)) 0 (2 * Real.pi) := by
  have hW := isWindow_smoothScaled hμ hμ1
  refine ReadsOn.extend_left Real.pi_pos.le (fun θ hθ a a' hlt => ?_) (readsOn_win hW)
  rw [(win_of_mem_Icc hW a hθ).1, (win_of_mem_Icc hW a' hθ).1]
  refine radius_lt hW hlt fun _ _ => ?_
  have := (hold_mem_of_pos (mul_pos hμ (smoothAbs_pos (winTime θ / μ)))).1
  simp only [smoothLeft, smoothRight]
  linarith

/-- The narrow crossing followed by a word reads the letter and the word. -/
theorem readsOn_crossScaled (hμ : 0 < μ) (hμ1 : μ ≤ 1) (b : Bool) :
    ReadsOn (winR i v (crossLeft μ b) (crossRight μ b) true)
      (winZ i v (crossLeft μ b) (crossRight μ b) true) ((i, b) :: v) (Equiv.refl (Fin n)) 0
      (2 * Real.pi) := by
  have hπ := Real.pi_pos
  have hW := isWindow_crossScaled hμ hμ1 b
  have hl : winAngle (-(μ / 2)) < winAngle (μ / 2) := by unfold winAngle; nlinarith
  have hl0 : (0 : ℝ) < winAngle (-(μ / 2)) := by unfold winAngle; nlinarith
  have hl1 : winAngle (μ / 2) < Real.pi := by unfold winAngle; nlinarith
  have hr : ∀ a : Fin n, ∀ θ ∈ Icc (0 : ℝ) Real.pi,
      winR i v (crossLeft μ b) (crossRight μ b) true a θ =
        (slotPos i (crossLeft μ b) (crossRight μ b) a (winTime θ)).1 := fun a θ hθ =>
    (win_of_mem_Icc hW a hθ).1
  refine ⟨winAngle (-(μ / 2)), winAngle (μ / 2), hl0, hl, by linarith,
      ?_, ?_, ReadsOn.extend_left hl1.le ?_ (readsOn_win hW)⟩
  · intro θ hθ a a' hlt
    rw [hr a θ ⟨hθ.1, by linarith [hθ.2]⟩, hr a' θ ⟨hθ.1, by linarith [hθ.2]⟩]
    refine radius_lt hW hlt fun _ _ => ?_
    have hu := winTime_le_winTime hθ.2
    rw [winTime_winAngle] at hu
    have := (hold_mem_of_pos (show (0 : ℝ) < -winTime θ by linarith)).1
    rw [hold_neg] at this
    simp only [crossLeft, crossRight]
    linarith
  · intro θ hθ
    have hθ' : θ ∈ Icc (0 : ℝ) Real.pi := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    refine ⟨fun a a' hlt hn => ?_, fun a a' ha ha' => ?_⟩
    · rw [hr a θ hθ', hr a' θ hθ']
      exact radius_lt hW hlt fun e e' => absurd ⟨e, e'⟩ hn
    · rw [(win_of_mem_Icc hW a hθ').2, (win_of_mem_Icc hW a' hθ').2,
        slotPos_left i _ _ (show (a : ℕ) = i from ha),
        slotPos_right i _ _ (show (a' : ℕ) = i + 1 from ha')]
      have hu := winTime_le_winTime hθ.1
      have hu' := winTime_le_winTime hθ.2
      rw [winTime_winAngle] at hu hu'
      have hd : |winTime θ / μ| ≤ 1 / 2 := by
        rw [abs_div, abs_of_pos hμ, div_le_iff₀ hμ, abs_le]
        constructor <;> linarith
      have hpos : 0 < hill (winTime θ / μ) := Real.smoothTransition.pos_of_pos (by
        nlinarith [abs_le.1 hd])
      cases b <;> simp [crossLeft, crossRight, crossSign] <;> linarith
  · intro θ hθ a a' hlt
    have hθ' : θ ∈ Icc (0 : ℝ) Real.pi := ⟨by linarith [hθ.1], hθ.2⟩
    rw [hr a θ hθ', hr a' θ hθ']
    have hu := winTime_le_winTime hθ.1
    rw [winTime_winAngle] at hu
    have hpos := (hold_mem_of_pos (show (0 : ℝ) < winTime θ by linarith)).1
    have hlt' : BraidGroup.adjSwap n i a < BraidGroup.adjSwap n i a' := hlt
    by_cases hflip : (a : ℕ) = i + 1 ∧ (a' : ℕ) = i
    · rw [slotPos_right i _ _ hflip.1, slotPos_left i _ _ hflip.2]
      refine winRadius_strictMono i ?_
      simp only [crossLeft, crossRight]
      linarith
    · have hord : a < a' := by
        rw [Fin.lt_def] at hlt' ⊢
        rw [adjSwap_val i a, adjSwap_val i a'] at hlt'
        split_ifs at hlt' <;> omega
      refine radius_lt hW hord fun e e' => ?_
      exact absurd hlt' (by
        rw [Fin.lt_def, adjSwap_val_left i e, adjSwap_val_right i e']
        omega)

/-! ### Logarithmic radii -/

/-- The loop of a window in logarithmic radii. -/
def logR (i : Fin (n - 1)) (v : List (Fin (n - 1) × Bool)) (P Q : ℝ → ℝ × ℝ) (b : Bool)
    (a : Fin n) (θ : ℝ) : ℝ :=
  1 + Real.log (winR i v P Q b a θ)

/-- The slope of the logarithmic radius across the two slots. -/
def winSlope (i : Fin (n - 1)) : ℝ :=
  (Real.log ((n : ℝ) - i) - Real.log ((n : ℝ) - i - 1)) / 20

/-- The logarithmic radius in the middle between the two slots. -/
def winCentre (i : Fin (n - 1)) : ℝ :=
  1 + (Real.log ((n : ℝ) - i) + Real.log ((n : ℝ) - i - 1)) / 2

/-- The slope is positive. -/
theorem winSlope_pos (i : Fin (n - 1)) : 0 < winSlope i := by
  have := log_inner_lt i
  unfold winSlope
  linarith

/-- The slope is at most `1`. -/
theorem winSlope_le_one (i : Fin (n - 1)) : winSlope i ≤ 1 := by
  have h1 := one_le_inner i
  have h := Real.log_le_sub_one_of_pos
    (show 0 < ((n : ℝ) - i) / ((n : ℝ) - i - 1) from div_pos (by linarith) (by linarith))
  rw [Real.log_div (by linarith) (by linarith)] at h
  have h2 : ((n : ℝ) - i) / ((n : ℝ) - i - 1) ≤ 2 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  unfold winSlope
  linarith

/-- The logarithmic radius is affine across the window. -/
theorem one_add_log_winRadius (i : Fin (n - 1)) (w : ℝ) :
    1 + Real.log (winRadius i w) = winCentre i + winSlope i * w := by
  rw [winRadius, Real.log_exp, winCentre, winSlope]
  ring

variable {P Q : ℝ → ℝ × ℝ} {b : Bool}

/-- The radii of a window followed by a word lie between `1` and the number of strands. -/
theorem winR_mem (h : IsWindow P Q b) (a : Fin n) (θ : ℝ) :
    winR i v P Q b a θ ∈ Icc (1 : ℝ) n := by
  obtain ⟨θ₀, hθ₀, q, rfl⟩ : ∃ θ₀ ∈ Icc 0 (2 * Real.pi), ∃ q : ℤ, θ = θ₀ + q * (2 * Real.pi) := by
    obtain ⟨q, hq⟩ : ∃ q : ℤ, θ - q * (2 * Real.pi) ∈ Ico (0 : ℝ) (2 * Real.pi) :=
      ⟨⌊θ / (2 * Real.pi)⌋, Int.sub_floor_div_mul_nonneg θ Real.two_pi_pos,
        Int.sub_floor_div_mul_lt θ Real.two_pi_pos⟩
    exact ⟨_, Ico_subset_Icc_self hq, q, by ring⟩
  rw [(LoopBands.add_turns (isConfLoop_win h) a θ₀ q).1]
  set c := ((strandPerm v * endPerm i b) ^ q) a
  rcases le_total θ₀ Real.pi with hθ | hθ
  · rw [(win_of_mem_Icc h c ⟨hθ₀.1, hθ⟩).1]
    have hin := one_le_inner i
    by_cases h₀ : (c : ℕ) = i
    · rw [slotPos_left i P Q h₀]
      exact ⟨hin.trans (winRadius_mem i (h.abs_left _)).1,
        (winRadius_mem i (h.abs_left _)).2.trans (by simp)⟩
    by_cases h₁ : (c : ℕ) = i + 1
    · rw [slotPos_right i P Q h₁]
      exact ⟨hin.trans (winRadius_mem i (h.abs_right _)).1,
        (winRadius_mem i (h.abs_right _)).2.trans (by simp)⟩
    rw [slotPos_other i P Q h₀ h₁]
    have : ((c : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast c.isLt
    exact ⟨by linarith, by simp⟩
  · rw [(win_of_mem_Icc' h c ⟨hθ, hθ₀.2⟩).1]
    obtain ⟨h0, h1⟩ := strand_re_mem v (endPerm i b c)
      ((θ₀ - Real.pi) / (Real.pi / (v.length + 1)))
    exact ⟨by linarith, by linarith⟩

/-- Logarithmic radii are positive. -/
theorem logR_pos (h : IsWindow P Q b) (a : Fin n) (θ : ℝ) : 0 < logR i v P Q b a θ := by
  have := Real.log_nonneg (winR_mem (i := i) (v := v) h a θ).1
  unfold logR
  linarith

/-- In logarithmic radii the loop of a window is homotopic to the loop. -/
theorem confHomotopic_logR (h : IsWindow P Q b) :
    ConfHomotopic (strandPerm v * endPerm i b) (logR i v P Q b) (winZ i v P Q b)
      (winR i v P Q b) (winZ i v P Q b) := by
  have hc := isConfLoop_win (i := i) (v := v) h
  have hp : ∀ a θ, 0 < winR i v P Q b a θ := hc.pos
  refine (ConfHomotopic.of_pattern hc
    (fun a => contDiff_const.add ((hc.contDiff_r a).log fun θ => (hp a θ).ne')) hc.contDiff_z
    (logR_pos h) (fun a θ => by simp [hc.shift_r]) (fun a θ => hc.shift_z a θ)
    fun θ a c hac => ?_).symm
  by_cases hz : winZ i v P Q b a θ = winZ i v P Q b c θ
  · left
    have hr : winR i v P Q b a θ ≠ winR i v P Q b c θ := fun e => hac (hc.inj θ a c e hz)
    simp only [add_sub_add_left_eq_sub]
    exact mul_pos_of_strictMonoOn Real.strictMonoOn_log (hp a θ) (hp c θ) hr
  · exact Or.inr (mul_self_pos.2 (sub_ne_zero.2 hz))

/-- The loop in logarithmic radii is a loop of configurations. -/
theorem isConfLoop_logR (h : IsWindow P Q b) :
    IsConfLoop (strandPerm v * endPerm i b) (logR i v P Q b) (winZ i v P Q b) :=
  (confHomotopic_logR h).symm.isConfLoop_right

/-- Numbers of `(0, N]` with close logarithms are close. -/
theorem abs_sub_le_of_abs_log_sub_le {x y N c : ℝ} (hx : 0 < x) (hy : 0 < y) (hxN : x ≤ N)
    (hyN : y ≤ N) (h : |Real.log x - Real.log y| ≤ c) : |x - y| ≤ c * N := by
  wlog hxy : x ≤ y generalizing x y
  · rw [abs_sub_comm] at h ⊢
    exact this hy hx hyN hxN h (le_of_not_ge hxy)
  have hlog := Real.log_le_log hx hxy
  rw [abs_sub_comm, abs_of_nonneg (by linarith)] at h ⊢
  have h1 := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne', le_sub_iff_add_le, le_div_iff₀ hy] at h1
  calc y - x ≤ (Real.log y - Real.log x) * y := by linarith
    _ ≤ c * y := mul_le_mul_of_nonneg_right h hy.le
    _ ≤ c * N := mul_le_mul_of_nonneg_left hyN (by linarith)

/-- **A good width.**  If the two paths of a window are further apart than the scale wherever
their heights agree, the loop in logarithmic radii has the width `winSlope i * scale n / 2`. -/
theorem isWidth_window (h : IsWindow P Q b)
    (hsep : ∀ u, (P u).2 = (Q u).2 → scale n < |(P u).1 - (Q u).1|) :
    LoopBands.IsWidth (logR i v P Q b) (winZ i v P Q b) (winSlope i * scale n / 2) := by
  have hρ := winSlope_pos i
  refine ⟨by have := scale_pos n; positivity, fun θ a c hz hr => ?_⟩
  obtain ⟨θ₀, hθ₀, q, rfl⟩ : ∃ θ₀ ∈ Icc 0 (2 * Real.pi), ∃ q : ℤ, θ = θ₀ + q * (2 * Real.pi) := by
    obtain ⟨q, hq⟩ : ∃ q : ℤ, θ - q * (2 * Real.pi) ∈ Ico (0 : ℝ) (2 * Real.pi) :=
      ⟨⌊θ / (2 * Real.pi)⌋, Int.sub_floor_div_mul_nonneg θ Real.two_pi_pos,
        Int.sub_floor_div_mul_lt θ Real.two_pi_pos⟩
    exact ⟨_, Ico_subset_Icc_self hq, q, by ring⟩
  have hc := isConfLoop_win (i := i) (v := v) h
  rw [(LoopBands.add_turns hc a θ₀ q).2, (LoopBands.add_turns hc c θ₀ q).2] at hz
  simp only [logR, (LoopBands.add_turns hc a θ₀ q).1, (LoopBands.add_turns hc c θ₀ q).1,
    add_sub_add_left_eq_sub] at hr
  refine ((strandPerm v * endPerm i b) ^ q).injective ?_
  generalize ((strandPerm v * endPerm i b) ^ q) a = a' at hz hr ⊢
  generalize ((strandPerm v * endPerm i b) ^ q) c = c' at hz hr ⊢
  have hd : |winR i v P Q b a' θ₀ - winR i v P Q b c' θ₀| < 1 := by
    have ha := winR_mem (i := i) (v := v) h a' θ₀
    have hb := winR_mem (i := i) (v := v) h c' θ₀
    refine (abs_sub_le_of_abs_log_sub_le (by linarith [ha.1]) (by linarith [hb.1]) ha.2 hb.2
      hr).trans_lt ?_
    have := scale_mul_lt n
    have hn : 0 ≤ scale n * n := mul_nonneg (scale_pos n).le (Nat.cast_nonneg n)
    nlinarith [winSlope_le_one i]
  rcases le_total θ₀ Real.pi with hθ | hθ
  · set u := winTime θ₀
    simp only [fun k => (win_of_mem_Icc (v := v) (i := i) h k ⟨hθ₀.1, hθ⟩).1,
      fun k => (win_of_mem_Icc (v := v) (i := i) h k ⟨hθ₀.1, hθ⟩).2] at hz hr hd
    have hbad : ∀ k k' : Fin n, (k : ℕ) = i → (k' : ℕ) = i + 1 →
        (slotPos i P Q k u).2 = (slotPos i P Q k' u).2 →
        |Real.log (slotPos i P Q k u).1 - Real.log (slotPos i P Q k' u).1| ≤
          2 * (winSlope i * scale n / 2) → False := fun k k' hk hk' hz hr => by
      rw [slotPos_left i P Q hk, slotPos_right i P Q hk'] at hz hr
      simp only at hz hr
      rw [← add_sub_add_left_eq_sub _ _ (1 : ℝ), one_add_log_winRadius, one_add_log_winRadius,
        add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_pos hρ] at hr
      nlinarith [hsep u hz]
    have hfar : ∀ k k' : Fin n, k ≠ k' → (k : ℕ) ≠ i → (k : ℕ) ≠ i + 1 →
        1 ≤ |(slotPos i P Q k u).1 - (slotPos i P Q k' u).1| := fun k k' hne h₀ h₁ => by
      rw [slotPos_other i P Q h₀ h₁]
      have hcase : (k : ℕ) + 1 ≤ i ∨ (i : ℕ) + 2 ≤ k := by omega
      by_cases h₀' : (k' : ℕ) = i
      · rw [slotPos_left i P Q h₀']
        have := winRadius_mem i (h.abs_left u)
        rcases hcase with hk | hk
        · have : ((k : ℕ) : ℝ) + 1 ≤ ((i : ℕ) : ℝ) := by exact_mod_cast hk
          rw [abs_of_nonneg] <;> simp only <;> linarith
        · have : ((i : ℕ) : ℝ) + 2 ≤ ((k : ℕ) : ℝ) := by exact_mod_cast hk
          rw [abs_of_nonpos] <;> simp only <;> linarith
      by_cases h₁' : (k' : ℕ) = i + 1
      · rw [slotPos_right i P Q h₁']
        have := winRadius_mem i (h.abs_right u)
        rcases hcase with hk | hk
        · have : ((k : ℕ) : ℝ) + 1 ≤ ((i : ℕ) : ℝ) := by exact_mod_cast hk
          rw [abs_of_nonneg] <;> simp only <;> linarith
        · have : ((i : ℕ) : ℝ) + 2 ≤ ((k : ℕ) : ℝ) := by exact_mod_cast hk
          rw [abs_of_nonpos] <;> simp only <;> linarith
      rw [slotPos_other i P Q h₀' h₁']
      simp only [sub_sub_sub_cancel_left]
      rcases lt_or_gt_of_ne (fun e => hne (Fin.ext e) : (k : ℕ) ≠ k') with hl | hl
      · have : ((k : ℕ) : ℝ) + 1 ≤ ((k' : ℕ) : ℝ) := by exact_mod_cast hl
        rw [abs_of_nonneg] <;> linarith
      · have : ((k' : ℕ) : ℝ) + 1 ≤ ((k : ℕ) : ℝ) := by exact_mod_cast hl
        rw [abs_of_nonpos] <;> linarith
    by_contra hne
    by_cases h₀ : (a' : ℕ) = i
    · by_cases h₁ : (c' : ℕ) = i + 1
      · exact hbad a' c' h₀ h₁ hz hr
      · have := hfar c' a' (Ne.symm hne) (fun e => hne (Fin.ext (h₀.trans e.symm))) h₁
        rw [abs_sub_comm] at this
        linarith
    · by_cases h₁ : (a' : ℕ) = i + 1
      · by_cases h₀' : (c' : ℕ) = i
        · exact hbad c' a' h₀' h₁ hz.symm (by rwa [abs_sub_comm])
        · have := hfar c' a' (Ne.symm hne) h₀' fun e => hne (Fin.ext (h₁.trans e.symm))
          rw [abs_sub_comm] at this
          linarith
      · linarith [hfar a' c' hne h₀ h₁]
  · simp only [fun k => (win_of_mem_Icc' (v := v) (i := i) h k ⟨hθ, hθ₀.2⟩).1,
      fun k => (win_of_mem_Icc' (v := v) (i := i) h k ⟨hθ, hθ₀.2⟩).2] at hz hd
    refine (endPerm i b).injective (ClosedBraidBand.eq_of_strand_im_eq v (neg_injective hz) ?_)
    rwa [sub_sub_sub_cancel_left, abs_sub_comm] at hd

/-- The paths of a narrow crossing are apart. -/
theorem sep_cross (b : Bool) (u : ℝ)
    (h : (crossLeft (scale n) b u).2 = (crossRight (scale n) b u).2) :
    scale n < |(crossLeft (scale n) b u).1 - (crossRight (scale n) b u).1| := by
  have hμ := scale_pos n
  have h0 : hill (u / scale n) = 0 := by
    cases b <;> simp [crossLeft, crossRight, crossSign] at h <;> linarith
  have hu : scale n ≤ |u| := by
    refine not_lt.1 fun hlt => (Real.smoothTransition.pos_of_pos ?_).ne' h0
    have hd : |u / scale n| < 1 := by rwa [abs_div, abs_of_pos hμ, div_lt_one hμ]
    nlinarith [abs_lt.1 hd]
  have := scale_le_one n
  simp only [crossLeft, crossRight]
  rcases le_total 0 u with hu0 | hu0
  · rw [abs_of_nonneg hu0] at hu
    have := le_hold (by linarith) hu hμ.le
    rw [abs_of_nonpos] <;> linarith
  · rw [abs_of_nonpos hu0] at hu
    have := le_hold (by linarith) hu hμ.le
    rw [hold_neg] at this
    rw [abs_of_nonneg] <;> linarith

/-- The paths of a narrow smoothing are apart. -/
theorem sep_smooth (u : ℝ) : scale n < |(smoothLeft (scale n) u).1 - (smoothRight (scale n) u).1| :=
    by
  have hμ := scale_pos n
  have := le_hold (show scale n ≤ 7 by linarith [scale_le_one n])
    (le_mul_of_one_le_right hμ.le (one_le_smoothAbs (u / scale n))) hμ.le
  simp only [smoothLeft, smoothRight]
  rw [abs_of_nonneg] <;> linarith

variable {R : Type*} [CommRing R] (a z δ : R)

/-- The bands of the loop of a window in logarithmic radii are the closed braid of the word it
reads. -/
theorem closure_eq_mk_window (h : IsWindow P Q b) {w : List (Fin (n - 1) × Bool)}
    (hread : ReadsOn (winR i v P Q b) (winZ i v P Q b) w (Equiv.refl (Fin n)) 0 (2 * Real.pi))
    {ε : ℝ} (hε : LoopBands.IsWidth (logR i v P Q b) (winZ i v P Q b) ε) {m : ℕ}
    {f : Fin m → Fin n} (hf : LoopBands.IsBase (strandPerm v * endPerm i b) f) :
    FramedAnnulus.closure a z δ w = FramedSkein.mk (thickenedOrientation annulusOrientation) a z δ
      (fun c => LoopBands.band (strandPerm v * endPerm i b) (logR i v P Q b) (winZ i v P Q b) ε
          (f c))
      (LoopBands.isBandFamily (isConfLoop_logR h) hε hf) :=
  closure_eq_mk_band a z δ (isConfLoop_logR h) (confHomotopic_logR h) hread hε hf

end SkeinStructure.AnnulusClosure
