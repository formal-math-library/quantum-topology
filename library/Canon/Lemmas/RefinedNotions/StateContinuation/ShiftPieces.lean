import Canon.Lemmas.RefinedNotions.StateContinuation.CutOff
import Canon.Lemmas.RefinedNotions.StateContinuation.PhaseIntegral
import Canon.Lemmas.RefinedNotions.StateContinuation.StripExtension
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Algebra.Polynomial

/-!
# Splitting a function with a shift equation

A function `F` on the strip `0 < Im w < Q` with `F (w + iβ) = (1 - exp (2πβw)) F w` and the growth
of a quantum dilogarithm is the sum of three functions.  The first has the poles of `F` and decays
quickly to both sides, the second and the third are holomorphic on a wide strip and decay quickly to
the left and to the right.  So `exp (p x) F (x + ih)` decays for `0 < h`, `p + 2πh < πQ` and
`0 < p`, but each of the three functions needs only one of these conditions.

## Main definitions

* `RefinedNotions.StateContinuation.region`: the regions of decay of the three functions.

## Main results

* `RefinedNotions.StateContinuation.exists_pieces`
-/

noncomputable section

open Complex Filter Topology
open scoped Real

namespace RefinedNotions.StateContinuation

/-- The distances of the parameters `(p, h)` from the ends of the region of decay. -/
def edgeRate (Q : ℝ) (d : ℝ × ℝ) : Fin 3 → ℝ :=
  ![d.2, π * Q - d.1 - 2 * π * d.2, d.1]

/-- The region of decay of one piece: the parameters in a square with one positive distance. -/
def region (Q R : ℝ) (j : Fin 3) : Set (ℝ × ℝ) :=
  {d | 0 < edgeRate Q d j ∧ |d.1| < R ∧ |d.2| < R}

variable {Q : ℝ}

theorem continuous_edgeRate (Q : ℝ) (j : Fin 3) : Continuous fun d => edgeRate Q d j := by
  fin_cases j <;> simp [edgeRate] <;> fun_prop

theorem isOpen_region (Q R : ℝ) (j : Fin 3) : IsOpen (region Q R j) := by
  refine (isOpen_lt continuous_const (continuous_edgeRate Q j)).inter (IsOpen.inter ?_ ?_)
  · exact isOpen_lt (f := fun d : ℝ × ℝ => |d.1|) (by fun_prop) continuous_const
  · exact isOpen_lt (f := fun d : ℝ × ℝ => |d.2|) (by fun_prop) continuous_const

/-- The distances are affine. -/
theorem edgeRate_combination (Q : ℝ) (d e : ℝ × ℝ) {s t : ℝ} (h : s + t = 1) (j : Fin 3) :
    edgeRate Q (s • d + t • e) j = s * edgeRate Q d j + t * edgeRate Q e j := by
  obtain rfl : s = 1 - t := by linarith
  fin_cases j <;> simp [edgeRate]
  ring

theorem convex_region (Q R : ℝ) (j : Fin 3) : Convex ℝ (region Q R j) := by
  intro d hd e he s t hs ht hst
  refine ⟨?_, ?_, ?_⟩
  · rw [edgeRate_combination Q d e hst]
    rcases hs.eq_or_lt with rfl | hs'
    · obtain rfl : t = 1 := by linarith
      simpa using he.1
    · nlinarith [mul_pos hs' hd.1, mul_nonneg ht he.1.le]
  all_goals
    have key : ∀ x y : ℝ, |x| < R → |y| < R → |s * x + t * y| < R := fun x y hx hy =>
      abs_lt.2 (convex_Ioo (-R) R (abs_lt.1 hx) (abs_lt.1 hy) hs ht hst)
  · exact key _ _ hd.2.1 he.2.1
  · exact key _ _ hd.2.2 he.2.2

/-- A bound by exponentials on both sides gives exponential decay where the rates are negative. -/
theorem hasDecay_of_norm_le {D : Set (ℝ × ℝ)} {g : ℂ → ℂ} {l r : ℝ} (hD : IsOpen D)
    (hg : ∀ d ∈ D, ∀ x : ℝ, DifferentiableAt ℂ g (x + d.2 * I))
    (hl : ∀ d ∈ D, 0 < π * Q - d.1 - 2 * π * d.2 + r ∧ 0 < d.1 + l)
    (hb : ∀ d₀ ∈ D, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ d : ℝ × ℝ in 𝓝 d₀, ∀ x : ℝ, ‖g (x + d.2 * I)‖ ≤
      C * Real.exp (2 * π * max x 0 * (d.2 - Q / 2) - r * max x 0 - l * max (-x) 0)) :
    HasDecay D g := by
  refine ⟨hD, hg, fun d₀ hd₀ => ?_⟩
  obtain ⟨C, hC0, hC⟩ := hb d₀ hd₀
  obtain ⟨κ, hκ, hκ'⟩ := exists_between (lt_min (hl d₀ hd₀).1 (hl d₀ hd₀).2)
  obtain ⟨h1, h2⟩ := lt_min_iff.1 hκ'
  refine ⟨κ, C, hκ, ?_⟩
  filter_upwards [hC, (by fun_prop : Continuous fun d : ℝ × ℝ =>
      π * Q - d.1 - 2 * π * d.2 + r).continuousAt.eventually_const_lt h1,
    (by fun_prop : Continuous fun d : ℝ × ℝ => d.1 + l).continuousAt.eventually_const_lt h2]
    with d h3 h4 h5 x
  calc _ ≤ Real.exp (d.1 * x) * (C * Real.exp
        (2 * π * max x 0 * (d.2 - Q / 2) - r * max x 0 - l * max (-x) 0)) :=
        mul_le_mul_of_nonneg_left (h3 x) (Real.exp_pos _).le
    _ = C * Real.exp (d.1 * x +
        (2 * π * max x 0 * (d.2 - Q / 2) - r * max x 0 - l * max (-x) 0)) := by
        rw [Real.exp_add]
        ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC0
        rcases le_total x 0 with hx | hx
        · rw [max_eq_right hx, max_eq_left (by linarith), abs_of_nonpos hx]
          nlinarith
        · rw [max_eq_left hx, max_eq_right (by linarith), abs_of_nonneg hx]
          nlinarith

/-- The poles of the cut-off function are far from the real axis. -/
theorem one_add_exp_ne_zero {β : ℂ} (hβ : β ≠ 0) {M : ℕ} (hM : 0 < M) {R : ℝ}
    (hR : R < M / 2 * β⁻¹.re) {w : ℂ} (hw : |w.im| ≤ R) :
    1 + exp (2 * π * β / M * w) ≠ 0 := by
  intro h
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1
    (show exp (2 * π * β / M * w) = exp (π * I) by rw [exp_pi_mul_I]; linear_combination h)
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have h1 : w = ((2 * n + 1 : ℤ) * (M / 2) : ℝ) * (β⁻¹ * I) := by
    push_cast
    field_simp
    field_simp at hn
    linear_combination hn
  have h2 : w.im = (2 * n + 1 : ℤ) * (M / 2 * β⁻¹.re) := by
    rw [h1, im_ofReal_mul, mul_I_im, mul_assoc]
  have h3 : (1 : ℝ) ≤ |((2 * n + 1 : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (by omega)
  have h4 : 0 < M / 2 * β⁻¹.re := (((abs_nonneg _).trans hw).trans_lt hR)
  rw [h2, abs_mul, abs_of_pos h4] at hw
  nlinarith

/-- Iteration of the shift equation. -/
theorem add_natCast_mul_eq {β : ℂ} (hβ : 0 ≤ β.re) {G : ℂ → ℂ} {T : ℝ}
    (hE : ∀ w : ℂ, 0 < w.im → w.im + β.re < T → G (w + β * I) = (1 - exp (2 * π * β * w)) * G w)
    {w : ℂ} (h0 : 0 < w.im) (n : ℕ) (hn : w.im + n * β.re < T) :
    G (w + n * β * I) = (∏ j ∈ Finset.range n, (1 - exp (2 * π * β * (w + j * β * I)))) * G w := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : ((n + 1 : ℕ) : ℝ) * β.re = n * β.re + β.re := by push_cast; ring
    have him : (w + n * β * I).im = w.im + n * β.re := by simp
    have hn0 : 0 ≤ n * β.re := by positivity
    rw [e] at hn
    have h := hE (w + n * β * I) (by rw [him]; linarith) (by rw [him]; linarith)
    rw [ih (by linarith)] at h
    rw [Finset.prod_range_succ,
      show w + ((n + 1 : ℕ) : ℂ) * β * I = w + n * β * I + β * I by push_cast; ring, h]
    ring

/-- Polynomials are bounded on bounded sets. -/
theorem exists_norm_eval_le (p : Polynomial ℂ) (B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ σ : ℂ, ‖σ‖ ≤ B → ‖p.eval σ‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) B).exists_bound_of_continuousOn
    p.continuous.continuousOn
  exact ⟨max C 0, le_max_right _ _, fun σ hσ => (hC σ (by simpa using hσ)).trans (le_max_left _ _)⟩

/-- **Splitting a function with a shift equation** into three functions with larger regions of
decay. -/
theorem exists_pieces {β : ℂ} {F : ℂ → ℂ} (hβ : 0 < β.re) (hβ' : 0 < β⁻¹.re) (hβQ : β.re < Q)
    (hF : ∀ w : ℂ, 0 < w.im → w.im < Q → DifferentiableAt ℂ F w)
    (hE : ∀ w : ℂ, 0 < w.im → w.im + β.re < Q → F (w + β * I) = (1 - exp (2 * π * β * w)) * F w)
    (hg : ∀ δ > 0, HasGrowth Q F δ (Q - δ)) {R : ℝ} (hR : 0 < R) :
    ∃ g : Fin 3 → ℂ → ℂ, (∀ j, HasDecay (region Q R j) (g j)) ∧
      ∀ w : ℂ, 0 < w.im → w.im < Q → w.im ≤ R → F w = ∑ j, g j w := by
  have hβ0 : β ≠ 0 := fun h => by simp [h] at hβ
  obtain ⟨N, hN⟩ := exists_nat_ge ((R + 1) / β.re)
  rw [div_le_iff₀ hβ] at hN
  obtain ⟨G, hG, hGF, hGE, hGg⟩ := exists_extension hβ hβQ hF hE hg (2 * N)
  have hNN : ((2 * N : ℕ) : ℝ) * β.re = N * β.re + N * β.re := by push_cast; ring
  rw [hNN] at hG hGE hGg
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * R / β⁻¹.re)
  have hM0 : 0 < M := by
    have : (0 : ℝ) < M := lt_of_le_of_lt (by positivity) hM
    exact_mod_cast this
  have hMR : R < M / 2 * β⁻¹.re := by
    rw [div_lt_iff₀ hβ'] at hM
    linarith
  have hne : ∀ w : ℂ, |w.im| ≤ R → 1 + exp (2 * π * β / M * w) ≠ 0 := fun w hw =>
    one_add_exp_ne_zero hβ0 hM0 hMR hw
  set θ : ℂ := 2 * π * β / M with hθ
  have hM1 : (0 : ℝ) < M := Nat.cast_pos.2 hM0
  have hθre : θ.re * M = 2 * π * β.re := by
    have : θ = ((2 * π / M : ℝ) : ℂ) * β := by
      rw [hθ]
      push_cast
      ring
    rw [this, re_ofReal_mul]
    field_simp
  have hθ0 : 0 < θ.re := by
    have : 0 < θ.re * M := by rw [hθre]; positivity
    exact pos_of_mul_pos_left this hM1.le
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_norm_cutOff_le hθ0 hne
  obtain ⟨L, hL⟩ := exists_nat_ge ((R + 2 * π * R) / θ.re)
  rw [div_le_iff₀ hθ0] at hL
  set lam : ℝ := L * θ.re with hlam
  set σ : ℂ → ℂ := cutOff θ
  set z : ℂ := N * β * I with hz
  have hzim : z.im = N * β.re := by simp [hz]
  -- the polynomial of the factors of the shift equation
  set q : ℕ → ℂ := fun j => exp (2 * π * β * (j * β * I))
  set P : Polynomial ℂ := ∏ j ∈ Finset.range N,
    (Polynomial.X ^ M - Polynomial.C (q j) * (1 - Polynomial.X) ^ M) with hP
  have hPe : ∀ s : ℂ, P.eval s = ∏ j ∈ Finset.range N, (s ^ M - q j * (1 - s) ^ M) := fun s => by
    simp [hP, Polynomial.eval_prod]
  have hP0 : P.eval 0 ≠ 0 := by
    rw [hPe]
    refine Finset.prod_ne_zero_iff.2 fun j _ => ?_
    simp [zero_pow hM0.ne', q, exp_ne_zero]
  have hP1 : P.eval 1 ≠ 0 := by
    rw [hPe]
    refine Finset.prod_ne_zero_iff.2 fun j _ => ?_
    simp [zero_pow hM0.ne']
  have hPG : ∀ w : ℂ, 0 < w.im → w.im ≤ R → P.eval (σ w) * G w = σ w ^ (M * N) * G (w + z) :=
    fun w h0 h1 => by
    have h2 := hne w (abs_le.2 ⟨by linarith, h1⟩)
    have h3 : 1 - σ w = exp (θ * w) * σ w := by
      have := cutOff_sub_one h2
      linear_combination -this
    have h4 : exp (θ * w) ^ M = exp (2 * π * β * w) := by
      have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM0.ne'
      rw [← exp_nat_mul, hθ]
      congr 1
      field_simp
    rw [add_natCast_mul_eq hβ.le hGE h0 N (by linarith), hPe, pow_mul, ← mul_assoc]
    congr 1
    rw [← Finset.card_range N, ← Finset.prod_const, Finset.card_range, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [h3, mul_pow, h4, mul_add, exp_add]
    ring
  obtain ⟨a, b, c, habc⟩ := exists_partition hP0 hP1 L
  -- growth of the shifted function
  obtain ⟨C₂, hC₂0, hC₂⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℂ, |w.im| ≤ R → ‖σ w ^ (M * N) * G (w + z)‖ ≤
      C * Real.exp (2 * π * max w.re 0 * (w.im - Q / 2)) := by
    obtain ⟨C, hC0, hC⟩ := (hGg 1 one_pos).exists_add z
    refine ⟨C₁ ^ (M * N) * C, by positivity, fun w hw => ?_⟩
    obtain ⟨h1, h2⟩ := abs_le.1 hw
    have h3 := hC w (by rw [hzim]; linarith) (by rw [hzim]; linarith)
    rw [norm_mul, norm_pow]
    calc _ ≤ (C₁ * Real.exp (-θ.re * max w.re 0)) ^ (M * N) *
          (C * Real.exp (2 * π * max w.re 0 * (w.im + z.im - Q / 2))) := by
          gcongr
          exact (hC₁ w hw).1
      _ = _ := by
          rw [mul_pow, ← Real.exp_nat_mul, mul_mul_mul_comm, ← Real.exp_add, hzim]
          congr 2
          push_cast
          linear_combination -(N * max w.re 0) * hθre
  -- bounds of the cut-off functions
  have hpow : ∀ w : ℂ, |w.im| ≤ R → ‖σ w ^ L‖ ≤ C₁ ^ L * Real.exp (-lam * max w.re 0) ∧
      ‖(σ w - 1) ^ L‖ ≤ C₁ ^ L * Real.exp (-lam * max (-w.re) 0) := fun w hw => by
    have e : ∀ y : ℝ, (C₁ * Real.exp (-θ.re * y)) ^ L = C₁ ^ L * Real.exp (-lam * y) := fun y => by
      rw [mul_pow, ← Real.exp_nat_mul, hlam]
      congr 2
      ring
    rw [norm_pow, norm_pow, ← e, ← e]
    exact ⟨pow_le_pow_left₀ (norm_nonneg _) (hC₁ w hw).1 L,
      pow_le_pow_left₀ (norm_nonneg _) (hC₁ w hw).2 L⟩
  have hσ1 : ∀ w : ℂ, |w.im| ≤ R → ‖σ w‖ ≤ C₁ := fun w hw =>
    (hC₁ w hw).1.trans (mul_le_of_le_one_right hC₁0 (Real.exp_le_one_iff.2 (by
      have := le_max_right w.re 0
      nlinarith)))
  have hσd : ∀ w : ℂ, |w.im| ≤ R → DifferentiableAt ℂ σ w := fun w hw =>
    DifferentiableAt.fun_inv (by fun_prop) (hne w hw)
  set H : ℂ → ℂ := fun w => σ w ^ (M * N) * G (w + z) with hH
  have hHd : ∀ w : ℂ, |w.im| ≤ R → DifferentiableAt ℂ H w := fun w hw => by
    obtain ⟨h1, h2⟩ := abs_le.1 hw
    refine ((hσd w hw).fun_pow _).mul (DifferentiableAt.comp (g := G) w (hG _ ?_ ?_) (by fun_prop))
    all_goals
      rw [add_im, hzim]
      linarith
  have hpoly : ∀ (p : Polynomial ℂ) (w : ℂ), |w.im| ≤ R →
      DifferentiableAt ℂ (fun w => p.eval (σ w)) w := fun p w hw =>
    DifferentiableAt.comp (g := fun s => p.eval s) w p.differentiable.differentiableAt (hσd w hw)
  have hline : ∀ x y : ℝ, ((x : ℂ) + y * I).re = x ∧ ((x : ℂ) + y * I).im = y := fun x y => by
    simp
  refine ⟨![fun w => a.eval (σ w) * (σ w ^ L * (σ w - 1) ^ L) * G w,
    fun w => b.eval (σ w) * (σ w - 1) ^ L * H w, fun w => c.eval (σ w) * σ w ^ L * H w],
    fun j => ?_, fun w h0 h1 h2 => ?_⟩
  · have hQ : 0 < Q := hβ.trans hβQ
    fin_cases j
    · obtain ⟨B, hB0, hB⟩ := exists_norm_eval_le a C₁
      refine hasDecay_of_norm_le (Q := Q) (l := lam) (r := lam) (isOpen_region Q R 0)
        (fun d hd x => ?_) (fun d hd => ?_) fun d₀ hd₀ => ?_
      · have h0 : 0 < d.2 := hd.1
        have hw : |((x : ℂ) + d.2 * I).im| ≤ R := by rw [(hline _ _).2]; exact hd.2.2.le
        refine ((hpoly a _ hw).mul (((hσd _ hw).fun_pow L).mul
          (((hσd _ hw).sub_const 1).fun_pow L))).mul (hG _ ?_ ?_)
        all_goals
          rw [(hline _ _).2] at hw ⊢
          linarith [(abs_le.1 hw).2]
      · have h1 := abs_lt.1 hd.2.1
        have h2 := abs_lt.1 hd.2.2
        constructor <;> nlinarith [Real.pi_pos, mul_pos Real.pi_pos hQ]
      · have h0 : 0 < d₀.2 := hd₀.1
        obtain ⟨δ, hδ, hδ'⟩ := exists_between (lt_min h0 one_pos)
        obtain ⟨hδ0, hδ1⟩ := lt_min_iff.1 hδ'
        obtain ⟨C, hC0, hC⟩ := hGg δ hδ
        refine ⟨B * (C₁ ^ L * C₁ ^ L) * C, by positivity, ?_⟩
        filter_upwards [(isOpen_region Q R 0).mem_nhds hd₀,
          continuous_snd.continuousAt.eventually_const_lt hδ0] with d hd hdδ x
        have hw : |((x : ℂ) + d.2 * I).im| ≤ R := by rw [(hline _ _).2]; exact hd.2.2.le
        obtain ⟨h1, h1'⟩ := hpow _ hw
        have h2 := hC (x + d.2 * I) (by rw [(hline _ _).2]; exact hdδ.le) (by
          rw [(hline _ _).2] at hw ⊢
          linarith [(abs_le.1 hw).2])
        rw [(hline _ _).1] at h1 h1' h2
        rw [(hline _ _).2] at h2
        change ‖a.eval _ * (_ * _) * G _‖ ≤ _
        rw [norm_mul, norm_mul, norm_mul]
        calc _ ≤ B * ((C₁ ^ L * Real.exp (-lam * max x 0)) *
              (C₁ ^ L * Real.exp (-lam * max (-x) 0))) *
              (C * Real.exp (2 * π * max x 0 * (d.2 - Q / 2))) := by
              gcongr
              exact hB _ (hσ1 _ hw)
          _ = B * (C₁ ^ L * C₁ ^ L) * C * (Real.exp (-lam * max x 0) *
              Real.exp (-lam * max (-x) 0) *
                Real.exp (2 * π * max x 0 * (d.2 - Q / 2))) := by ring
          _ = _ := by
              rw [← Real.exp_add, ← Real.exp_add]
              congr 2
              ring
    · obtain ⟨B, hB0, hB⟩ := exists_norm_eval_le b C₁
      refine hasDecay_of_norm_le (Q := Q) (l := lam) (r := 0) (isOpen_region Q R 1)
        (fun d hd x => ?_) (fun d hd => ⟨by simpa [edgeRate] using hd.1, ?_⟩) fun d₀ hd₀ =>
          ⟨B * C₁ ^ L * C₂, by positivity, ?_⟩
      · have hw : |((x : ℂ) + d.2 * I).im| ≤ R := by rw [(hline _ _).2]; exact hd.2.2.le
        exact ((hpoly b _ hw).mul (((hσd _ hw).sub_const 1).fun_pow L)).mul (hHd _ hw)
      · have := (abs_lt.1 hd.2.1).1
        nlinarith [Real.pi_pos]
      · filter_upwards [(isOpen_region Q R 1).mem_nhds hd₀] with d hd x
        have hw : |((x : ℂ) + d.2 * I).im| ≤ R := by rw [(hline _ _).2]; exact hd.2.2.le
        have h1 := (hpow _ hw).2
        have h2 := hC₂ _ hw
        rw [(hline _ _).1] at h1 h2
        rw [(hline _ _).2] at h2
        change ‖b.eval _ * _ * H _‖ ≤ _
        rw [norm_mul, norm_mul]
        calc _ ≤ B * (C₁ ^ L * Real.exp (-lam * max (-x) 0)) *
              (C₂ * Real.exp (2 * π * max x 0 * (d.2 - Q / 2))) := by
              gcongr
              exact hB _ (hσ1 _ hw)
          _ = B * C₁ ^ L * C₂ * (Real.exp (-lam * max (-x) 0) *
              Real.exp (2 * π * max x 0 * (d.2 - Q / 2))) := by ring
          _ = _ := by
              rw [← Real.exp_add]
              congr 2
              ring
    · obtain ⟨B, hB0, hB⟩ := exists_norm_eval_le c C₁
      refine hasDecay_of_norm_le (Q := Q) (l := 0) (r := lam) (isOpen_region Q R 2)
        (fun d hd x => ?_) (fun d hd => ⟨?_, by simpa [edgeRate] using hd.1⟩) fun d₀ hd₀ =>
          ⟨B * C₁ ^ L * C₂, by positivity, ?_⟩
      · have hw : |((x : ℂ) + d.2 * I).im| ≤ R := by rw [(hline _ _).2]; exact hd.2.2.le
        exact ((hpoly c _ hw).mul ((hσd _ hw).fun_pow L)).mul (hHd _ hw)
      · have h1 := abs_lt.1 hd.2.1
        have h2 := abs_lt.1 hd.2.2
        nlinarith [Real.pi_pos, mul_pos Real.pi_pos hQ]
      · filter_upwards [(isOpen_region Q R 2).mem_nhds hd₀] with d hd x
        have hw : |((x : ℂ) + d.2 * I).im| ≤ R := by rw [(hline _ _).2]; exact hd.2.2.le
        have h1 := (hpow _ hw).1
        have h2 := hC₂ _ hw
        rw [(hline _ _).1] at h1 h2
        rw [(hline _ _).2] at h2
        change ‖c.eval _ * _ * H _‖ ≤ _
        rw [norm_mul, norm_mul]
        calc _ ≤ B * (C₁ ^ L * Real.exp (-lam * max x 0)) *
              (C₂ * Real.exp (2 * π * max x 0 * (d.2 - Q / 2))) := by
              gcongr
              exact hB _ (hσ1 _ hw)
          _ = B * C₁ ^ L * C₂ * (Real.exp (-lam * max x 0) *
              Real.exp (2 * π * max x 0 * (d.2 - Q / 2))) := by ring
          _ = _ := by
              rw [← Real.exp_add]
              congr 2
              ring
  · have h3 := hPG w h0 h2
    have h4 := habc (σ w)
    rw [← hGF w h1, Fin.sum_univ_three]
    simp only [hH, Matrix.cons_val]
    linear_combination (-(G w)) * h4 + (b.eval (σ w) * (σ w - 1) ^ L + c.eval (σ w) * σ w ^ L) * h3

end RefinedNotions.StateContinuation

end
