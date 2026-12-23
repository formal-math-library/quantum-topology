/-
Seifert blocks with turned or permuted ends.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.Switch.PlaneSwap
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.Switch.Reparametrise

/-!
# Turned and permuted blocks

A turn of the fibre by the argument of a function without zeros on the pants, equal to `1` on the
disc about the saddle, changes each `α i` by a multiple of `β i`, the multiples with sum zero,
and leaves the height alone. An exchange of two ends of the pants, possibly with half a turn of
the fibre, permutes the data.

## Main definitions

* `Manifold3.SeifertBlocks.turnMap`: the turning function.

## Main results

* `Manifold3.SeifertBlocks.exists_resected`, `Manifold3.SeifertBlocks.exists_permuted`

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Filter Topology Metric
open scoped Manifold ContDiff Real ComplexConjugate

noncomputable section

namespace Manifold3.SeifertBlocks

/-- A cut-off equal to `1` up to the distance `13/50` from `c` and to `0` from `1/2` on. -/
def hubCut (c : ℝ) (z : ℂ) : ℝ :=
  Real.smoothTransition ((1 / 4 - ‖z - c‖ ^ 2) * 6)

theorem hubCut_of_le {c : ℝ} {z : ℂ} (h : ‖z - c‖ ≤ 13 / 50) : hubCut c z = 1 :=
  Real.smoothTransition.one_of_one_le (by nlinarith [norm_nonneg (z - c)])

theorem hubCut_of_ge {c : ℝ} {z : ℂ} (h : 1 / 2 ≤ ‖z - c‖) : hubCut c z = 0 :=
  Real.smoothTransition.zero_of_nonpos (by nlinarith)

theorem hubCut_mem (c : ℝ) (z : ℂ) : hubCut c z ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem contDiff_hubCut (c : ℝ) : ContDiff ℝ ∞ (hubCut c) :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub ((contDiff_id.sub contDiff_const).norm_sq ℝ)).mul contDiff_const)

/-- The coordinate at the first hole, `1` about the second hole and the saddle. -/
def hubOne (z : ℂ) : ℂ :=
  ((1 - hubCut (9 / 16) z : ℝ) : ℂ) * z + (hubCut (9 / 16) z : ℂ)

/-- Minus the coordinate at the second hole, `1` about the first hole and the saddle, and minus
the coordinate at the first hole far out. -/
def hubTwo (z : ℂ) : ℂ :=
  ((1 - hubCut (3 / 16) z : ℝ) : ℂ) *
    (((3 / 4 * (1 - Real.smoothTransition ((‖z‖ ^ 2 - 4) / 5)) : ℝ) : ℂ) - z) +
      (hubCut (3 / 16) z : ℂ)

/-- The turning function with the weights `m 1` and `m 2`. -/
def turnMap (m : Fin 3 → ℤ) (z : ℂ) : ℂ :=
  hubOne z ^ m 1 * hubTwo z ^ m 2

theorem hubOne_re_pos {z : ℂ} (h : 0 < hubCut (9 / 16) z) : 0 < (hubOne z).re := by
  have hz : ‖z - ((9 / 16 : ℝ) : ℂ)‖ < 1 / 2 := not_le.1 fun hh => h.ne' (hubCut_of_ge hh)
  have hre := abs_le.1 (Complex.abs_re_le_norm (z - ((9 / 16 : ℝ) : ℂ)))
  simp only [Complex.sub_re, Complex.ofReal_re] at hre
  simp only [hubOne, Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re]
  nlinarith [mul_nonneg (sub_nonneg.2 (hubCut_mem (9 / 16) z).2) (show 0 ≤ z.re by linarith)]

theorem hubOne_ne_zero {z : ℂ} (hz : z ∈ domain) : hubOne z ≠ 0 := by
  rcases (hubCut_mem (9 / 16) z).1.eq_or_lt with h | h
  · simpa [hubOne, ← h] using fun h0 => hz.2 (Or.inl h0)
  · exact fun h0 => (hubOne_re_pos h).ne' (by simp [h0])

theorem hubTwo_re_pos {z : ℂ} (h : 0 < hubCut (3 / 16) z) : 0 < (hubTwo z).re := by
  have hz : ‖z - ((3 / 16 : ℝ) : ℂ)‖ < 1 / 2 := not_le.1 fun hh => h.ne' (hubCut_of_ge hh)
  have hre := abs_le.1 (Complex.abs_re_le_norm (z - ((3 / 16 : ℝ) : ℂ)))
  simp only [Complex.sub_re, Complex.ofReal_re] at hre
  have hn : ‖z‖ < 1 := by
    have := norm_add_le (z - ((3 / 16 : ℝ) : ℂ)) ((3 / 16 : ℝ) : ℂ)
    rw [sub_add_cancel, Complex.norm_real, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 16)]
      at this
    linarith
  simp only [hubTwo, Complex.add_re, Complex.re_ofReal_mul, Complex.sub_re, Complex.ofReal_re,
    Real.smoothTransition.zero_of_nonpos (show (‖z‖ ^ 2 - 4) / 5 ≤ 0 by nlinarith [norm_nonneg z]),
    sub_zero, mul_one]
  nlinarith [mul_nonneg (sub_nonneg.2 (hubCut_mem (3 / 16) z).2)
    (show 0 ≤ 3 / 4 - z.re by linarith)]

theorem hubTwo_ne_zero {z : ℂ} (hz : z ∈ domain) : hubTwo z ≠ 0 := by
  rcases (hubCut_mem (3 / 16) z).1.eq_or_lt with h | h
  · simp only [hubTwo, ← h, sub_zero, Complex.ofReal_one, one_mul, Complex.ofReal_zero, add_zero,
      sub_ne_zero]
    set w := Real.smoothTransition ((‖z‖ ^ 2 - 4) / 5) with hw
    intro h0
    rcases le_or_gt (‖z‖ ^ 2) 4 with hz4 | hz4
    · refine hz.2 (Or.inr ?_)
      rw [mem_singleton_iff, ← h0, hw, Real.smoothTransition.zero_of_nonpos (by linarith),
        sub_zero, mul_one]
    · rw [← h0, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hz4
      nlinarith [Real.smoothTransition.nonneg ((‖z‖ ^ 2 - 4) / 5),
        Real.smoothTransition.le_one ((‖z‖ ^ 2 - 4) / 5)]
  · exact fun h0 => (hubTwo_re_pos h).ne' (by simp [h0])

theorem turnMap_ne_zero (m : Fin 3 → ℤ) {z : ℂ} (hz : z ∈ domain) : turnMap m z ≠ 0 :=
  mul_ne_zero (zpow_ne_zero _ (hubOne_ne_zero hz)) (zpow_ne_zero _ (hubTwo_ne_zero hz))

theorem contDiffAt_turnMap (m : Fin 3 → ℤ) {z : ℂ} (hz : z ∈ domain) :
    ContDiffAt ℝ ∞ (turnMap m) z := by
  have hof : ∀ c, ContDiff ℝ ∞ fun w => (hubCut c w : ℂ) := fun c =>
    Complex.ofRealCLM.contDiff.comp (contDiff_hubCut c)
  have hof' : ∀ c, ContDiff ℝ ∞ fun w => ((1 - hubCut c w : ℝ) : ℂ) := fun c =>
    Complex.ofRealCLM.contDiff.comp (contDiff_const.sub (contDiff_hubCut c))
  have h1 : ContDiffAt ℝ ∞ hubOne z :=
    (((hof' _).mul contDiff_id).add (hof _)).contDiffAt
  have h2 : ContDiffAt ℝ ∞ hubTwo z :=
    (((hof' _).mul ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (contDiff_const.sub
      (Real.smoothTransition.contDiff.comp
        (((contDiff_norm_sq ℝ).sub contDiff_const).div_const _))))).sub contDiff_id)).add
      (hof _)).contDiffAt
  have hz' : ∀ n : ℤ, ∀ {f : ℂ → ℂ}, ContDiffAt ℝ ∞ f z → f z ≠ 0 →
      ContDiffAt ℝ ∞ (fun w => f w ^ n) z := fun n f hf h0 => by
    rcases n.eq_nat_or_neg with ⟨k, rfl | rfl⟩
    · simpa using hf.pow k
    · have h := (hf.pow k).inv (pow_ne_zero k h0)
      simp only [Pi.inv_def] at h
      simpa [zpow_neg] using h
  exact (hz' _ h1 (hubOne_ne_zero hz)).mul (hz' _ h2 (hubTwo_ne_zero hz))

/-- About the saddle nothing turns. -/
theorem turnMap_saddle (m : Fin 3 → ℤ) {z : ℂ} (h : ‖z - Sweep.saddle‖ ≤ 1 / 16) :
    turnMap m z = 1 := by
  have hd : ∀ c : ℝ, |3 / 8 - c| ≤ 3 / 16 → ‖z - c‖ ≤ 13 / 50 := fun c hc => by
    have := norm_add_le (z - Sweep.saddle) (Sweep.saddle - (c : ℂ))
    rw [sub_add_sub_cancel, Sweep.saddle, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs] at this
    rw [Sweep.saddle] at h
    linarith
  rw [turnMap, hubOne, hubTwo, hubCut_of_le (hd _ (by rw [abs_le]; constructor <;> norm_num)),
    hubCut_of_le (hd _ (by rw [abs_le]; constructor <;> norm_num))]
  simp

/-- Near the ends the turn is a multiple of the angle of the circles, up to half turns. -/
theorem exists_turnMap_ring (m : Fin 3 → ℤ) {u : ℝ} (hu : u ≤ -2) (i : Fin 3) (χ : ℝ) :
    ∃ r : ℝ, 0 < r ∧ turnMap m (ring i u χ) = (r : ℂ) * Complex.exp
      ((((![m 1 + m 2, -m 1, -m 2] i : ℤ) : ℝ) * χ + ((![m 2, 0, m 2] i : ℤ) : ℝ) * π : ℝ) *
        Complex.I) := by
  have he : Real.exp u ≤ 1 / 7 := by
    refine (Real.exp_le_exp.2 hu).trans ?_
    rw [Real.exp_neg, ← one_div]
    refine one_div_le_one_div_of_le (by norm_num) ?_
    rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    nlinarith [Real.exp_one_gt_d9, Real.exp_pos 1]
  set s := Real.exp u ^ 2 with hs
  have hs0 : 0 ≤ s := sq_nonneg _
  have hs1 : s ≤ 1 / 49 := by nlinarith [Real.exp_pos u]
  have hρ := innerRadius_mem u
  have hρ' : innerRadius u ≤ 1 / 16 := by
    rw [innerRadius, ← hs, div_le_iff₀ (by positivity)]
    have h2 : (7 / 5 : ℝ) ≤ √(2 * (1 + s)) := Real.le_sqrt_of_sq_le (by linarith)
    linarith
  have hR : 3 ≤ outerRadius u := by
    have h2 : (3 / 4 : ℝ) ≤ √((1 + s) / (1 + 7 * s)) := Real.le_sqrt_of_sq_le (by
      rw [le_div_iff₀ (by linarith)]; linarith)
    rw [outerRadius, ← hs]
    linarith
  have hpi : Complex.exp ((π : ℂ) * Complex.I) = -1 := Complex.exp_pi_mul_I
  have key : ∀ (r₁ r₂ θ₁ θ₂ : ℝ), 0 < r₁ → 0 < r₂ →
      hubOne (ring i u χ) = (r₁ : ℂ) * Complex.exp ((θ₁ : ℂ) * Complex.I) →
      hubTwo (ring i u χ) = (r₂ : ℂ) * Complex.exp ((θ₂ : ℂ) * Complex.I) →
      ∃ r : ℝ, 0 < r ∧ turnMap m (ring i u χ) =
        (r : ℂ) * Complex.exp (((m 1 * θ₁ + m 2 * θ₂ : ℝ) : ℂ) * Complex.I) := by
    intro r₁ r₂ θ₁ θ₂ hr₁ hr₂ h1 h2
    refine ⟨r₁ ^ m 1 * r₂ ^ m 2, mul_pos (zpow_pos hr₁ _) (zpow_pos hr₂ _), ?_⟩
    rw [turnMap, h1, h2, mul_zpow, mul_zpow, ← Complex.exp_int_mul, ← Complex.exp_int_mul,
      mul_mul_mul_comm, ← Complex.exp_add]
    push_cast
    ring_nf
  have hfar : ∀ (w : ℂ) (c : ℝ), ‖w‖ + 1 / 2 ≤ |c| → hubCut c w = 0 := fun w c h => by
    refine hubCut_of_ge ?_
    have h1 := norm_sub_norm_le (c : ℂ) w
    rw [Complex.norm_real, Real.norm_eq_abs, norm_sub_rev] at h1
    linarith
  have hn1 : ‖(innerRadius u : ℂ) * Complex.exp (-(χ : ℂ) * Complex.I)‖ = innerRadius u := by
    simp [Complex.norm_exp, abs_of_pos hρ.1]
  set w := (innerRadius u : ℂ) * Complex.exp (-(χ : ℂ) * Complex.I) with hwdef
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  · have hn : ‖ring 0 u χ‖ = outerRadius u := by
      simp [ring, Complex.norm_exp, abs_of_nonneg (show 0 ≤ outerRadius u by linarith)]
    have hcut : ∀ c : ℝ, |c| ≤ 1 → hubCut c (ring 0 u χ) = 0 := fun c hc => by
      refine hubCut_of_ge ?_
      have h1 := norm_sub_norm_le (ring 0 u χ) (c : ℂ)
      rw [Complex.norm_real, Real.norm_eq_abs, hn] at h1
      linarith
    have hring : ring 0 u χ = (outerRadius u : ℂ) * Complex.exp ((χ : ℂ) * Complex.I) := rfl
    obtain ⟨r, hr, he⟩ := key (outerRadius u) (outerRadius u) χ (χ + π) (by linarith) (by linarith)
      (by rw [hubOne, hcut (9 / 16) (by norm_num), hring]; simp)
      (by
        simp only [hubTwo, hcut (3 / 16) (by norm_num), Complex.ofReal_zero, add_zero,
          Real.smoothTransition.one_of_one_le
            (show 1 ≤ (‖ring 0 u χ‖ ^ 2 - 4) / 5 by rw [hn]; nlinarith)]
        rw [hring, Complex.ofReal_add, add_mul, Complex.exp_add, hpi]
        simp)
    exact ⟨r, hr, he.trans (by simp; left; ring_nf)⟩
  · have hring : ring 1 u χ = w := rfl
    obtain ⟨r, hr, he⟩ := key (innerRadius u) 1 (-χ) 0 hρ.1 one_pos
      (by
        rw [hubOne, hring, hfar w (9 / 16) (by rw [hn1, abs_of_pos] <;> linarith), hwdef]
        simp)
      (by
        have h3 : hubCut (3 / 16) w = 1 := by
          refine hubCut_of_le ?_
          have h1 := norm_sub_le w ((3 / 16 : ℝ) : ℂ)
          rw [hn1, Complex.norm_real, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 16)] at h1
          linarith
        rw [hubTwo, hring, h3]
        simp)
    exact ⟨r, hr, he.trans (by simp)⟩
  · have hring : ring 2 u χ = ((3 / 4 : ℝ) : ℂ) + w := rfl
    have hcut : hubCut (3 / 16) (((3 / 4 : ℝ) : ℂ) + w) = 0 := by
      refine hubCut_of_ge ?_
      have h1 := norm_sub_norm_le (((9 / 16 : ℝ) : ℂ)) (-w)
      rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 16), norm_neg, hn1,
        sub_neg_eq_add] at h1
      rw [show ((3 / 4 : ℝ) : ℂ) + w - ((3 / 16 : ℝ) : ℂ) = ((9 / 16 : ℝ) : ℂ) + w by
        push_cast; ring]
      linarith
    obtain ⟨r, hr, he⟩ := key 1 (innerRadius u) 0 (-χ + π) one_pos hρ.1
      (by
        have h3 : hubCut (9 / 16) (((3 / 4 : ℝ) : ℂ) + w) = 1 := by
          refine hubCut_of_le ?_
          have h1 := norm_add_le (((3 / 16 : ℝ) : ℂ)) w
          rw [hn1, Complex.norm_real, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 16)] at h1
          rw [show ((3 / 4 : ℝ) : ℂ) + w - ((9 / 16 : ℝ) : ℂ) = ((3 / 16 : ℝ) : ℂ) + w by
            push_cast; ring]
          linarith
        rw [hubOne, hring, h3]
        simp)
      (by
        have hno : ‖((3 / 4 : ℝ) : ℂ) + w‖ ≤ 1 := by
          have h1 := norm_add_le (((3 / 4 : ℝ) : ℂ)) w
          rw [hn1, Complex.norm_real, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4)] at h1
          linarith
        simp only [hubTwo, hring, hcut, Complex.ofReal_zero, add_zero,
          Real.smoothTransition.zero_of_nonpos
            (show (‖((3 / 4 : ℝ) : ℂ) + w‖ ^ 2 - 4) / 5 ≤ 0 by
              nlinarith [norm_nonneg (((3 / 4 : ℝ) : ℂ) + w)])]
        rw [Complex.ofReal_add, add_mul, Complex.exp_add, hpi, hwdef]
        simp)
    exact ⟨r, hr, he.trans (by simp; left; ring_nf)⟩

/-- The argument of a positive multiple of a point of the circle. -/
theorem exists_arg_eq {x : ℂ} {r θ : ℝ} (hr : 0 < r)
    (hx : x = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) :
    ∃ k : ℤ, Complex.arg x = θ + k * (2 * π) := by
  refine Circle.exp_eq_exp.1 (Subtype.ext ?_)
  have h := Complex.norm_mul_exp_arg_mul_I x
  have hn : ‖x‖ = r := by simp [hx, Complex.norm_exp, abs_of_pos hr]
  rw [hn] at h
  rw [Circle.coe_exp, Circle.coe_exp]
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr.ne') (h.trans hx)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ}
  (B : SeifertBlocks o α β a b)

/-- **Turned blocks.** For whole numbers `m 1`, `m 2` there are blocks with the same cores and
height and the data changed by the multiples `-(m 1 + m 2)`, `m 1`, `m 2` of the second row. -/
theorem exists_resected (m : Fin 3 → ℤ) :
    ∃ B' : SeifertBlocks o (fun i => α i - ![m 1 + m 2, -m 1, -m 2] i * β i) β
        (fun i => a i - ![m 1 + m 2, -m 1, -m 2] i * b i) b,
      (∀ φ, ∀ z ∈ domain, B'.pants (φ, z) = B.pants (φ + Complex.arg (turnMap m z), z)) ∧
      (∀ i, ∃ d c : ℝ, ∀ t w, ‖w‖ ≤ Real.exp (-2) →
        B'.torus i (t, w) = B.torus i (turnShift d c (t, w))) ∧
      ∀ ε, B'.height ε = B.height ε := by
  set n : Fin 3 → ℤ := ![m 1 + m 2, -m 1, -m 2] with hn
  set κ : Fin 3 → ℤ := ![m 2, 0, m 2] with hκ
  set Γ : ℝ × ℂ → ℝ × ℂ := fun p => (p.1 + Complex.arg (turnMap m p.2), p.2) with hΓ
  have hsad : Sweep.saddle ∈ domain := Sweep.mem_domain_of_near_saddle (by norm_num)
  have hev : Γ =ᶠ[𝓝 ((0, Sweep.saddle) : ℝ × ℂ)] id := by
    filter_upwards [(isOpen_ball.preimage continuous_snd).mem_nhds
      (show ((0, Sweep.saddle) : ℝ × ℂ) ∈ Prod.snd ⁻¹' ball Sweep.saddle (1 / 16) by simp)]
      with q hq
    simp [hΓ, turnMap_saddle m (mem_ball_iff_norm.1 hq).le]
  have hlift : ∀ p ∈ (univ : Set ℝ) ×ˢ domain, ∃ F : ℝ × ℂ → ℝ × ℂ, ContDiffAt ℝ ∞ F p ∧
      Bijective (fderiv ℝ F p) ∧
        ∀ᶠ q in 𝓝 p, (Γ q).2 = (F q).2 ∧ ∃ k : ℤ, (Γ q).1 = (F q).1 + k * (2 * π) := by
    rintro ⟨φ, z⟩ ⟨-, hz⟩
    have h0 := turnMap_ne_zero m hz
    let f : ℂ → ℝ := fun w =>
      (Complex.log (turnMap m w / turnMap m z)).im + Complex.arg (turnMap m z)
    have hf : ContDiffAt ℝ ∞ f z :=
      (Complex.imCLM.contDiff.contDiffAt.comp z
        (((Complex.contDiffAt_log (x := turnMap m z / turnMap m z)
          (by simp [h0])).restrict_scalars ℝ).comp z
            ((contDiffAt_turnMap m hz).div_const _))).add contDiffAt_const
    refine ⟨fun q => (q.1 + f q.2, q.2),
      (contDiffAt_fst.add (hf.comp (φ, z) (f := fun q : ℝ × ℂ => q.2) contDiffAt_snd)).prodMk
        contDiffAt_snd, ?_, ?_⟩
    · have h1 : HasFDerivAt (fun q : ℝ × ℂ => (q.1 + f q.2, q.2))
          (((ContinuousLinearMap.fst ℝ ℝ ℂ) +
            (fderiv ℝ f z).comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).prod
              (ContinuousLinearMap.snd ℝ ℝ ℂ)) (φ, z) :=
        (hasFDerivAt_fst.add (((hf.differentiableAt (by simp)).hasFDerivAt).comp (φ, z)
          (hasFDerivAt_snd (𝕜 := ℝ) (p := (φ, z))))).prodMk hasFDerivAt_snd
      rw [h1.fderiv]
      refine ⟨fun v w h => ?_, fun v => ⟨(v.1 - fderiv ℝ f z v.2, v.2), by simp⟩⟩
      simp only [ContinuousLinearMap.prod_apply, Prod.mk.injEq, add_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd'] at h
      refine Prod.ext ?_ h.2
      rw [h.2] at h
      linarith [h.1]
    · filter_upwards [(isOpen_univ.prod isOpen_domain).mem_nhds
        (show ((φ, z) : ℝ × ℂ) ∈ (univ : Set ℝ) ×ˢ domain from ⟨mem_univ _, hz⟩)] with q hq
      refine ⟨rfl, ?_⟩
      have h1 := turnMap_ne_zero m hq.2
      obtain ⟨k, hk⟩ := exists_arg_eq (norm_pos_iff.2 h1)
        (θ := Complex.arg (turnMap m q.2 / turnMap m z) + Complex.arg (turnMap m z)) (by
          have e1 := Complex.norm_mul_exp_arg_mul_I (turnMap m q.2 / turnMap m z)
          have e2 := Complex.norm_mul_exp_arg_mul_I (turnMap m z)
          rw [Complex.ofReal_add, add_mul, Complex.exp_add,
            show ((‖turnMap m q.2‖ : ℝ) : ℂ) =
              (‖turnMap m q.2 / turnMap m z‖ : ℂ) * (‖turnMap m z‖ : ℂ) by
              rw [← Complex.ofReal_mul, ← norm_mul, div_mul_cancel₀ _ h0],
            mul_mul_mul_comm, e1, e2, div_mul_cancel₀ _ h0])
      refine ⟨k, ?_⟩
      simp only [hΓ, f, Complex.log_im, hk]
      ring
  obtain ⟨B', hpants, htorus⟩ := B.exists_reparametrised (e := id) bijective_id
    (α' := fun i => α i - n i * β i) (a' := fun i => a i - n i * b i)
    (fun i => by simp only [id]; linear_combination B.det i) (Γ := Γ)
    (BijOn.mk (fun p hp => ⟨mem_univ _, hp.2⟩)
      (fun p _ q _ h => by
        simp only [hΓ, Prod.mk.injEq] at h
        exact Prod.ext (by rw [h.2] at h; linarith [h.1]) h.2)
      fun p hp => ⟨(p.1 - Complex.arg (turnMap m p.2), p.2), ⟨mem_univ _, hp.2⟩, by simp [hΓ]⟩)
    (fun φ z _ => by simp only [hΓ, Prod.mk.injEq, and_true]; ring) hlift
    (p₀ := (0, Sweep.saddle)) ⟨mem_univ _, hsad⟩
    (contDiffAt_id.congr_of_eventuallyEq hev)
    (by rw [hev.fderiv_eq, fderiv_id]; simp) (u₀ := -2)
    (c := fun i => (b i : ℝ) * (κ i * π)) (d := fun i => -((β i : ℝ) * (κ i * π)))
    fun i t u θ hu => by
      simp only [id, gluePoint, hΓ, Complex.add_re, Complex.add_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero,
        mul_one, add_zero, zero_add, sub_zero]
      obtain ⟨r, hr, he⟩ := exists_turnMap_ring m hu i ((β i : ℝ) * θ + (b i : ℝ) * t)
      obtain ⟨k, hk⟩ := exists_arg_eq hr he
      have hd := congrArg (Int.cast : ℤ → ℝ) (B.det i)
      push_cast at hd
      refine ⟨k, Prod.ext ?_ ?_⟩
      · simp only [hk]
        push_cast
        linear_combination -(((κ i : ℝ)) * π) * hd
      · dsimp only
        congr 1
        ring
  refine ⟨B', hpants, fun i => ⟨_, _, htorus i⟩, fun ε => funext fun x => ?_⟩
  rcases B'.cover x with ⟨φ, z, hz, rfl⟩ | ⟨i, t, rfl⟩
  · rw [B'.height_pants ε φ hz, hpants φ z hz, B.height_pants ε _ (by exact hz), Sweep.pantsHeight,
      Sweep.pantsHeight]
    rcases le_or_gt (‖z - Sweep.saddle‖) (1 / 16) with h | h
    · simp [turnMap_saddle m h]
    · simp [Sweep.saddleCut_of_le (show 1 / 256 ≤ ‖z - Sweep.saddle‖ ^ 2 by nlinarith)]
  · rw [B'.height_core, htorus i t 0 (by simpa using (Real.exp_pos _).le), turnShift, zero_mul, id,
      B.height_core]

/-- **Permuted blocks.** The exchange of the ends `0` and `i` of the pants, with the fibre turned
by `h` half turns, gives blocks with the data permuted and the same solid tori about the cores. -/
theorem exists_permuted (i : Fin 3) (h : ℤ) :
    ∃ (B' : SeifertBlocks o (α ∘ Equiv.swap 0 i) (β ∘ Equiv.swap 0 i) (a ∘ Equiv.swap 0 i)
        (b ∘ Equiv.swap 0 i)) (σ : ℂ → ℂ) (u₀ : ℝ) (s : Fin 3 → ℤ),
      u₀ ≤ 0 ∧ ContinuousOn σ domain ∧ BijOn σ domain domain ∧
      (∀ z ∈ domain, σ (conj z) = conj (σ z)) ∧
      (∀ j, ∀ u ≤ u₀, ∀ χ, σ (ring j u χ) = ring (Equiv.swap 0 i j) u (χ + s j * π)) ∧
      (∀ φ, ∀ z ∈ domain, B'.pants (φ, z) = B.pants (φ + h * π, σ z)) ∧
      ∀ j, ∃ d c : ℝ, ∀ t w, ‖w‖ ≤ Real.exp u₀ →
        B'.torus j (t, w) = B.torus (Equiv.swap 0 i j) (turnShift d c (t, w)) := by
  obtain ⟨σ, u₀, s, hu₀, hσ, hσb, hσd, hσc, hσr⟩ := exists_pants_swap i
  set e := Equiv.swap (0 : Fin 3) i
  set Γ : ℝ × ℂ → ℝ × ℂ := fun p => (p.1 + h * π, σ p.2) with hΓ
  have hΓd : ∀ p : ℝ × ℂ, p.2 ∈ domain → ContDiffAt ℝ ∞ Γ p ∧
      fderiv ℝ Γ p = (ContinuousLinearMap.id ℝ ℝ).prodMap (fderiv ℝ σ p.2) := fun p hp => by
    have hσp : ContDiffAt ℝ ∞ σ p.2 := hσ.contDiffAt (isOpen_domain.mem_nhds hp)
    exact ⟨(contDiffAt_fst.add contDiffAt_const).prodMk (hσp.comp p contDiffAt_snd),
      ((hasFDerivAt_fst.add_const _).prodMk
        ((hσp.differentiableAt (by simp)).hasFDerivAt.comp p hasFDerivAt_snd)).fderiv⟩
  have hsad : Sweep.saddle ∈ domain := Sweep.mem_domain_of_near_saddle (by norm_num)
  obtain ⟨B', hpants, htorus⟩ := B.exists_reparametrised (e := e) e.bijective
    (α' := α ∘ e) (a' := a ∘ e) (fun j => B.det (e j)) (Γ := Γ)
    (BijOn.mk (fun p hp => ⟨mem_univ _, hσb.mapsTo hp.2⟩)
      (fun p hp q hq h => by
        simp only [hΓ, Prod.mk.injEq] at h
        exact Prod.ext (by linarith [h.1]) (hσb.injOn hp.2 hq.2 h.2))
      fun p hp => by
        obtain ⟨w, hw, hwp⟩ := hσb.surjOn hp.2
        exact ⟨(p.1 - h * π, w), ⟨mem_univ _, hw⟩, by simp [hΓ, hwp]⟩)
    (fun φ z _ => by simp only [hΓ, Prod.mk.injEq, and_true]; ring)
    (fun p hp => ⟨Γ, (hΓd p hp.2).1, by
      rw [(hΓd p hp.2).2]
      have hb : Bijective (fderiv ℝ σ p.2) := by
        refine (fun hinj => ⟨hinj, (LinearMap.injective_iff_surjective
          (f := (fderiv ℝ σ p.2).toLinearMap)).1 hinj⟩) ?_
        refine LinearMap.ker_eq_bot.1 ?_
        by_contra hne
        exact (hσd p.2 hp.2).ne' (LinearMap.det_eq_zero_iff_ker_ne_bot.2 hne)
      exact bijective_id.prodMap hb,
      Eventually.of_forall fun q => ⟨rfl, 0, by simp⟩⟩)
    (p₀ := (0, Sweep.saddle)) ⟨mem_univ _, hsad⟩ (hΓd _ hsad).1 (by
      rw [(hΓd _ hsad).2]
      show 0 < LinearMap.det (LinearMap.prodMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ)
        (fderiv ℝ σ Sweep.saddle : ℂ →ₗ[ℝ] ℂ))
      rw [LinearMap.det_prodMap, LinearMap.det_id, one_mul]
      exact hσd _ hsad) (u₀ := u₀)
    (c := fun j => (b (e j) : ℝ) * (h * π) - (a (e j) : ℝ) * (s j * π))
    (d := fun j => -((β (e j) : ℝ) * (h * π)) + (α (e j) : ℝ) * (s j * π))
    fun j t u θ hu => by
      simp only [comp_apply, gluePoint, hΓ, Complex.add_re, Complex.add_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero,
        mul_one, add_zero, zero_add, sub_zero]
      rw [hσr j u hu]
      have hd := congrArg (Int.cast : ℤ → ℝ) (B.det (e j))
      push_cast at hd
      refine ⟨0, Prod.ext ?_ ?_⟩
      · push_cast
        linear_combination -((h : ℝ) * π) * hd
      · show ring (e j) u _ = ring (e j) u _
        congr 1
        linear_combination -((s j : ℝ) * π) * hd
  exact ⟨B', σ, u₀, s, hu₀, hσ.continuousOn, hσb, hσc, hσr, hpants, fun j => ⟨_, _, htorus j⟩⟩

end Manifold3.SeifertBlocks

end
