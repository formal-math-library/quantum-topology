import Canon.Other.Proofs.Lemmas.Analysis.SumToIntegral
import Canon.Other.Proofs.Lemmas.KnotPolynomial.VolumeConjecture.FiveTwo.Bounds

/-!
# The double sum of `5₂` as an integral through the saddle

The exponent of the summand interpolated by the quantum dilogarithm is `N` times the potential up
to a bounded term. So the double sum over the points `((2k+1)/2N, (2l+1)/2N)` in a rectangle
around the real part of the saddle is `N ^ 2` times the integral over the rectangle shifted to the
height of the saddle, up to an error that is exponentially smaller than the saddle value.

## Main results

* `Canon.FiveTwo.exists_norm_levelExponent_sub_le`
* `Canon.FiveTwo.eventually_norm_sum_sub_integral_le`
-/

noncomputable section

open Complex Set MeasureTheory Filter Topology

namespace Canon.FiveTwo

open QuantumDilog

/-- The exponent of the interpolated summand of level `N`. -/
def levelExponent (N : ℕ) (t u : ℂ) : ℂ :=
  -2 * (qdilog N u - N * dilog (1 / 2)) - (qdilog N (1 - t) - N * dilog (1 / 2)) -
    2 * Real.pi * I * N * t * (u - 1) - Real.pi * I * (t - u)

/-- The derivative of `levelExponent` in the first variable. -/
def levelExponentFst (N : ℕ) (t u : ℂ) : ℂ :=
  deriv (qdilog N) (1 - t) - 2 * Real.pi * I * N * (u - 1) - Real.pi * I

/-- The derivative of `levelExponent` in the second variable. -/
def levelExponentSnd (N : ℕ) (t u : ℂ) : ℂ :=
  -2 * deriv (qdilog N) u - 2 * Real.pi * I * N * t + Real.pi * I

/-- The open strip on which the interpolation is holomorphic. -/
def strip : Set ℂ := {z | 0 < z.re ∧ z.re < 1}

theorem isOpen_strip : IsOpen strip :=
  (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)

theorem one_sub_mem_strip {z : ℂ} (hz : z ∈ strip) : 1 - z ∈ strip := by
  simp only [strip, mem_ofPred_eq, sub_re, one_re] at hz ⊢
  exact ⟨by linarith [hz.2], by linarith [hz.1]⟩

theorem hasDerivAt_qdilog {N : ℕ} (hN : 0 < N) {z : ℂ} (hz : z ∈ strip) :
    HasDerivAt (qdilog N) (deriv (qdilog N) z) z :=
  (hasDerivAt_sechIntegral (qdilogWeight_props hN).1 (qdilogWeight_props hN).2 hz.1
    hz.2).differentiableAt.hasDerivAt

theorem differentiableOn_qdilog {N : ℕ} (hN : 0 < N) : DifferentiableOn ℂ (qdilog N) strip :=
  fun _ hz => (hasDerivAt_qdilog hN hz).differentiableAt.differentiableWithinAt

variable {N : ℕ}

/-- The derivative of `levelExponent` along a complex line. -/
theorem hasDerivAt_levelExponent (hN : 0 < N) {p q : ℂ} (h k : ℂ) {z : ℂ} (hp : p + z * h ∈ strip)
    (hq : q + z * k ∈ strip) :
    HasDerivAt (fun z : ℂ => levelExponent N (p + z * h) (q + z * k))
      (levelExponentFst N (p + z * h) (q + z * k) * h +
        levelExponentSnd N (p + z * h) (q + z * k) * k) z := by
  have hP : HasDerivAt (fun z : ℂ => p + z * h) h z := by
    simpa using ((hasDerivAt_id z).mul_const h).const_add p
  have hQ : HasDerivAt (fun z : ℂ => q + z * k) k z := by
    simpa using ((hasDerivAt_id z).mul_const k).const_add q
  have h1 : HasDerivAt (fun z : ℂ => qdilog N (1 - (p + z * h)))
      (deriv (qdilog N) (1 - (p + z * h)) * -h) z :=
    (hasDerivAt_qdilog hN (one_sub_mem_strip hp)).comp z (hP.const_sub 1)
  have h2 : HasDerivAt (fun z : ℂ => qdilog N (q + z * k)) (deriv (qdilog N) (q + z * k) * k) z :=
    (hasDerivAt_qdilog hN hq).comp z hQ
  have := ((((h2.sub_const (N * dilog (1 / 2))).const_mul (-2 : ℂ)).sub
    (h1.sub_const (N * dilog (1 / 2)))).sub
      ((hP.const_mul (2 * Real.pi * I * N)).mul (hQ.sub_const 1))).sub
    ((hP.sub hQ).const_mul (Real.pi * I))
  refine this.congr_deriv ?_
  simp only [levelExponentFst, levelExponentSnd]
  ring

/-- `levelExponent` and its derivatives are jointly continuous. -/
theorem continuousOn_levelExponent (hN : 0 < N) :
    ContinuousOn (fun p : ℂ × ℂ => levelExponent N p.1 p.2) (strip ×ˢ strip) ∧
      ContinuousOn (fun p : ℂ × ℂ => levelExponentFst N p.1 p.2) (strip ×ˢ strip) ∧
      ContinuousOn (fun p : ℂ × ℂ => levelExponentSnd N p.1 p.2) (strip ×ˢ strip) := by
  have h0 := (differentiableOn_qdilog hN).continuousOn
  have h1 := ((differentiableOn_qdilog hN).deriv isOpen_strip).continuousOn
  have m1 : MapsTo (fun p : ℂ × ℂ => 1 - p.1) (strip ×ˢ strip) strip :=
    fun p hp => one_sub_mem_strip hp.1
  have m2 : MapsTo (fun p : ℂ × ℂ => p.2) (strip ×ˢ strip) strip := fun p hp => hp.2
  have a1 := h0.comp (f := fun p : ℂ × ℂ => 1 - p.1) (by fun_prop) m1
  have a2 := h0.comp (f := fun p : ℂ × ℂ => p.2) (by fun_prop) m2
  have b1 := h1.comp (f := fun p : ℂ × ℂ => 1 - p.1) (by fun_prop) m1
  have b2 := h1.comp (f := fun p : ℂ × ℂ => p.2) (by fun_prop) m2
  simp only [Function.comp_def] at a1 a2 b1 b2
  refine ⟨?_, ?_, ?_⟩ <;> simp only [levelExponent, levelExponentFst, levelExponentSnd] <;> fun_prop

/-- The exponent is `N` times the potential up to a bounded term and `O(1/N)`. -/
theorem exists_norm_levelExponent_sub_le : ∃ C : ℝ, ∀ N : ℕ, 2 ≤ N → ∀ t u : ℂ,
    t.re ∈ Icc (1 / 25 : ℝ) (7 / 20) → |t.im| ≤ 7 / 100 → u.re ∈ Icc (13 / 20 : ℝ) (24 / 25) →
    |u.im| ≤ 7 / 100 →
      ‖levelExponent N t u - (N * potential t u - Real.pi * I * (t - u))‖ ≤ C / N := by
  obtain ⟨C, hC⟩ := norm_qdilog_sub_le (show (0 : ℝ) < 1 / 25 by norm_num) (7 / 100)
  refine ⟨3 * C, fun N hN t u ht hti hu hui => ?_⟩
  have e : levelExponent N t u - (N * potential t u - Real.pi * I * (t - u)) =
      -2 * (qdilog N u - N * dilog u) - (qdilog N (1 - t) - N * dilog (1 - t)) := by
    simp only [levelExponent, potential]
    ring
  have h1 := hC N hN u (by linarith [hu.1]) (by linarith [hu.2]) (by linarith [abs_le.1 hui])
  have h2 := hC N hN (1 - t) (by simp; linarith [ht.2]) (by simp; linarith [ht.1])
    (by simp; linarith [abs_le.1 hti])
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_neg, Complex.norm_two, mul_div_assoc]
  linarith

/-- The modulus of the summand is controlled by the potential. -/
theorem eventually_norm_exp_levelExponent_le : ∀ᶠ N : ℕ in atTop, ∀ t u : ℂ,
    t.re ∈ Icc (1 / 25 : ℝ) (7 / 20) → |t.im| ≤ 7 / 100 → u.re ∈ Icc (13 / 20 : ℝ) (24 / 25) →
    |u.im| ≤ 7 / 100 →
      ‖exp (levelExponent N t u)‖ ≤ Real.exp (N * (potential t u).re + 2) := by
  obtain ⟨C, hC⟩ := exists_norm_levelExponent_sub_le
  filter_upwards [eventually_ge_atTop 2,
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
      Tendsto (fun N : ℕ => C / (N : ℝ)) atTop (𝓝 0)).eventually_le_const one_pos] with N hN hN1
  intro t u ht hti hu hui
  have h := ((re_le_norm _).trans (hC N hN t u ht hti hu hui)).trans hN1
  rw [norm_exp]
  refine Real.exp_le_exp.2 ?_
  simp at h
  have h5 : Real.pi * (t.im - u.im) ≤ Real.pi * (14 / 100) :=
    mul_le_mul_of_nonneg_left (by linarith [abs_le.1 hti, abs_le.1 hui]) Real.pi_pos.le
  linarith [Real.pi_lt_four]

/-- The left end of the rectangle in the first variable. -/
def leftEnd (N : ℕ) : ℕ := N / 24

/-- The right end of the rectangle in the first variable. -/
def rightEnd (N : ℕ) : ℕ := N / 3 + 1

theorem rectEnds (hN : 600 ≤ N) :
    leftEnd N ≤ rightEnd N ∧ rightEnd N ≤ N ∧
    (leftEnd N : ℝ) / N ∈ Icc (1 / 25 : ℝ) (1 / 24) ∧
      (rightEnd N : ℝ) / N ∈ Icc (1 / 3 : ℝ) (7 / 20) := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have e : ∀ a b : ℕ, a ≤ b → (a : ℝ) ≤ b := fun a b h => Nat.cast_le.2 h
  refine ⟨by unfold leftEnd rightEnd; omega, by unfold rightEnd; omega, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [le_div_iff₀ hN']
    have := e N (25 * leftEnd N) (by unfold leftEnd; omega)
    push_cast at this
    linarith
  · rw [div_le_iff₀ hN']
    have := e (24 * leftEnd N) N (by unfold leftEnd; omega)
    push_cast at this
    linarith
  · rw [le_div_iff₀ hN']
    have := e N (3 * rightEnd N) (by unfold rightEnd; omega)
    push_cast at this
    linarith
  · rw [div_le_iff₀ hN']
    have := e (20 * rightEnd N) (7 * N) (by unfold rightEnd; omega)
    push_cast at this
    linarith

/-- The integral of the interpolated summand over the shifted rectangle. -/
def rectangleIntegral (N : ℕ) (y₁ y₂ : ℝ) : ℂ :=
  ∫ x in (leftEnd N : ℝ) / N..(rightEnd N : ℝ) / N,
    ∫ u in 1 - (rightEnd N : ℝ) / N..1 - (leftEnd N : ℝ) / N,
      exp (levelExponent N (x + y₁ * I) (u + y₂ * I))

/-- The double sum over the rectangle. -/
def rectangleSum (N : ℕ) : ℂ :=
  ∑ k ∈ Finset.Ico (leftEnd N) (rightEnd N),
    ∑ l ∈ Finset.Ico (N - rightEnd N) (N - leftEnd N),
      exp (levelExponent N ((2 * k + 1) / (2 * N)) ((2 * l + 1) / (2 * N)))

/-- A bound of the summand on the strip over the rectangle by a bound of the potential. -/
theorem norm_exp_mul_le {x u y₁ y₂ r v : ℝ}
    (h : ‖exp (levelExponent N (x + y₁ * I) (u + y₂ * I))‖ ≤
      Real.exp (N * (potential (x + y₁ * I) (u + y₂ * I)).re + 2))
    (hr : (potential (x + y₁ * I) (u + y₂ * I)).re - r ≤ v) :
    ‖exp (levelExponent N (x + y₁ * I) (u + y₂ * I))‖ * Real.exp (-(N * r)) ≤
      Real.exp (N * v + 2) := by
  refine (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  linarith [mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]

theorem vert_mem_strip {x : ℝ} (hx : 0 < x) (hx' : x < 1) (y : ℝ) :
    (x : ℂ) + y * I ∈ strip := by
  simpa [strip] using And.intro hx hx'

/-- The two derivatives of the summand. -/
theorem differentiableOn_exp_levelExponent (hN : 0 < N) {w : ℂ} (hw : w ∈ strip) :
    DifferentiableOn ℂ (fun t => exp (levelExponent N t w)) strip ∧
      DifferentiableOn ℂ (fun u => exp (levelExponent N w u)) strip := by
  refine ⟨fun t ht => ?_, fun u hu => ?_⟩
  · have := hasDerivAt_levelExponent hN (p := 0) (q := w) 1 0 (z := t) (by simpa using ht)
      (by simpa using hw)
    simp only [zero_add, mul_one, mul_zero, add_zero] at this
    exact this.cexp.differentiableAt.differentiableWithinAt
  · have := hasDerivAt_levelExponent hN (p := w) (q := 0) 0 1 (z := u) (by simpa using hw)
      (by simpa using hu)
    simp only [zero_add, mul_one, mul_zero, add_zero] at this
    exact this.cexp.differentiableAt.differentiableWithinAt

/-- The summand on the real rectangle is continuous. -/
theorem continuousOn_exp_levelExponent_real (hN : 600 ≤ N) :
    ContinuousOn (fun p : ℝ × ℝ => exp (levelExponent N p.1 p.2))
      (Icc ((leftEnd N : ℝ) / N) ((rightEnd N : ℝ) / N) ×ˢ
        Icc (1 - (rightEnd N : ℝ) / N) (1 - (leftEnd N : ℝ) / N)) := by
  obtain ⟨-, -, ha, hb⟩ := rectEnds hN
  refine (continuousOn_levelExponent (by omega)).1.cexp.comp
    (f := fun p : ℝ × ℝ => ((p.1 : ℂ), (p.2 : ℂ))) (by fun_prop) fun p hp => ⟨?_, ?_⟩
  · simp [strip]; constructor <;> linarith [hp.1.1, hp.1.2, ha.1, hb.2]
  · simp [strip]; constructor <;> linarith [hp.2.1, hp.2.2, ha.1, hb.2]

variable {t₀ u₀ : ℂ}

/-- Weighted bounds on the boundaries of the thin rectangles that turn sums into integrals. -/
theorem norm_exp_boundary_le (hs : IsSaddle t₀ u₀)
    (hexpN : ∀ t u : ℂ, t.re ∈ Icc (1 / 25 : ℝ) (7 / 20) → |t.im| ≤ 7 / 100 →
      u.re ∈ Icc (13 / 20 : ℝ) (24 / 25) → |u.im| ≤ 7 / 100 →
        ‖exp (levelExponent N t u)‖ ≤ Real.exp (N * (potential t u).re + 2))
    {x u y₁ y₂ : ℝ} (hx : x ∈ Icc (1 / 25 : ℝ) (7 / 20)) (hu : u ∈ Icc (13 / 20 : ℝ) (24 / 25)) :
    (|y₁| + |y₂| = 1 / 20 → ‖exp (levelExponent N (x + y₁ * I) (u + y₂ * I))‖ ≤
      Real.exp (N * ((potential t₀ u₀).re - 1 / 2000) + 2) *
        Real.exp (2 * Real.pi * N * (1 / 20))) ∧
    (((x ≤ 1 / 24 ∨ 1 / 3 ≤ x) ∨ (1 - u ≤ 1 / 24 ∨ 1 / 3 ≤ 1 - u)) → |y₁| + |y₂| ≤ 1 / 20 →
      ‖exp (levelExponent N (x + y₁ * I) (u + y₂ * I))‖ *
        Real.exp (-(2 * Real.pi * N * (|y₁| + |y₂|))) ≤
      Real.exp (N * ((potential t₀ u₀).re - 1 / 2000) + 2)) := by
  have hv := realPeak_sub_le hs
  have h1 := abs_nonneg y₁
  have h2 := abs_nonneg y₂
  refine ⟨fun hy => ?_, fun he hy => ?_⟩
  · have h := norm_exp_mul_le (N := N) (r := 2 * Real.pi * (1 / 20))
      (v := (potential t₀ u₀).re - 1 / 2000)
      (hexpN ((x : ℂ) + y₁ * I) ((u : ℂ) + y₂ * I) (by simpa using hx) (by simp; linarith)
        (by simpa using hu) (by simp; linarith))
      (by have := re_potential_line_le hx hu hy; linarith)
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at h
    rwa [show 2 * Real.pi * N * (1 / 20) = N * (2 * Real.pi * (1 / 20)) by ring]
  · rw [show 2 * Real.pi * N * (|y₁| + |y₂|) = N * (2 * Real.pi * (|y₁| + |y₂|)) by ring]
    refine norm_exp_mul_le (hexpN ((x : ℂ) + y₁ * I) ((u : ℂ) + y₂ * I) (by simpa using hx)
      (by simp; linarith) (by simpa using hu) (by simp; linarith)) ?_
    obtain ⟨z₁, z₂, s, hs', hz', e₁, e₂⟩ : ∃ z₁ z₂ s : ℝ, s ∈ Icc (0 : ℝ) 1 ∧
        |z₁| + |z₂| = 1 / 20 ∧ y₁ = s * z₁ ∧ y₂ = s * z₂ := by
      rcases eq_or_lt_of_le (add_nonneg h1 h2) with h0 | h0
      · refine ⟨1 / 20, 0, 0, left_mem_Icc.2 zero_le_one, by norm_num, ?_, ?_⟩ <;>
          simp <;> exact abs_eq_zero.1 (by linarith)
      · refine ⟨y₁ / (20 * (|y₁| + |y₂|)), y₂ / (20 * (|y₁| + |y₂|)), 20 * (|y₁| + |y₂|),
          ⟨by positivity, by linarith⟩, ?_, by field_simp, by field_simp⟩
        rw [abs_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 20 * (|y₁| + |y₂|))]
        field_simp
    have := re_potential_side_le hs hx hu he hz' hs'
    rw [e₁, e₂, abs_mul, abs_mul, abs_of_nonneg hs'.1, ← mul_add, hz', mul_one_div]
    linarith

/-- The error term of a single sum. -/
theorem sum_error_le {L B : ℝ} (hL : L ≤ 1) (hB : 0 ≤ B) :
    (N : ℝ) * (4 * L * (B * Real.exp (2 * Real.pi * N * (1 / 20))) *
      Real.exp (-(2 * Real.pi * N * (1 / 20))) + 4 * (1 / 20) * B) ≤ 5 * N * B := by
  rw [mul_assoc (4 * L), mul_assoc B, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  nlinarith [mul_le_mul_of_nonneg_left hL (mul_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N) hB)]

/-- The exponential factor on the lines is at most `1 / 2`. -/
theorem exp_line_le (hN : 600 ≤ N) : Real.exp (-(2 * Real.pi * N * (1 / 20))) ≤ 1 / 2 := by
  rw [Real.exp_neg, one_div (2 : ℝ)]
  refine inv_anti₀ two_pos (le_trans ?_ (Real.add_one_le_exp _))
  have : (600 : ℝ) ≤ N := Nat.ofNat_le_cast.2 hN
  nlinarith [Real.pi_gt_three]

/-- The sum in the first variable at a fixed real value of the second. -/
theorem norm_sum_fst_sub_le (hs : IsSaddle t₀ u₀) (hN : 600 ≤ N)
    (hexpN : ∀ t u : ℂ, t.re ∈ Icc (1 / 25 : ℝ) (7 / 20) → |t.im| ≤ 7 / 100 →
      u.re ∈ Icc (13 / 20 : ℝ) (24 / 25) → |u.im| ≤ 7 / 100 →
        ‖exp (levelExponent N t u)‖ ≤ Real.exp (N * (potential t u).re + 2))
    {u : ℝ} (hu : u ∈ Icc (13 / 20 : ℝ) (24 / 25)) :
    ‖(∑ k ∈ Finset.Ico (leftEnd N) (rightEnd N), exp (levelExponent N ((2 * k + 1) / (2 * N)) u)) -
        N * ∫ x : ℝ in (leftEnd N : ℝ) / N..(rightEnd N : ℝ) / N, exp (levelExponent N x u)‖ ≤
      5 * N * Real.exp (N * ((potential t₀ u₀).re - 1 / 2000) + 2) := by
  obtain ⟨hle, -, ha, hb⟩ := rectEnds hN
  have hN0 : 0 < N := by omega
  have hab : (leftEnd N : ℝ) / N ≤ (rightEnd N : ℝ) / N := by linarith [ha.2, hb.1]
  have e0 : (u : ℂ) = (u : ℂ) + ((0 : ℝ) : ℂ) * I := by simp
  have huS : (u : ℂ) ∈ strip := by
    rw [e0]
    exact vert_mem_strip (by linarith [hu.1]) (by linarith [hu.2]) 0
  set B := Real.exp (N * ((potential t₀ u₀).re - 1 / 2000) + 2)
  refine (norm_sum_sub_integral_le (f := fun t => exp (levelExponent N t u)) (Y := 1 / 20)
    (M := B * Real.exp (2 * Real.pi * N * (1 / 20))) (S := B) isOpen_strip
    (differentiableOn_exp_levelExponent hN0 huS).1 hN0 hle (by norm_num) (exp_line_le hN)
    (fun z h1 h2 _ => ⟨by linarith [ha.1], by linarith [hb.2]⟩)
    (fun x hx y hy => ?_) fun x hx y hy => ?_).trans
      (sum_error_le (by linarith [ha.1, hb.2]) (Real.exp_pos _).le)
  · rw [e0]
    exact (norm_exp_boundary_le hs hexpN ⟨ha.1.trans hx.1, hx.2.trans hb.2⟩ hu).1
      (by simpa using hy)
  · have hx' : x ∈ Icc (1 / 25 : ℝ) (7 / 20) := by
      rcases hx with rfl | rfl <;> constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
    have he : x ≤ 1 / 24 ∨ 1 / 3 ≤ x := by
      rcases hx with rfl | rfl
      exacts [Or.inl ha.2, Or.inr hb.1]
    have h := (norm_exp_boundary_le hs hexpN hx' hu (y₁ := y) (y₂ := 0)).2 (Or.inl he)
      (by simpa using hy)
    simpa [B] using h

/-- The sum in the second variable at a fixed real value of the first. -/
theorem norm_sum_snd_sub_le (hs : IsSaddle t₀ u₀) (hN : 600 ≤ N)
    (hexpN : ∀ t u : ℂ, t.re ∈ Icc (1 / 25 : ℝ) (7 / 20) → |t.im| ≤ 7 / 100 →
      u.re ∈ Icc (13 / 20 : ℝ) (24 / 25) → |u.im| ≤ 7 / 100 →
        ‖exp (levelExponent N t u)‖ ≤ Real.exp (N * (potential t u).re + 2))
    {x : ℝ} (hx : x ∈ Icc (1 / 25 : ℝ) (7 / 20)) :
    ‖(∑ l ∈ Finset.Ico (N - rightEnd N) (N - leftEnd N),
        exp (levelExponent N x ((2 * l + 1) / (2 * N)))) -
        N * ∫ u : ℝ in 1 - (rightEnd N : ℝ) / N..1 - (leftEnd N : ℝ) / N,
          exp (levelExponent N x u)‖ ≤
      5 * N * Real.exp (N * ((potential t₀ u₀).re - 1 / 2000) + 2) := by
  obtain ⟨hle, hle', ha, hb⟩ := rectEnds hN
  have hN0 : 0 < N := by omega
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN0
  have ec : ((N - rightEnd N : ℕ) : ℝ) / N = 1 - (rightEnd N : ℝ) / N := by
    rw [Nat.cast_sub hle', sub_div, div_self hN'.ne']
  have ed : ((N - leftEnd N : ℕ) : ℝ) / N = 1 - (leftEnd N : ℝ) / N := by
    rw [Nat.cast_sub (hle.trans hle'), sub_div, div_self hN'.ne']
  have e0 : (x : ℂ) = (x : ℂ) + ((0 : ℝ) : ℂ) * I := by simp
  have hxS : (x : ℂ) ∈ strip := by
    rw [e0]
    exact vert_mem_strip (by linarith [hx.1]) (by linarith [hx.2]) 0
  set B := Real.exp (N * ((potential t₀ u₀).re - 1 / 2000) + 2)
  have h := norm_sum_sub_integral_le (f := fun u => exp (levelExponent N x u)) (Y := 1 / 20)
    (M := B * Real.exp (2 * Real.pi * N * (1 / 20))) (S := B) isOpen_strip
    (differentiableOn_exp_levelExponent hN0 hxS).2 hN0 (n := N - rightEnd N) (m := N - leftEnd N)
    (by omega) (by norm_num) (exp_line_le hN)
    (fun z h1 h2 _ => ?_) (fun u hu y hy => ?_) fun u hu y hy => ?_
  · rw [ec, ed] at h
    exact h.trans (sum_error_le (by linarith [ha.1, hb.2]) (Real.exp_pos _).le)
  · rw [ec] at h1
    rw [ed] at h2
    exact ⟨by linarith [hb.2], by linarith [ha.1]⟩
  · rw [ec, ed] at hu
    rw [e0]
    exact (norm_exp_boundary_le hs hexpN hx
      ⟨by linarith [hu.1, hb.2], by linarith [hu.2, ha.1]⟩).1 (by simpa using hy)
  · rw [ec, ed] at hu
    have hu' : u ∈ Icc (13 / 20 : ℝ) (24 / 25) := by
      rcases hu with rfl | rfl <;> constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
    have he : 1 - u ≤ 1 / 24 ∨ 1 / 3 ≤ 1 - u := by
      rcases hu with rfl | rfl <;> rw [sub_sub_cancel]
      exacts [Or.inr hb.1, Or.inl ha.2]
    have h := (norm_exp_boundary_le hs hexpN hx hu' (y₁ := 0) (y₂ := y)).2 (Or.inr he)
      (by simpa using hy)
    simpa [B] using h

/-- The double sum is `N²` times the integral over the real rectangle up to an exponentially
smaller error. -/
theorem norm_sum_sub_real_integral_le (hs : IsSaddle t₀ u₀) (hN : 600 ≤ N)
    (hexpN : ∀ t u : ℂ, t.re ∈ Icc (1 / 25 : ℝ) (7 / 20) → |t.im| ≤ 7 / 100 →
      u.re ∈ Icc (13 / 20 : ℝ) (24 / 25) → |u.im| ≤ 7 / 100 →
        ‖exp (levelExponent N t u)‖ ≤ Real.exp (N * (potential t u).re + 2)) :
    ‖rectangleSum N - N ^ 2 * rectangleIntegral N 0 0‖ ≤
      10 * (N : ℝ) ^ 2 * Real.exp (N * ((potential t₀ u₀).re - 1 / 2000) + 2) := by
  obtain ⟨hle, hle', ha, hb⟩ := rectEnds hN
  have hF0 := continuousOn_exp_levelExponent_real hN
  have hN0 : 0 < N := by omega
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN0
  simp only [rectangleIntegral, ofReal_zero, zero_mul, add_zero]
  set n := leftEnd N
  set m := rightEnd N
  set a : ℝ := (n : ℝ) / N
  set b : ℝ := (m : ℝ) / N
  set B := Real.exp (N * ((potential t₀ u₀).re - 1 / 2000) + 2)
  have hab : a ≤ b := div_le_div_of_nonneg_right (Nat.cast_le.2 hle) hN'.le
  have ec : ((N - m : ℕ) : ℝ) / N = 1 - b := by
    rw [Nat.cast_sub hle', sub_div, div_self hN'.ne']
  have ed : ((N - n : ℕ) : ℝ) / N = 1 - a := by
    rw [Nat.cast_sub (hle.trans hle'), sub_div, div_self hN'.ne']
  have hX : ∀ {x : ℝ}, x ∈ Icc a b → x ∈ Icc (1 / 25 : ℝ) (7 / 20) :=
    fun hx => ⟨ha.1.trans hx.1, hx.2.trans hb.2⟩
  have hU : ∀ {u : ℝ}, u ∈ Icc (1 - b) (1 - a) → u ∈ Icc (13 / 20 : ℝ) (24 / 25) :=
    fun hu => ⟨by linarith [hu.1, hb.2], by linarith [hu.2, ha.1]⟩
  have hB0 : 0 ≤ B := (Real.exp_pos _).le
  set F : ℂ → ℂ → ℂ := fun t u => exp (levelExponent N t u)
  have hZ : ∀ y : ℝ, (y : ℂ) = (y : ℂ) + ((0 : ℝ) : ℂ) * I := fun y => by simp
  have hcast : ∀ l : ℕ, (2 * (l : ℂ) + 1) / (2 * N) = (((2 * l + 1) / (2 * N) : ℝ) : ℂ) :=
    fun l => by push_cast; rfl
  have hlmem : ∀ l ∈ Finset.Ico (N - m) (N - n),
      ((2 * l + 1) / (2 * N) : ℝ) ∈ Icc (1 - b) (1 - a) := by
    intro l hl
    rw [Finset.mem_Ico] at hl
    rw [← ec, ← ed]
    constructor <;> rw [div_le_div_iff₀ (by positivity) (by positivity)]
    · have : ((N - m : ℕ) : ℝ) ≤ l := Nat.cast_le.2 hl.1
      nlinarith
    · have : (l : ℝ) + 1 ≤ (N - n : ℕ) := by exact_mod_cast hl.2
      nlinarith
  have step1 : ∀ l ∈ Finset.Ico (N - m) (N - n),
      ‖(∑ k ∈ Finset.Ico n m, F ((2 * k + 1) / (2 * N)) ((2 * l + 1) / (2 * N))) -
        N * ∫ x : ℝ in a..b, F x ((2 * l + 1) / (2 * N))‖ ≤ 5 * N * B := fun l hl => by
    rw [hcast]
    exact norm_sum_fst_sub_le hs hN hexpN (hU (hlmem l hl))
  have step2 : ∀ x ∈ Icc a b,
      ‖(∑ l ∈ Finset.Ico (N - m) (N - n), F x ((2 * l + 1) / (2 * N))) -
        N * ∫ u : ℝ in (1 - b)..(1 - a), F x u‖ ≤ 5 * N * B :=
    fun x hx => norm_sum_snd_sub_le hs hN hexpN (hX hx)
  have hint1 : ∀ l ∈ Finset.Ico (N - m) (N - n),
      ContinuousOn (fun x : ℝ => F x ((2 * l + 1) / (2 * N))) (Icc a b) := fun l hl => by
    rw [hcast]
    exact hF0.comp (f := fun x : ℝ => (x, ((2 * l + 1) / (2 * N) : ℝ))) (by fun_prop)
      fun x hx => ⟨hx, hlmem l hl⟩
  set R₀ := ∫ x in a..b, ∫ u in (1 - b)..(1 - a), F x u
  have hcontU : ContinuousOn (fun x : ℝ => ∫ u in (1 - b)..(1 - a), F x u) (Icc a b) := by
    simp only [intervalIntegral.integral_of_le (show 1 - b ≤ 1 - a by linarith),
      ← integral_Icc_eq_integral_Ioc]
    obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hF0
    exact continuousOn_of_dominated (bound := fun _ => C)
      (fun x hx => (hF0.comp (f := fun u : ℝ => (x, u)) (by fun_prop)
        fun u hu => ⟨hx, hu⟩).aestronglyMeasurable measurableSet_Icc)
      (fun x hx => (ae_restrict_iff' measurableSet_Icc).2
        (Eventually.of_forall fun u hu => hC (x, u) ⟨hx, hu⟩)) (integrable_const C)
      ((ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun u hu =>
        hF0.comp (f := fun x : ℝ => (x, u)) (by fun_prop) fun x hx => ⟨hx, hu⟩))
  have e1 : rectangleSum N = ∑ l ∈ Finset.Ico (N - m) (N - n),
      ∑ k ∈ Finset.Ico n m, F ((2 * k + 1) / (2 * N)) ((2 * l + 1) / (2 * N)) :=
    Finset.sum_comm
  have e2 : ∑ l ∈ Finset.Ico (N - m) (N - n), (N : ℂ) * ∫ x : ℝ in a..b, F x ((2 * l + 1) / (2 * N))
      = N * ∫ x : ℝ in a..b, ∑ l ∈ Finset.Ico (N - m) (N - n), F x ((2 * l + 1) / (2 * N)) := by
    rw [intervalIntegral.integral_finsetSum, Finset.mul_sum]
    exact fun l hl => (hint1 l hl).intervalIntegrable_of_Icc hab
  have hcard : ((Finset.Ico (N - m) (N - n)).card : ℝ) ≤ N := by
    rw [Nat.card_Ico]
    exact Nat.cast_le.2 (by omega)
  have hc₁ : ContinuousOn (fun x : ℝ => ∑ l ∈ Finset.Ico (N - m) (N - n),
      F x ((2 * l + 1) / (2 * N))) (Icc a b) := continuousOn_finsetSum _ hint1
  have hc₂ : ContinuousOn (fun x : ℝ => (N : ℂ) * ∫ u in (1 - b)..(1 - a), F x u) (Icc a b) :=
    continuousOn_const.mul hcontU
  calc ‖rectangleSum N - N ^ 2 * R₀‖ = ‖(∑ l ∈ Finset.Ico (N - m) (N - n),
        ((∑ k ∈ Finset.Ico n m, F ((2 * k + 1) / (2 * N)) ((2 * l + 1) / (2 * N))) -
          N * ∫ x : ℝ in a..b, F x ((2 * l + 1) / (2 * N)))) +
        N * ∫ x : ℝ in a..b, ((∑ l ∈ Finset.Ico (N - m) (N - n), F x ((2 * l + 1) / (2 * N))) -
          N * ∫ u in (1 - b)..(1 - a), F x u)‖ := by
        rw [Finset.sum_sub_distrib, ← e1, e2, intervalIntegral.integral_sub
          (hc₁.intervalIntegrable_of_Icc hab) (hc₂.intervalIntegrable_of_Icc hab),
          intervalIntegral.integral_const_mul]
        congr 1
        ring
    _ ≤ (Finset.Ico (N - m) (N - n)).card * (5 * N * B) + N * (5 * N * B * |b - a|) := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [← nsmul_eq_mul, ← Finset.sum_const]
          exact norm_sum_le_of_le _ step1
        · rw [norm_mul, Complex.norm_natCast]
          refine mul_le_mul_of_nonneg_left ?_ hN'.le
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => step2 x ?_
          exact Ioc_subset_Icc_self (uIoc_of_le hab ▸ hx)
    _ ≤ N * (5 * N * B) + N * (5 * N * B * 1) := by
        gcongr
        rw [abs_of_nonneg (by linarith)]
        linarith [ha.1, hb.2]
    _ = _ := by ring

/-- The summand during the shift, over the edges of the rectangle. -/
theorem norm_exp_diag_le (hs : IsSaddle t₀ u₀)
    (hexpN : ∀ t u : ℂ, t.re ∈ Icc (1 / 25 : ℝ) (7 / 20) → |t.im| ≤ 7 / 100 →
      u.re ∈ Icc (13 / 20 : ℝ) (24 / 25) → |u.im| ≤ 7 / 100 →
        ‖exp (levelExponent N t u)‖ ≤ Real.exp (N * (potential t u).re + 2))
    {s x u : ℝ} (hx : x ∈ Icc (1 / 25 : ℝ) (7 / 20)) (hu : u ∈ Icc (13 / 20 : ℝ) (24 / 25))
    (he : (x ≤ 1 / 24 ∨ 1 / 3 ≤ x) ∨ (1 - u ≤ 1 / 24 ∨ 1 / 3 ≤ 1 - u))
    (hs' : s ∈ Icc (0 : ℝ) 1) :
    ‖exp (levelExponent N (x + s * (t₀.im * I)) (u + s * (u₀.im * I)))‖ ≤
      Real.exp (N * ((potential t₀ u₀).re - 1 / 2000) + 2) := by
  have him : ∀ {y : ℝ}, y ∈ Icc (0 : ℝ) (7 / 100) → |s * y| ≤ 7 / 100 := fun hy => by
    rw [abs_of_nonneg (mul_nonneg hs'.1 hy.1)]
    exact (mul_le_of_le_one_left hy.1 hs'.2).trans hy.2
  rw [vert_re x, vert_re u]
  have := norm_exp_mul_le (N := N) (r := 0) (v := (potential t₀ u₀).re - 1 / 2000)
    (hexpN ((x : ℂ) + ((s * t₀.im : ℝ) : ℂ) * I) ((u : ℂ) + ((s * u₀.im : ℝ) : ℂ) * I)
      (by simpa using hx) (by simpa using him hs.im_fst) (by simpa using hu)
      (by simpa using him hs.im_snd))
    (by linarith [re_potential_diag_le hs hx hu he hs'])
  simpa using this

/-- The derivatives of the shifted summand. -/
theorem hasDerivAt_exp_shift (hN : 0 < N) {s x u : ℝ} {c₁ c₂ : ℂ}
    (h₁ : (x : ℂ) + s * c₁ ∈ strip) (h₂ : (u : ℂ) + s * c₂ ∈ strip) :
    HasDerivAt (fun s : ℝ => exp (levelExponent N (x + s * c₁) (u + s * c₂)))
        (c₁ * (exp (levelExponent N (x + s * c₁) (u + s * c₂)) *
            levelExponentFst N (x + s * c₁) (u + s * c₂)) +
          c₂ * (exp (levelExponent N (x + s * c₁) (u + s * c₂)) *
            levelExponentSnd N (x + s * c₁) (u + s * c₂))) s ∧
      HasDerivAt (fun x : ℝ => exp (levelExponent N (x + s * c₁) (u + s * c₂)))
        (exp (levelExponent N (x + s * c₁) (u + s * c₂)) *
          levelExponentFst N (x + s * c₁) (u + s * c₂)) x ∧
      HasDerivAt (fun u : ℝ => exp (levelExponent N (x + s * c₁) (u + s * c₂)))
        (exp (levelExponent N (x + s * c₁) (u + s * c₂)) *
          levelExponentSnd N (x + s * c₁) (u + s * c₂)) u := by
  refine ⟨?_, ?_, ?_⟩
  · exact ((hasDerivAt_levelExponent hN c₁ c₂ (z := (s : ℂ)) h₁ h₂).cexp.congr_deriv
      (by ring)).comp_ofReal
  · have := (hasDerivAt_levelExponent hN (p := (s : ℂ) * c₁) (q := (u : ℂ) + s * c₂) 1 0
      (z := (x : ℂ)) (by simpa [add_comm] using h₁) (by simpa using h₂)).cexp
    simp only [mul_one, mul_zero, add_zero] at this
    simpa only [add_comm ((s : ℂ) * c₁)] using this.comp_ofReal
  · have := (hasDerivAt_levelExponent hN (p := (x : ℂ) + s * c₁) (q := (s : ℂ) * c₂) 0 1
      (z := (u : ℂ)) (by simpa using h₁) (by simpa [add_comm] using h₂)).cexp
    simp only [mul_one, mul_zero, add_zero, zero_add] at this
    simpa only [add_comm ((s : ℂ) * c₂)] using this.comp_ofReal

/-- The shifted summand and its derivatives are continuous. -/
theorem continuousOn_exp_shift (hN : 0 < N) {Z : Set (ℝ × ℝ × ℝ)} {c₁ c₂ : ℂ}
    (h : ∀ p ∈ Z, (p.2.1 : ℂ) + p.1 * c₁ ∈ strip ∧ (p.2.2 : ℂ) + p.1 * c₂ ∈ strip) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ =>
        exp (levelExponent N (p.2.1 + p.1 * c₁) (p.2.2 + p.1 * c₂))) Z ∧
      ContinuousOn (fun p : ℝ × ℝ × ℝ =>
        exp (levelExponent N (p.2.1 + p.1 * c₁) (p.2.2 + p.1 * c₂)) *
          levelExponentFst N (p.2.1 + p.1 * c₁) (p.2.2 + p.1 * c₂)) Z ∧
      ContinuousOn (fun p : ℝ × ℝ × ℝ =>
        exp (levelExponent N (p.2.1 + p.1 * c₁) (p.2.2 + p.1 * c₂)) *
          levelExponentSnd N (p.2.1 + p.1 * c₁) (p.2.2 + p.1 * c₂)) Z := by
  obtain ⟨hc0, hc1, hc2⟩ := continuousOn_levelExponent hN
  have hm : MapsTo (fun p : ℝ × ℝ × ℝ => ((p.2.1 : ℂ) + p.1 * c₁, (p.2.2 : ℂ) + p.1 * c₂)) Z
      (strip ×ˢ strip) := fun p hp => h p hp
  have hφ : ContinuousOn
      (fun p : ℝ × ℝ × ℝ => ((p.2.1 : ℂ) + p.1 * c₁, (p.2.2 : ℂ) + p.1 * c₂)) Z := by fun_prop
  have g0 : ContinuousOn (fun q : ℂ × ℂ => exp (levelExponent N q.1 q.2)) (strip ×ˢ strip) :=
    hc0.cexp
  have g1 : ContinuousOn (fun q : ℂ × ℂ => exp (levelExponent N q.1 q.2) *
      levelExponentFst N q.1 q.2) (strip ×ˢ strip) := g0.mul hc1
  have g2 : ContinuousOn (fun q : ℂ × ℂ => exp (levelExponent N q.1 q.2) *
      levelExponentSnd N q.1 q.2) (strip ×ˢ strip) := g0.mul hc2
  have r0 := g0.comp hφ hm
  have r1 := g1.comp hφ hm
  have r2 := g2.comp hφ hm
  simp only [Function.comp_def] at r0 r1 r2
  exact ⟨r0, r1, r2⟩

/-- Shifting the rectangle to the height of the saddle changes the integral exponentially little. -/
theorem norm_shift_sub_le (hs : IsSaddle t₀ u₀) (hN : 600 ≤ N)
    (hexpN : ∀ t u : ℂ, t.re ∈ Icc (1 / 25 : ℝ) (7 / 20) → |t.im| ≤ 7 / 100 →
      u.re ∈ Icc (13 / 20 : ℝ) (24 / 25) → |u.im| ≤ 7 / 100 →
        ‖exp (levelExponent N t u)‖ ≤ Real.exp (N * (potential t u).re + 2)) :
    ‖rectangleIntegral N t₀.im u₀.im - rectangleIntegral N 0 0‖ ≤
      Real.exp (N * ((potential t₀ u₀).re - 1 / 2000) + 2) := by
  obtain ⟨hle, -, ha, hb⟩ := rectEnds hN
  have hN0 : 0 < N := by omega
  simp only [rectangleIntegral, ofReal_zero, zero_mul, add_zero]
  set a : ℝ := (leftEnd N : ℝ) / N
  set b : ℝ := (rightEnd N : ℝ) / N
  have hB0 := (Real.exp_pos (N * ((potential t₀ u₀).re - 1 / 2000) + 2)).le
  have hab : a ≤ b := div_le_div_of_nonneg_right (Nat.cast_le.2 hle) (Nat.cast_nonneg N)
  obtain ⟨hy1, hy1'⟩ := hs.im_fst
  obtain ⟨hy2, hy2'⟩ := hs.im_snd
  have hmem : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc a b ×ˢ Icc (1 - b) (1 - a),
      (p.2.1 : ℂ) + p.1 * (t₀.im * I) ∈ strip ∧ (p.2.2 : ℂ) + p.1 * (u₀.im * I) ∈ strip := by
    intro p hp
    rw [vert_re p.2.1, vert_re p.2.2]
    exact ⟨vert_mem_strip (by linarith [hp.2.1.1, ha.1]) (by linarith [hp.2.1.2, hb.2]) _,
      vert_mem_strip (by linarith [hp.2.2.1, hb.2]) (by linarith [hp.2.2.2, ha.1]) _⟩
  have hX : ∀ {x : ℝ}, x ∈ Icc a b → x ∈ Icc (1 / 25 : ℝ) (7 / 20) :=
    fun hx => ⟨ha.1.trans hx.1, hx.2.trans hb.2⟩
  have hU : ∀ {u : ℝ}, u ∈ Icc (1 - b) (1 - a) → u ∈ Icc (13 / 20 : ℝ) (24 / 25) :=
    fun hu => ⟨by linarith [hu.1, hb.2], by linarith [hu.2, ha.1]⟩
  obtain ⟨k0, k1, k2⟩ := continuousOn_exp_shift hN0 hmem
  have := norm_sub_le_of_diagonal_shift
    (F := fun s x u => exp (levelExponent N (x + s * (t₀.im * I)) (u + s * (u₀.im * I))))
    (F₁ := fun s x u => exp (levelExponent N (x + s * (t₀.im * I)) (u + s * (u₀.im * I))) *
      levelExponentFst N (x + s * (t₀.im * I)) (u + s * (u₀.im * I)))
    (F₂ := fun s x u => exp (levelExponent N (x + s * (t₀.im * I)) (u + s * (u₀.im * I))) *
      levelExponentSnd N (x + s * (t₀.im * I)) (u + s * (u₀.im * I)))
    hab (show 1 - b ≤ 1 - a by linarith) (t₀.im * I) (u₀.im * I) k0 k1 k2
    (fun s hs' x hx u hu => (hasDerivAt_exp_shift hN0 (hmem (s, x, u) ⟨hs', hx, hu⟩).1
      (hmem (s, x, u) ⟨hs', hx, hu⟩).2).1)
    (fun s hs' x hx u hu => (hasDerivAt_exp_shift hN0 (hmem (s, x, u) ⟨hs', hx, hu⟩).1
      (hmem (s, x, u) ⟨hs', hx, hu⟩).2).2.1)
    (fun s hs' x hx u hu => (hasDerivAt_exp_shift hN0 (hmem (s, x, u) ⟨hs', hx, hu⟩).1
      (hmem (s, x, u) ⟨hs', hx, hu⟩).2).2.2)
    (fun s hs' u hu => ⟨norm_exp_diag_le hs hexpN (hX (left_mem_Icc.2 hab)) (hU hu)
        (Or.inl (Or.inl ha.2)) hs',
      norm_exp_diag_le hs hexpN (hX (right_mem_Icc.2 hab)) (hU hu) (Or.inl (Or.inr hb.1)) hs'⟩)
    fun s hs' x hx => ⟨norm_exp_diag_le hs hexpN (hX hx) (hU (left_mem_Icc.2 (by linarith)))
        (Or.inr (Or.inr (by rw [sub_sub_cancel]; exact hb.1))) hs',
      norm_exp_diag_le hs hexpN (hX hx) (hU (right_mem_Icc.2 (by linarith)))
        (Or.inr (Or.inl (by rw [sub_sub_cancel]; exact ha.2))) hs'⟩
  simp only [ofReal_one, one_mul, ofReal_zero, zero_mul, add_zero, norm_mul, norm_I, mul_one,
    norm_real, Real.norm_eq_abs, abs_of_nonneg hy1, abs_of_nonneg hy2] at this
  refine this.trans ?_
  nlinarith [mul_nonneg hB0 hy1, mul_nonneg hB0 hy2, ha.1, hb.2]

/-- The double sum is `N²` times the integral over the rectangle at the height of the saddle, up
to an exponentially smaller error. -/
theorem eventually_norm_sum_sub_integral_le (hs : IsSaddle t₀ u₀) :
    ∀ᶠ N : ℕ in atTop, ‖rectangleSum N - N ^ 2 * rectangleIntegral N t₀.im u₀.im‖ ≤
      20 * (N : ℝ) ^ 2 * Real.exp (N * ((potential t₀ u₀).re - 1 / 2000) + 2) := by
  filter_upwards [eventually_norm_exp_levelExponent_le, eventually_ge_atTop 600] with N hexpN hN
  calc ‖rectangleSum N - N ^ 2 * rectangleIntegral N t₀.im u₀.im‖
      = ‖(rectangleSum N - N ^ 2 * rectangleIntegral N 0 0) -
          N ^ 2 * (rectangleIntegral N t₀.im u₀.im - rectangleIntegral N 0 0)‖ := by
        congr 1; ring
    _ ≤ 10 * (N : ℝ) ^ 2 * Real.exp (N * ((potential t₀ u₀).re - 1 / 2000) + 2) +
        (N : ℝ) ^ 2 * Real.exp (N * ((potential t₀ u₀).re - 1 / 2000) + 2) := by
        refine (norm_sub_le _ _).trans (add_le_add (norm_sum_sub_real_integral_le hs hN hexpN) ?_)
        rw [norm_mul, norm_pow, Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_left (norm_shift_sub_le hs hN hexpN) (by positivity)
    _ ≤ _ := by nlinarith [sq_nonneg (N : ℝ),
        Real.exp_pos (N * ((potential t₀ u₀).re - 1 / 2000) + 2)]

end Canon.FiveTwo

end
