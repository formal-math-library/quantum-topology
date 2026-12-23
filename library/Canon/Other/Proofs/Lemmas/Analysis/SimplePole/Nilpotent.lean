import Canon.Other.Proofs.Lemmas.Analysis.Jet
import Canon.Other.Proofs.Lemmas.Analysis.SimplePole.Inverse

/-!
# The normalised solution and nilpotent arguments

At a nilpotent residue the normalised solution is the tangential one, and the jet at zero of the
normalised solution of `z` times an equation is the normalised solution of the nilpotent equation
given by the jets.
-/

noncomputable section

open Set Filter Topology NormedSpace Finset Metric

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
  Canon.Jet.completeSpace_matrix

namespace Canon.SimplePole

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸] {C : 𝔸} {r : ℕ → 𝔸}
  {ρ M : ℝ}

/-- Near zero the holomorphic part differs from one by a multiple of the variable. -/
theorem exists_norm_holomorphicPart_sub_one_le (hC : IsNonResonant C)
    (hr : ∀ j, ‖r j‖ * ρ ^ j ≤ M) (hρ : 0 < ρ) :
    ∃ L, ∀ᶠ t in 𝓝 (0 : ℂ), ‖holomorphicPart C r t - 1‖ ≤ L * ‖t‖ := by
  obtain ⟨B, hB⟩ := exists_norm_coeff_mul_pow_le hC hr (half_pos hρ).le (half_lt_self hρ)
  set s := ρ / 2
  have hs : 0 < s := half_pos hρ
  clear_value s
  have hB0 : 0 ≤ B := (by positivity : (0 : ℝ) ≤ ‖coeff C r 0‖ * s ^ 0).trans (hB 0)
  refine ⟨2 * B / s, ?_⟩
  filter_upwards [ball_mem_nhds (0 : ℂ) (half_pos hs)] with t ht
  rw [mem_ball_zero_iff] at ht
  have ht' : ‖t‖ < s := ht.trans (half_lt_self hs)
  have hsum := summable_norm_pow_smul hB ht'
  have hu : HasSum (fun m : ℕ => B * ‖t‖ / s * (1 / 2) ^ m) (2 * B / s * ‖t‖) := by
    have := hasSum_geometric_two.mul_left (B * ‖t‖ / s)
    rwa [show B * ‖t‖ / s * 2 = 2 * B / s * ‖t‖ by ring] at this
  rw [holomorphicPart, hsum.of_norm.tsum_eq_zero_add]
  simp only [coeff_zero, pow_zero, one_smul, add_sub_cancel_left]
  refine tsum_of_norm_bounded hu fun m => ?_
  rw [norm_smul, norm_pow]
  have h1 : ‖coeff C r (m + 1)‖ ≤ B / s ^ (m + 1) := (le_div_iff₀ (pow_pos hs _)).2 (hB _)
  have h2 : ‖t‖ / s ≤ 1 / 2 := by rw [div_le_iff₀ hs]; linarith
  calc ‖t‖ ^ (m + 1) * ‖coeff C r (m + 1)‖ ≤ ‖t‖ ^ (m + 1) * (B / s ^ (m + 1)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = B * ‖t‖ / s * (‖t‖ / s) ^ m := by rw [div_pow, pow_succ, pow_succ]; ring
    _ ≤ B * ‖t‖ / s * (1 / 2) ^ m :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2 m) (by positivity)

/-- At a residue in a nilpotent space the normalised solution is the tangential one. -/
theorem isTangentialSolution_solution {I : Submodule ℂ 𝔸} {n : ℕ}
    (h : NilpotentODE.IsNilpotentSpace I n) (hC : C ∈ I) (hr : ∀ j, ‖r j‖ * ρ ^ j ≤ M)
    {b : ℝ} (hb : 0 < b) (hbρ : b ≤ ρ) :
    NilpotentODE.IsTangentialSolution C (fun t : ℝ => regularPart r t) (solution C r) b := by
  have hres := isNonResonant_of_isNilpotent
    (⟨n, h.pow_eq_zero hC le_rfl⟩ : IsNilpotent C)
  refine ⟨fun t ht => isSolutionOn_solution hres hr t ⟨ht.1, ht.2.trans_le hbρ⟩, ?_⟩
  obtain ⟨L, hL⟩ := exists_norm_holomorphicPart_sub_one_le hres hr (hb.trans_le hbρ)
  obtain ⟨K, hK0, hK⟩ := h.exists_norm_logConj_le hC
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun t : ℝ => K * L * t ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have := ((Real.continuousAt_rpow_const 0 (1 / 2 : ℝ) (Or.inr (by norm_num))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).const_mul (K * L)
    rwa [Real.zero_rpow (by norm_num), mul_zero] at this
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, ‖holomorphicPart C r t - 1‖ ≤ L * ‖(t : ℂ)‖ :=
    ((Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero).mono_left
      nhdsWithin_le_nhds).eventually hL
  filter_upwards [hev, Ioo_mem_nhdsGT one_pos] with t ht ht'
  have e : NilpotentODE.logExp (-C) t * solution C r t - 1 =
      exp (-(Real.log t : ℂ) • C) * (holomorphicPart C r t - 1) *
        exp ((Real.log t : ℂ) • C) := by
    rw [mul_sub, sub_mul, mul_one, NilpotentODE.exp_neg_smul_mul, solution,
      NilpotentODE.logExp_neg_eq, mul_assoc]
    rfl
  rw [e]
  refine (hK t ht'.1 ht'.2.le _).trans ?_
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht'.1] at ht
  calc K * ‖holomorphicPart C r t - 1‖ * t ^ (-(1 / 2) : ℝ)
      ≤ K * (L * t) * t ^ (-(1 / 2) : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht hK0)
          (Real.rpow_nonneg ht'.1.le _)
    _ = K * L * t ^ (1 / 2 : ℝ) := by
        rw [show (1 / 2 : ℝ) = 1 + -(1 / 2) by norm_num, Real.rpow_add ht'.1, Real.rpow_one]
        norm_num
        ring

/-! ### Jets -/

variable {n : ℕ}

omit [CompleteSpace 𝔸] in
theorem isNonResonant_zero : IsNonResonant (0 : 𝔸) :=
  isNonResonant_of_isNilpotent IsNilpotent.zero

/-- There is a disc of parameters on which the multiples of an element are non-resonant, with
uniformly bounded inverses. -/
theorem exists_ball_isNonResonant (C : 𝔸) :
    ∃ R K, 0 < R ∧ R ≤ 1 ∧ ∀ z ∈ ball (0 : ℂ) R, IsNonResonant (z • C) ∧
      ∀ m, 0 < m → ‖Ring.inverse (shifted (z • C) m)‖ ≤ K / m := by
  obtain ⟨K, hK⟩ := exists_eventually_norm_inverse_shifted_le (D := fun z : ℂ => z • C)
    (z₀ := (0 : ℂ)) (by fun_prop) (by simpa using isNonResonant_zero)
  obtain ⟨R, hR, h⟩ := Metric.eventually_nhds_iff_ball.1 hK
  exact ⟨min R 1, K, lt_min hR one_pos, min_le_right _ _,
    fun z hz => h z (ball_subset_ball (min_le_left _ _) hz)⟩

theorem differentiableOn_smul_coeff {R : ℝ} (hC : ∀ z ∈ ball (0 : ℂ) R, IsNonResonant (z • C))
    (r : ℕ → 𝔸) (m : ℕ) :
    DifferentiableOn ℂ (fun z : ℂ => coeff (z • C) (fun j => z • r j) m) (ball 0 R) :=
  differentiableOn_coeff (differentiableOn_id.smul_const C)
    (fun j => differentiableOn_id.smul_const (r j)) hC m

theorem analyticAt_smul_coeff (C : 𝔸) (r : ℕ → 𝔸) (m : ℕ) :
    AnalyticAt ℂ (fun z : ℂ => coeff (z • C) (fun j => z • r j) m) 0 := by
  obtain ⟨R, K, hR, -, hK⟩ := exists_ball_isNonResonant C
  exact (differentiableOn_smul_coeff (fun z hz => (hK z hz).1) r m).analyticAt
    (ball_mem_nhds _ hR)

theorem jet_smul_coeff (C : 𝔸) (r : ℕ → 𝔸) (m : ℕ) :
    Jet.jet n (fun z : ℂ => coeff (z • C) (fun j => z • r j) m) =
      coeff (Jet.shift n C) (fun j => Jet.shift n (r j)) m := by
  have hN := Jet.isNilpotentSpace_strictUpper (𝔸 := 𝔸) (n := n)
  have hres : IsNonResonant (Jet.shift n C) :=
    isNonResonant_of_isNilpotent ⟨n, hN.pow_eq_zero (Jet.shift_mem C) le_rfl⟩
  refine eq_coeff hres
    (a := fun m => Jet.jet n fun z : ℂ => coeff (z • C) (fun j => z • r j) m) ?_ ?_ m
  · simp only [coeff_zero]
    exact Jet.jet_one n
  intro m
  obtain ⟨R, K, hR, -, hK⟩ := exists_ball_isNonResonant C
  have hC' : AnalyticAt ℂ (fun z : ℂ => z • C) 0 := analyticAt_id.smul analyticAt_const
  have hr' : ∀ j, AnalyticAt ℂ (fun z : ℂ => z • r j) 0 :=
    fun j => analyticAt_id.smul analyticAt_const
  have hc := analyticAt_smul_coeff C r (m + 1)
  rw [← Jet.jet_const_smul]
  refine (Jet.jet_congr (g := fun z : ℂ => (z • C * coeff (z • C) (fun j => z • r j) (m + 1) +
      (-1 : ℂ) • (coeff (z • C) (fun j => z • r j) (m + 1) * z • C)) +
      ∑ j ∈ Finset.range (m + 1), z • r j * coeff (z • C) (fun j => z • r j) (m - j)) ?_).trans ?_
  · filter_upwards [ball_mem_nhds (0 : ℂ) hR] with z hz
    rw [smul_coeff_succ (hK z hz).1, bracket_apply, neg_one_smul, ← sub_eq_add_neg]
  · have hl : AnalyticAt ℂ
        (fun z : ℂ => z • C * coeff (z • C) (fun j => z • r j) (m + 1)) 0 := hC'.mul hc
    have hrt : AnalyticAt ℂ
        (fun z : ℂ => (-1 : ℂ) • (coeff (z • C) (fun j => z • r j) (m + 1) * z • C)) 0 :=
      (hc.mul hC').const_smul (c := (-1 : ℂ))
    have hs : ∀ j ∈ Finset.range (m + 1), AnalyticAt ℂ
        (fun z : ℂ => z • r j * coeff (z • C) (fun j => z • r j) (m - j)) 0 :=
      fun j _ => (hr' j).mul (analyticAt_smul_coeff C r (m - j))
    have hlr : AnalyticAt ℂ (fun z : ℂ => z • C * coeff (z • C) (fun j => z • r j) (m + 1) +
        (-1 : ℂ) • (coeff (z • C) (fun j => z • r j) (m + 1) * z • C)) 0 := hl.add hrt
    rw [Jet.jet_add hlr (Finset.analyticAt_fun_sum _ hs),
      Jet.jet_add hl hrt, Jet.jet_const_smul,
      Jet.jet_mul hC' hc, Jet.jet_mul hc hC', Jet.jet_id_smul,
      Jet.jet_sum _ hs,
      bracket_apply, neg_one_smul, ← sub_eq_add_neg]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Jet.jet_mul (hr' j) (analyticAt_smul_coeff C r (m - j)), Jet.jet_id_smul]

omit [CompleteSpace 𝔸] in
theorem norm_smul_mul_pow_le (hr : ∀ j, ‖r j‖ * ρ ^ j ≤ M) {z : ℂ} (hz : ‖z‖ ≤ 1) (hρ : 0 ≤ ρ)
    (j : ℕ) : ‖z • r j‖ * ρ ^ j ≤ M := by
  rw [norm_smul, mul_assoc]
  exact (mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) (pow_nonneg hρ j)) hz).trans (hr j)

theorem jet_smul_holomorphicPart (C : 𝔸) (hr : ∀ j, ‖r j‖ * ρ ^ j ≤ M) {t : ℂ} (ht : ‖t‖ < ρ) :
    Jet.jet n (fun z : ℂ => holomorphicPart (z • C) (fun j => z • r j) t) =
      holomorphicPart (Jet.shift n C) (fun j => Jet.shift n (r j)) t := by
  obtain ⟨R, K, hR, hR1, hK⟩ := exists_ball_isNonResonant C
  obtain ⟨s, hts, hsρ⟩ := exists_between ht
  have hs : 0 < s := (norm_nonneg _).trans_lt hts
  have hρ : 0 < ρ := hs.trans hsρ
  set B := max (K * M * s / (1 - s / ρ)) 1 ^ ⌈K * M * s / (1 - s / ρ)⌉₊ * ‖(1 : 𝔸)‖
  have hB : ∀ z ∈ ball (0 : ℂ) R, ∀ m,
      ‖coeff (z • C) (fun j => z • r j) m‖ * s ^ m ≤ B := fun z hz m => by
    refine norm_coeff_mul_pow_le (hK z hz).2 (fun j => ?_) hs.le (by positivity)
      ((div_lt_one hρ).2 hsρ) m
    rw [div_pow, mul_div_assoc', le_div_iff₀ (pow_pos hρ j), mul_right_comm]
    refine mul_le_mul_of_nonneg_right (norm_smul_mul_pow_le hr ?_ hρ.le j) (pow_nonneg hs.le j)
    exact ((mem_ball_zero_iff.1 hz).trans_le hR1).le
  have h := Jet.hasSum_jet (n := n)
    (F := fun m (z : ℂ) => t ^ m • coeff (z • C) (fun j => z • r j) m) hR
    ((summable_geometric_of_lt_one (by positivity : 0 ≤ ‖t‖ / s)
      ((div_lt_one hs).2 hts)).mul_left B)
    (fun m => (differentiableOn_smul_coeff (fun z hz => (hK z hz).1) r m).fun_const_smul _)
    fun m z hz => by
      rw [norm_smul, norm_pow, div_pow, mul_div_assoc', le_div_iff₀ (pow_pos hs m)]
      calc ‖t‖ ^ m * ‖coeff (z • C) (fun j => z • r j) m‖ * s ^ m
          = ‖coeff (z • C) (fun j => z • r j) m‖ * s ^ m * ‖t‖ ^ m := by ring
        _ ≤ B * ‖t‖ ^ m := mul_le_mul_of_nonneg_right (hB z hz m) (by positivity)
  simp only [Jet.jet_const_smul, jet_smul_coeff] at h
  exact h.tsum_eq.symm

theorem analyticAt_smul_holomorphicPart (C : 𝔸) (hr : ∀ j, ‖r j‖ * ρ ^ j ≤ M) {t : ℂ}
    (ht : ‖t‖ < ρ) :
    AnalyticAt ℂ (fun z : ℂ => holomorphicPart (z • C) (fun j => z • r j) t) 0 := by
  obtain ⟨R, K, hR, hR1, hK⟩ := exists_ball_isNonResonant C
  refine (differentiableOn_holomorphicPart (ρ := ρ) isOpen_ball (differentiableOn_id.smul_const C)
    (fun j => differentiableOn_id.smul_const (r j)) (fun z hz => (hK z hz).1)
    (fun z hz => ⟨M, ?_⟩) ht).analyticAt (ball_mem_nhds _ hR)
  filter_upwards [isOpen_ball.mem_nhds hz] with w hw
  exact norm_smul_mul_pow_le hr ((mem_ball_zero_iff.1 hw).trans_le hR1).le
    ((norm_nonneg _).trans ht.le)

/-- The jet at zero of the solution of `z` times an equation is the solution of the nilpotent
equation of the jets. -/
theorem jet_smul_solution (C : 𝔸) (hr : ∀ j, ‖r j‖ * ρ ^ j ≤ M) {t : ℝ} (ht : |t| < ρ) :
    Jet.jet n (fun z : ℂ => solution (z • C) (fun j => z • r j) t) =
      solution (Jet.shift n C) (fun j => Jet.shift n (r j)) t := by
  have ht' : ‖(t : ℂ)‖ < ρ := by simpa using ht
  have hexp : AnalyticAt ℂ (fun z : ℂ => exp ((z * (Real.log t : ℂ)) • C)) 0 :=
    AnalyticAt.comp (g := exp) (by simpa using exp_analytic (0 : 𝔸))
      ((analyticAt_id.mul analyticAt_const).smul analyticAt_const)
  have e : (fun z : ℂ => solution (z • C) (fun j => z • r j) t) =
      fun z => holomorphicPart (z • C) (fun j => z • r j) t *
        exp ((z * (Real.log t : ℂ)) • C) := by
    funext z
    rw [solution, NilpotentODE.logExp, smul_smul, mul_comm z]
  rw [e, Jet.jet_mul (analyticAt_smul_holomorphicPart C hr ht') hexp,
    jet_smul_holomorphicPart C hr ht', Jet.jet_exp_smul]
  rfl

end Canon.SimplePole
