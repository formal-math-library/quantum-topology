import Canon.Lemmas.VonNeumann.Modular.Sandwich
import Canon.Lemmas.VonNeumann.Modular.Flow
import Canon.Lemmas.VonNeumann.Modular.Kernel

/-!
# The theorem of Tomita and Takesaki

Let `Ω` be cyclic and separating for the von Neumann algebra `M`, with modular conjugation `J` and
modular unitaries `U t`. Then `J M J = M'` and `U t M U (-t) = M`. The sandwich identity expresses
the elements `x` of the algebra as integrals of `U t (J b J) U (-t)` against the kernels
`exp (-θ t) / cosh (π t)`, and these kernels separate bounded continuous functions.

## Main results

* `TomitaTakesaki.IsCyclicSeparating.conjOp_mem_commutant`,
  `TomitaTakesaki.IsCyclicSeparating.conjOp_mem`: `J M J = M'`.
* `TomitaTakesaki.IsCyclicSeparating.flow_mul_mem`: invariance under the modular group.
-/

open Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexOrder

namespace TomitaTakesaki

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- `exp (L / 2) √(r (2 - r)) = 2 - r` inside the interval. -/
theorem exp_half_logit_mul_sqrt {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 2) :
    Real.exp (logit r / 2) * Real.sqrt (r * (2 - r)) = 2 - r := by
  have h2 : 0 < 2 - r := by linarith [hr.2]
  rw [Real.exp_half, logit, Real.exp_log (div_pos h2 hr.1), ← Real.sqrt_mul (div_pos h2 hr.1).le,
    show (2 - r) / r * (r * (2 - r)) = (2 - r) * (2 - r) by
      rw [← mul_assoc, div_mul_cancel₀ _ hr.1.ne'], Real.sqrt_mul_self h2.le]

/-- `exp (-L / 2) √(r (2 - r)) = r` inside the interval. -/
theorem exp_neg_half_logit_mul_sqrt {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 2) :
    Real.exp (-(logit r) / 2) * Real.sqrt (r * (2 - r)) = r := by
  have h := exp_half_logit_mul_sqrt (r := 2 - r) ⟨by linarith [hr.2], by linarith [hr.1]⟩
  rw [logit_two_sub, sub_sub_cancel, mul_comm (2 - r)] at h
  exact h

/-- The cut-off divided by the square root of the gap. -/
noncomputable def cutoffRoot (n : ℕ) (r : ℝ) : ℝ :=
  cutoff n r / max (Real.sqrt (r * (2 - r))) (Real.sqrt (1 / ((n : ℝ) + 1)))

/-- The quotient is continuous. -/
@[fun_prop]
theorem continuous_cutoffRoot (n : ℕ) : Continuous (cutoffRoot n) :=
  Continuous.div (by fun_prop) (by fun_prop) fun _ =>
    ((Real.sqrt_pos.2 (by positivity)).trans_le (le_max_right _ _)).ne'

/-- Away from the interior the cut-off vanishes, inside it is the root times the quotient. -/
theorem cutoff_eq_or (n : ℕ) (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 2) :
    (cutoff n r = 0 ∧ cutoffRoot n r = 0) ∨
      (r ∈ Set.Ioo (0 : ℝ) 2 ∧ Real.sqrt (r * (2 - r)) * cutoffRoot n r = cutoff n r) := by
  by_cases h : (n + 1) * (r * (2 - r)) ≤ 1
  · exact Or.inl ⟨cutoff_eq_zero h, by rw [cutoffRoot, cutoff_eq_zero h, zero_div]⟩
  rw [not_le] at h
  have h1 : 1 / ((n : ℝ) + 1) < r * (2 - r) := by
    rw [div_lt_iff₀ (by positivity)]; linarith
  have h0 : 0 < r * (2 - r) := lt_trans (by positivity) h1
  refine Or.inr ⟨⟨?_, ?_⟩, ?_⟩
  · rcases eq_or_lt_of_le hr.1 with h' | h'
    · rw [← h'] at h0; simp at h0
    · exact h'
  · rcases eq_or_lt_of_le hr.2 with h' | h'
    · rw [h'] at h0; simp at h0
    · exact h'
  · rw [cutoffRoot, max_eq_left (Real.sqrt_le_sqrt h1.le),
      mul_div_cancel₀ _ (Real.sqrt_pos.2 h0).ne']

namespace StandardSubspace

variable (K : StandardSubspace H)

/-- A band vector is in the range of `T`. -/
theorem T_fc_cutoffRoot (n : ℕ) (v : H) :
    K.T (fc K.R (fun r => (cutoffRoot n r : ℂ)) v) = fc K.R (fun r => (cutoff n r : ℂ)) v := by
  rw [T, ← K.isGapOperator.fc_mul_apply (by fun_prop) (by fun_prop)]
  refine congrArg (fun A : H →L[ℂ] H => A v) (K.isGapOperator.fc_congr fun r hr => ?_)
  show (Real.sqrt (r * (2 - r)) : ℂ) * (cutoffRoot n r : ℂ) = (cutoff n r : ℂ)
  rw [← Complex.ofReal_mul]
  rcases cutoff_eq_or n r hr with ⟨h1, h2⟩ | ⟨-, h⟩
  · rw [h1, h2, mul_zero]
  · rw [h]

/-- On the root of a band vector `R` acts as `exp (-L / 2)`. -/
theorem R_fc_cutoffRoot (n : ℕ) (v : H) :
    K.R (fc K.R (fun r => (cutoffRoot n r : ℂ)) v) =
      bandExp K.R n (-1 / 2) (fc K.R (fun r => (cutoff n r : ℂ)) v) := by
  have hG := K.isGapOperator
  conv_lhs => rw [← mul_apply_eq_comp, ← hG.fc_id, hG.fc_id]
  have e : K.R * fc K.R (fun r => (cutoffRoot n r : ℂ)) =
      fc K.R fun r => (r : ℂ) * (cutoffRoot n r : ℂ) := by
    rw [hG.fc_mul (f := fun r : ℝ => (r : ℂ)) (g := fun r => (cutoffRoot n r : ℂ))
      (by fun_prop) (by fun_prop), hG.fc_id]
  rw [e, hG.bandExp_eq, ← hG.fc_mul_apply (by fun_prop) (by fun_prop)]
  refine congrArg (fun A : H →L[ℂ] H => A v) (hG.fc_congr fun r hr => ?_)
  show (r : ℂ) * (cutoffRoot n r : ℂ) = _ * (cutoff n r : ℂ)
  rw [mul_comm _ (cutoff n r : ℂ), cutoff_mul_logitCut (fun x => Complex.exp (-1 / 2 * (x : ℂ)))]
  rcases cutoff_eq_or n r hr with ⟨h1, h2⟩ | ⟨hi, h⟩
  · rw [h1, h2]; simp
  · have key := congrArg Complex.ofReal (exp_neg_half_logit_mul_sqrt hi)
    push_cast at key
    rw [← h, Complex.ofReal_mul, show -1 / 2 * (logit r : ℂ) = -(logit r : ℂ) / 2 by ring]
    linear_combination -(cutoffRoot n r : ℂ) * key

/-- On the root of a band vector `2 - R` acts as `exp (L / 2)`. -/
theorem two_sub_R_fc_cutoffRoot (n : ℕ) (v : H) :
    (2 : ℂ) • fc K.R (fun r => (cutoffRoot n r : ℂ)) v -
        K.R (fc K.R (fun r => (cutoffRoot n r : ℂ)) v) =
      bandExp K.R n (1 / 2) (fc K.R (fun r => (cutoff n r : ℂ)) v) := by
  have hG := K.isGapOperator
  have e : fc K.R (fun r => (2 - (r : ℂ)) * (cutoffRoot n r : ℂ)) v =
      (2 : ℂ) • fc K.R (fun r => (cutoffRoot n r : ℂ)) v -
        K.R (fc K.R (fun r => (cutoffRoot n r : ℂ)) v) := by
    rw [hG.fc_mul_apply (by fun_prop) (by fun_prop), hG.fc_sub (by fun_prop) (by fun_prop),
      hG.fc_id, hG.fc_const]
    simp
  rw [← e, hG.bandExp_eq, ← hG.fc_mul_apply (by fun_prop) (by fun_prop)]
  refine congrArg (fun A : H →L[ℂ] H => A v) (hG.fc_congr fun r hr => ?_)
  show (2 - (r : ℂ)) * (cutoffRoot n r : ℂ) = _ * (cutoff n r : ℂ)
  rw [mul_comm _ (cutoff n r : ℂ), cutoff_mul_logitCut (fun x => Complex.exp (1 / 2 * (x : ℂ)))]
  rcases cutoff_eq_or n r hr with ⟨h1, h2⟩ | ⟨hi, h⟩
  · rw [h1, h2]; simp
  · have key := congrArg Complex.ofReal (exp_half_logit_mul_sqrt hi)
    push_cast at key
    rw [← h, Complex.ofReal_mul, show 1 / 2 * (logit r : ℂ) = (logit r : ℂ) / 2 by ring]
    linear_combination -(cutoffRoot n r : ℂ) * key

/-- **Solution of the sandwich identity.** If `T A T = l (2 - R) x R + conj l R x (2 - R)` with
`l = exp (i θ / 2)`, then `x` is a multiple of the average of `U t A U (-t)` for the kernel. -/
theorem integral_flow_eq {A x : H →L[ℂ] H} {θ : ℝ} (hθ : |θ| < Real.pi)
    (h : ∀ v, K.T (A (K.T v)) =
      Complex.exp (θ / 2 * Complex.I) • ((2 : ℂ) • x (K.R v) - K.R (x (K.R v))) +
        star (Complex.exp (θ / 2 * Complex.I)) • K.R (x ((2 : ℂ) • v - K.R v)))
    (u v : H) :
    ∫ t : ℝ, (kernel θ t : ℂ) * ⟪flow K.R (-t) u, A (flow K.R (-t) v)⟫_ℂ =
      2 * ⟪u, x v⟫_ℂ * ((∫ t : ℝ, kernel 0 t : ℝ) : ℂ) := by
  have hG := K.isGapOperator
  set C : ℕ → H →L[ℂ] H := fun n => fc K.R fun r => (cutoff n r : ℂ) with hC
  have hband : ∀ n p q, ∫ t : ℝ, (kernel θ t : ℂ) *
      ⟪flow K.R (-t) (C n p), A (flow K.R (-t) (C n q))⟫_ℂ =
        2 * ⟪C n p, x (C n q)⟫_ℂ * ((∫ t : ℝ, kernel 0 t : ℝ) : ℂ) := by
    intro n p q
    set G : ℂ → ℂ := fun z => ⟪C n p, bandExp K.R n (Complex.I * z)
      (x (bandExp K.R n (-(Complex.I * z)) (C n q)))⟫_ℂ with hGdef
    have hGd : Differentiable ℂ G := by
      intro z
      have hB := IsGapOperator.differentiable_bandExp (R := K.R) n
      refine DifferentiableAt.comp z (innerSL ℂ (C n p)).differentiableAt ?_
      exact ((hB _).comp z (by fun_prop)).clm_apply
        (x.differentiableAt.comp z (((hB _).comp z (by fun_prop)).clm_apply
          (differentiableAt_const _)))
    obtain ⟨B, hB0, hB⟩ := hG.exists_norm_bandExp_le n
    have hGb : ∀ z : ℂ, |z.im| ≤ 1 / 2 →
        ‖G z‖ ≤ ‖C n p‖ * (Real.exp (1 / 2 * B) * (‖x‖ * (Real.exp (1 / 2 * B) * ‖C n q‖))) := by
      intro z hz
      have hle : ∀ w : ℂ, |w.re| ≤ 1 / 2 → ∀ y, ‖bandExp K.R n w y‖ ≤ Real.exp (1 / 2 * B) * ‖y‖ :=
        fun w hw y => ((bandExp K.R n w).le_of_opNorm_le ((hB w).trans (Real.exp_le_exp.2
          (mul_le_mul_of_nonneg_right hw hB0))) y)
      refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      refine (hle _ (by simpa using hz) _).trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
      refine (x.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      exact hle _ (by simpa using hz) _
    have hmain := integral_kernel_strip hGd hGb hθ
    have hG0 : G 0 = ⟪C n p, x (C n q)⟫_ℂ := by simp [hGdef, bandExp]
    rw [hG0] at hmain
    rw [← hmain]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    show (kernel θ t : ℂ) * _ = (kernel θ t : ℂ) * _
    congr 1
    set p' := bandExp K.R n (Complex.I * ((-t : ℝ) : ℂ)) p with hp'
    set q' := bandExp K.R n (Complex.I * ((-t : ℝ) : ℂ)) q with hq'
    have hp : flow K.R (-t) (C n p) = C n p' := by
      rw [hC]; simp only []; rw [hG.flow_cutoff, hG.bandExp_fc]
    have hq : flow K.R (-t) (C n q) = C n q' := by
      rw [hC]; simp only []; rw [hG.flow_cutoff, hG.bandExp_fc]
    have hGt : ∀ s : ℝ, G (t + (s / 2 : ℝ) * Complex.I) =
        ⟪bandExp K.R n (-(s : ℂ) / 2) (C n p'), x (bandExp K.R n ((s : ℂ) / 2) (C n q'))⟫_ℂ := by
      intro s
      have e1 : Complex.I * ((t : ℂ) + ((s / 2 : ℝ) : ℂ) * Complex.I) =
          Complex.I * (t : ℂ) + -(s : ℂ) / 2 := by
        push_cast; linear_combination ((s : ℂ) / 2) * Complex.I_mul_I
      have e2 : -(Complex.I * (t : ℂ) + -(s : ℂ) / 2) =
          (s : ℂ) / 2 + Complex.I * ((-t : ℝ) : ℂ) := by push_cast; ring
      simp only [hGdef, hC]
      rw [e1, e2, hG.bandExp_add, hG.bandExp_add, hG.bandExp_fc n (Complex.I * ((-t : ℝ) : ℂ)),
        hG.inner_bandExp_right, hG.bandExp_fc n (star (Complex.I * (t : ℂ))), hG.inner_bandExp_right]
      have e3 : star (-(s : ℂ) / 2) = -(s : ℂ) / 2 := by simp
      have e4 : star (Complex.I * (t : ℂ)) = Complex.I * ((-t : ℝ) : ℂ) := by simp
      rw [e3, e4]
    rw [hp, hq, hGt 1, show (-1 / 2 : ℝ) = ((-1 : ℝ) / 2) from rfl, hGt (-1)]
    have hTp := K.T_fc_cutoffRoot n p'
    have hTq := K.T_fc_cutoffRoot n q'
    have hstar : Complex.exp (-(θ / 2) * Complex.I) = star (Complex.exp (θ / 2 * Complex.I)) := by
      rw [Complex.star_def, ← Complex.exp_conj]; simp [Complex.conj_ofNat]
    have hone : ((1 : ℝ) : ℂ) / 2 = (1 / 2 : ℂ) ∧ -((1 : ℝ) : ℂ) / 2 = (-1 / 2 : ℂ) ∧
        ((-1 : ℝ) : ℂ) / 2 = (-1 / 2 : ℂ) ∧ -((-1 : ℝ) : ℂ) / 2 = (1 / 2 : ℂ) := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> push_cast <;> ring
    rw [hone.1, hone.2.1, hone.2.2.1, hone.2.2.2, hstar]
    simp only [hC]
    rw [← K.two_sub_R_fc_cutoffRoot, ← K.two_sub_R_fc_cutoffRoot, ← K.R_fc_cutoffRoot,
      ← K.R_fc_cutoffRoot]
    conv_lhs => rw [← hTp, ← hTq, K.inner_T_left, h, inner_add_right, inner_smul_right,
      inner_smul_right]
    congr 1
    · congr 1
      rw [inner_sub_right, inner_smul_right, inner_sub_left, inner_smul_left, K.inner_R_left,
        Complex.conj_ofNat]
    · congr 1
      rw [K.inner_R_left]
  have hlhs : Tendsto (fun n => ∫ t : ℝ, (kernel θ t : ℂ) *
      ⟪flow K.R (-t) (C n u), A (flow K.R (-t) (C n v))⟫_ℂ) atTop
      (𝓝 (∫ t : ℝ, (kernel θ t : ℂ) * ⟪flow K.R (-t) u, A (flow K.R (-t) v)⟫_ℂ)) := by
    have hc : ∀ a b : H, Continuous fun t : ℝ => (kernel θ t : ℂ) *
        ⟪flow K.R (-t) a, A (flow K.R (-t) b)⟫_ℂ := fun a b =>
      (Complex.continuous_ofReal.comp (continuous_kernel θ)).mul
        (((hG.continuous_flow a).comp continuous_neg).inner
          (A.continuous.comp ((hG.continuous_flow b).comp continuous_neg)))
    refine tendsto_integral_of_dominated_convergence
      (fun t => kernel θ t * (‖u‖ * (‖A‖ * ‖v‖))) (fun n => (hc _ _).aestronglyMeasurable)
      ((integrable_kernel hθ).mul_const _) (fun n => Eventually.of_forall fun t => ?_)
      (Eventually.of_forall fun t => ?_)
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (kernel_nonneg θ t)]
      refine mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans ?_) (kernel_nonneg θ t)
      have hn : ∀ w, ‖C n w‖ ≤ ‖w‖ := fun w => by
        simpa using (C n).le_of_opNorm_le (hG.norm_fc_cutoff_le n) w
      refine mul_le_mul (by rw [hG.norm_flow]; exact hn u) ((A.le_opNorm _).trans ?_)
        (norm_nonneg _) (norm_nonneg _)
      rw [hG.norm_flow]
      exact mul_le_mul_of_nonneg_left (hn v) (norm_nonneg _)
    · exact (((flow K.R (-t)).continuous.tendsto u).comp (hG.tendsto_cutoff u)).inner
        ((A.continuous.tendsto _).comp
          (((flow K.R (-t)).continuous.tendsto v).comp (hG.tendsto_cutoff v))) |>.const_mul _
  refine tendsto_nhds_unique hlhs ?_
  simp only [hband]
  exact (((hG.tendsto_cutoff u).inner ((x.continuous.tendsto _).comp
    (hG.tendsto_cutoff v))).const_mul 2).mul_const _

end StandardSubspace

namespace IsCyclicSeparating

variable {M : VonNeumannAlgebra H} {Ω : H} (hΩ : IsCyclicSeparating M Ω)
include hΩ

/-- `R` fixes the vector. -/
theorem R_self : hΩ.subspace.R Ω = Ω := by
  have h : hΩ.subspace.Q Ω = 0 := by
    simpa using hΩ.Q_commutant_apply (one_mem M.commutant) (IsSelfAdjoint.one _)
  rw [StandardSubspace.R_apply, h, add_zero, hΩ.subspace.P_eq_self_iff.2 hΩ.self_mem_subspace]

/-- The modular group fixes the vector. -/
theorem flow_self (t : ℝ) : flow hΩ.subspace.R t Ω = Ω := by
  rw [flow, hΩ.subspace.isGapOperator.logCalc_apply_of_fixed hΩ.R_self (isBoundedFun_phase t)]
  simp [phase]

/-- The conjugation fixes the vector. -/
theorem J_self : hΩ.subspace.J Ω = Ω := by
  have h : hΩ.subspace.Q Ω = 0 := by
    simpa using hΩ.Q_commutant_apply (one_mem M.commutant) (IsSelfAdjoint.one _)
  have hT : hΩ.subspace.T Ω = Ω := by
    rw [StandardSubspace.T, hΩ.subspace.isGapOperator.fc_apply_of_fixed hΩ.R_self (by fun_prop)]
    norm_num
  refine (congrArg (fun w => hΩ.subspace.J w) hT.symm).trans ?_
  rw [StandardSubspace.J_T, StandardSubspace.D_apply, h, sub_zero,
    hΩ.subspace.P_eq_self_iff.2 hΩ.self_mem_subspace]

/-- The flow of the conjugate of a self-adjoint element of the commutant stays in the algebra. -/
theorem flow_mul_conjOp_mul_mem {b : H →L[ℂ] H} (hb : b ∈ M.commutant) (hbs : IsSelfAdjoint b)
    (t : ℝ) : flow hΩ.subspace.R t * hΩ.subspace.conjOp b * flow hΩ.subspace.R (-t) ∈ M := by
  set K := hΩ.subspace
  have hG := K.isGapOperator
  set A := K.conjOp b
  rw [← VonNeumannAlgebra.commutant_commutant M, VonNeumannAlgebra.mem_commutant_iff]
  intro c hc
  refine ContinuousLinearMap.ext fun v => ext_inner_left ℂ fun u => ?_
  set h : ℝ → ℂ := fun s => ⟪flow K.R (-s) u, A (flow K.R (-s) (c v))⟫_ℂ -
    ⟪flow K.R (-s) (star c u), A (flow K.R (-s) v)⟫_ℂ with hh
  have hcont : ∀ a b : H, Continuous fun s : ℝ => ⟪flow K.R (-s) a, A (flow K.R (-s) b)⟫_ℂ :=
    fun a b => ((hG.continuous_flow a).comp continuous_neg).inner
      (A.continuous.comp ((hG.continuous_flow b).comp continuous_neg))
  have hbd : ∀ a b : H, ∀ s, ‖⟪flow K.R (-s) a, A (flow K.R (-s) b)⟫_ℂ‖ ≤ ‖a‖ * (‖A‖ * ‖b‖) := by
    intro a b s
    refine (norm_inner_le_norm _ _).trans ?_
    rw [hG.norm_flow]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    conv_rhs => rw [← hG.norm_flow (-s) b]
    exact A.le_opNorm _
  have hzero : h = 0 := by
    refine eq_zero_of_integral_kernel_eq_zero ((hcont _ _).sub (hcont _ _))
      (C := ‖u‖ * (‖A‖ * ‖c v‖) + ‖star c u‖ * (‖A‖ * ‖v‖))
      (fun s => (norm_sub_le _ _).trans (add_le_add (hbd _ _ s) (hbd _ _ s))) fun θ hθ => ?_
    obtain ⟨x, hx, -, hxe⟩ := hΩ.exists_sandwich hb hbs
      (l := Complex.exp (θ / 2 * Complex.I)) (by
        rw [Complex.exp_re]
        have h1 := abs_lt.1 hθ
        have : (θ / 2 * Complex.I).im = θ / 2 := by simp
        rw [this]
        exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩))
    simp only [hh, mul_sub]
    rw [integral_sub (integrable_kernel_mul hθ (hcont _ _) (hbd _ _))
      (integrable_kernel_mul hθ (hcont _ _) (hbd _ _)), K.integral_flow_eq hθ hxe,
      K.integral_flow_eq hθ hxe, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_left, ← mul_apply_eq_comp, ← mul_apply_eq_comp,
      VonNeumannAlgebra.mem_commutant_iff.1 hc x hx, sub_self]
  have := congrFun hzero t
  simp only [hh, Pi.zero_apply, sub_eq_zero] at this
  simp only [mul_apply_eq_comp]
  have e : ∀ y, ⟪u, c y⟫_ℂ = ⟪star c u, y⟫_ℂ := fun y => by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
  rw [e, hG.inner_flow_right, hG.inner_flow_right]
  first | exact this | exact this.symm

/-- The flow of the conjugate of an element of the commutant stays in the algebra. -/
theorem flow_mul_conjOp_mul_mem' {b : H →L[ℂ] H} (hb : b ∈ M.commutant) (t : ℝ) :
    flow hΩ.subspace.R t * hΩ.subspace.conjOp b * flow hΩ.subspace.R (-t) ∈ M := by
  set b₁ := (2⁻¹ : ℂ) • (b + star b) with hb₁
  set b₂ := (2⁻¹ * Complex.I : ℂ) • (star b - b) with hb₂
  have h1 : IsSelfAdjoint b₁ := by
    rw [IsSelfAdjoint, hb₁, star_smul, star_add, star_star, add_comm]; simp
  have h2 : IsSelfAdjoint b₂ := by
    rw [IsSelfAdjoint, hb₂, star_smul, star_sub, star_star, ← neg_sub (star b) b, smul_neg,
      ← neg_smul]
    simp
  have e : b = b₁ + Complex.I • b₂ := by
    rw [hb₁, hb₂, smul_smul, mul_comm (2⁻¹ : ℂ) Complex.I, ← mul_assoc, Complex.I_mul_I]
    module
  have hm1 := hΩ.flow_mul_conjOp_mul_mem
    (VonNeumannAlgebra.smul_mem _ _ (add_mem hb (star_mem hb))) h1 t
  have hm2 := hΩ.flow_mul_conjOp_mul_mem
    (VonNeumannAlgebra.smul_mem _ _ (sub_mem (star_mem hb) hb)) h2 t
  have he : hΩ.subspace.conjOp b =
      hΩ.subspace.conjOp b₁ + (-Complex.I) • hΩ.subspace.conjOp b₂ := by
    ext v
    simp only [StandardSubspace.conjOp_apply, add_apply, smul_apply]
    conv_lhs => rw [e]
    simp [StandardSubspace.J_smul, map_add]
  rw [he, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
  exact add_mem hm1 (VonNeumannAlgebra.smul_mem M _ hm2)

/-- `J M' J ⊆ M`. -/
theorem conjOp_mem {b : H →L[ℂ] H} (hb : b ∈ M.commutant) : hΩ.subspace.conjOp b ∈ M := by
  have h := hΩ.flow_mul_conjOp_mul_mem' hb 0
  rwa [neg_zero, hΩ.subspace.isGapOperator.flow_zero, one_mul, mul_one] at h

/-- `J M J ⊆ M'`. -/
theorem conjOp_mem_commutant {a : H →L[ℂ] H} (ha : a ∈ M) :
    hΩ.subspace.conjOp a ∈ M.commutant := by
  have h := hΩ.commutant.conjOp_mem (by rwa [VonNeumannAlgebra.commutant_commutant] :
    a ∈ M.commutant.commutant)
  have e : hΩ.commutant.subspace.conjOp a = hΩ.subspace.conjOp a := by
    ext v
    simp only [StandardSubspace.conjOp_apply, hΩ.J_commutant]
  rwa [e] at h

/-- **Invariance.** The modular group maps the algebra into itself. -/
theorem flow_mul_mem {a : H →L[ℂ] H} (ha : a ∈ M) (t : ℝ) :
    flow hΩ.subspace.R t * a * flow hΩ.subspace.R (-t) ∈ M := by
  have h := hΩ.flow_mul_conjOp_mul_mem' (hΩ.conjOp_mem_commutant ha) t
  have e : hΩ.subspace.conjOp (hΩ.subspace.conjOp a) = a := by
    ext v
    simp only [StandardSubspace.conjOp_apply, StandardSubspace.J_J]
  rwa [e] at h

end IsCyclicSeparating

end TomitaTakesaki
