import Canon.Lemmas.VonNeumann.Modular.LogCalculus
import Canon.Lemmas.VonNeumann.Modular.StandardSubspace
import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# The unitary group of a standard subspace

The unitaries `U t = exp (i t L)`, `L = log ((2 - R) / R)`, of a standard subspace form a strongly
continuous group that commutes with the conjugation. On band vectors they are entire in `t`.

## Main results

* `TomitaTakesaki.flow`, `TomitaTakesaki.IsGapOperator.continuous_flow`: the unitary group.
* `TomitaTakesaki.StandardSubspace.J_logCalc`: how the conjugation acts on functions of `L`.
-/

open Filter Topology
open scoped InnerProductSpace ComplexOrder

namespace TomitaTakesaki

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The exponential function `x ↦ exp (i t x)`. -/
noncomputable def phase (t : ℝ) (x : ℝ) : ℂ := Complex.exp (Complex.I * t * x)

/-- The phase is unimodular. -/
theorem norm_phase (t x : ℝ) : ‖phase t x‖ = 1 := by
  rw [phase, Complex.norm_exp]; simp

/-- The phase is a bounded function. -/
theorem isBoundedFun_phase (t : ℝ) : IsBoundedFun (phase t) :=
  ⟨by unfold phase; fun_prop, 1, fun x => (norm_phase t x).le⟩

/-- Phases add their parameters. -/
theorem phase_mul (s t : ℝ) : (fun x => phase s x * phase t x) = phase (s + t) := by
  funext x; rw [phase, phase, phase, ← Complex.exp_add]; push_cast; ring_nf

/-- The conjugate phase. -/
theorem star_phase (t x : ℝ) : star (phase t x) = phase (-t) x := by
  rw [phase, phase, Complex.star_def, ← Complex.exp_conj]; simp

/-- The unitary group of a gap operator. -/
noncomputable def flow (R : H →L[ℂ] H) (t : ℝ) : H →L[ℂ] H := logCalc R (phase t)

namespace IsGapOperator

variable {R : H →L[ℂ] H} (hR : IsGapOperator R)
include hR

/-- The group law. -/
theorem flow_flow (s t : ℝ) (v : H) : flow R s (flow R t v) = flow R (s + t) v := by
  rw [flow, flow, flow, ← mul_apply_eq_comp,
    hR.logCalc_mul (isBoundedFun_phase s) (isBoundedFun_phase t), phase_mul]

/-- The neutral element. -/
theorem flow_zero : flow R 0 = 1 := by
  rw [flow, show phase 0 = fun _ => (1 : ℂ) from funext fun x => by simp [phase],
    hR.logCalc_one]

/-- The adjoint of an element of the group. -/
theorem inner_flow_right (t : ℝ) (u v : H) : ⟪u, flow R t v⟫_ℂ = ⟪flow R (-t) u, v⟫_ℂ := by
  rw [flow, hR.inner_logCalc_right (isBoundedFun_phase t), flow]
  simp only [star_phase]

/-- The group consists of isometries. -/
theorem norm_flow (t : ℝ) (v : H) : ‖flow R t v‖ = ‖v‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ) v, flow,
    hR.inner_logCalc_logCalc (isBoundedFun_phase t) (norm_phase t)]

/-- On a band vector the group is an exponential of the truncated logarithm. -/
theorem flow_cutoff (t : ℝ) (n : ℕ) (v : H) :
    flow R t (fc R (fun r => (cutoff n r : ℂ)) v) =
      bandExp R n (Complex.I * t) (fc R (fun r => (cutoff n r : ℂ)) v) := by
  rw [flow, hR.logCalc_cutoff (isBoundedFun_phase t), band, hR.bandExp_eq,
    ← hR.fc_mul_apply (by fun_prop) (by fun_prop)]
  exact congrArg (fun A : H →L[ℂ] H => A v) (hR.fc_congr fun r _ => by rw [phase]; ring)

/-- The truncated exponentials form a group. -/
theorem bandExp_add (n : ℕ) (z w : ℂ) (v : H) :
    bandExp R n (z + w) v = bandExp R n z (bandExp R n w v) := by
  rw [hR.bandExp_eq, hR.bandExp_eq, hR.bandExp_eq, ← hR.fc_mul_apply (by fun_prop) (by fun_prop)]
  exact congrArg (fun A : H →L[ℂ] H => A v)
    (hR.fc_congr fun r _ => by rw [← Complex.exp_add]; ring_nf)

/-- The truncated exponentials commute with the calculus. -/
theorem bandExp_fc (n : ℕ) (z : ℂ) (f : ℝ → ℂ) (v : H) :
    bandExp R n z (fc R f v) = fc R f (bandExp R n z v) := by
  rw [hR.bandExp_eq, fc_comm]

/-- The adjoint of a truncated exponential. -/
theorem inner_bandExp_right (n : ℕ) (z : ℂ) (u v : H) :
    ⟪u, bandExp R n z v⟫_ℂ = ⟪bandExp R n (star z) u, v⟫_ℂ := by
  rw [hR.bandExp_eq, hR.bandExp_eq, inner_fc_right]
  simp only [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal]

/-- A bound for the truncated exponentials on strips. -/
theorem exists_norm_bandExp_le (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z : ℂ, ‖bandExp R n z‖ ≤ Real.exp (|z.re| * B) := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := logitCut n) (s := Set.Icc (0 : ℝ) 2) (continuous_logitCut n).continuousOn
  refine ⟨max B 0, le_max_right _ _, fun z => ?_⟩
  rw [hR.bandExp_eq]
  refine hR.norm_fc_le (Real.exp_pos _).le fun r hr => ?_
  rw [Complex.norm_exp, Complex.re_mul_ofReal]
  refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left ((hB r hr).trans (le_max_left _ _)) (abs_nonneg _)

/-- The group is strongly continuous. -/
theorem continuous_flow (v : H) : Continuous fun t => flow R t v := by
  have hu : TendstoUniformly
      (fun n t => flow R t (fc R (fun r => (cutoff n r : ℂ)) v)) (fun t => flow R t v) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [(hR.tendsto_cutoff v).eventually (Metric.ball_mem_nhds v hε)] with n hn t
    rw [dist_eq_norm, ← map_sub, hR.norm_flow, ← dist_eq_norm, dist_comm]
    exact hn
  refine hu.continuous (Eventually.frequently (Eventually.of_forall fun n => ?_))
  simp only [hR.flow_cutoff]
  exact ((ContinuousLinearMap.apply ℂ H _).continuous.comp
    ((differentiable_bandExp (R := R) n).continuous.comp (by fun_prop)))

end IsGapOperator

namespace StandardSubspace

variable (K : StandardSubspace H)

/-- The conjugation moves a complex function of `R` to the conjugate reflected one. -/
theorem J_fc_complex {f : ℝ → ℂ} (hf : ContinuousOn f (Set.Icc 0 2)) (v : H) :
    K.J (fc K.R f v) = fc K.R (fun r => star (f (2 - r))) (K.J v) := by
  have hG := K.isGapOperator
  have hmaps : Set.MapsTo (fun r : ℝ => 2 - r) (Set.Icc 0 2) (Set.Icc 0 2) := fun r hr =>
    ⟨by linarith [hr.2], by linarith [hr.1]⟩
  have h1 : ContinuousOn (fun r => (f r).re) (Set.Icc 0 2) :=
    Complex.continuous_re.comp_continuousOn hf
  have h2 : ContinuousOn (fun r => (f r).im) (Set.Icc 0 2) :=
    Complex.continuous_im.comp_continuousOn hf
  have h1' : ContinuousOn (fun r => ((f (2 - r)).re : ℂ)) (Set.Icc 0 2) :=
    Complex.continuous_ofReal.comp_continuousOn (h1.comp (by fun_prop) hmaps)
  have h2' : ContinuousOn (fun r => ((f (2 - r)).im : ℂ)) (Set.Icc 0 2) :=
    Complex.continuous_ofReal.comp_continuousOn (h2.comp (by fun_prop) hmaps)
  have e : fc K.R f = fc K.R (fun r => ((f r).re : ℂ) + Complex.I * ((f r).im : ℂ)) :=
    hG.fc_congr fun r _ => by rw [mul_comm, Complex.re_add_im]
  have e' : fc K.R (fun r => star (f (2 - r))) = fc K.R
      (fun r => ((f (2 - r)).re : ℂ) + -Complex.I * ((f (2 - r)).im : ℂ)) :=
    hG.fc_congr fun r _ => by rw [neg_mul, mul_comm]; simp [Complex.ext_iff]
  rw [e, e', hG.fc_add (f := fun r => ((f r).re : ℂ))
      (g := fun r => Complex.I * ((f r).im : ℂ)) (Complex.continuous_ofReal.comp_continuousOn h1)
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn h2)),
    hG.fc_smul _ (f := fun r => ((f r).im : ℂ)) (Complex.continuous_ofReal.comp_continuousOn h2),
    hG.fc_add (f := fun r => ((f (2 - r)).re : ℂ))
      (g := fun r => -Complex.I * ((f (2 - r)).im : ℂ)) h1' (continuousOn_const.mul h2'),
    hG.fc_smul _ (f := fun r => ((f (2 - r)).im : ℂ)) h2']
  simp only [add_apply, smul_apply, map_add, K.J_smul, K.J_fc h1, K.J_fc h2, Complex.star_def,
    Complex.conj_I]

/-- The conjugation moves a function of `L` to the conjugate reflected one. -/
theorem J_logCalc {φ : ℝ → ℂ} (hφ : IsBoundedFun φ) (v : H) :
    K.J (logCalc K.R φ v) = logCalc K.R (fun x => star (φ (-x))) (K.J v) := by
  have hG := K.isGapOperator
  refine hG.denseRange_gap.induction_on v (isClosed_eq (by fun_prop) (by fun_prop)) fun w => ?_
  have e : fc K.R (fun r => star (gap (2 - r))) = fc K.R gap :=
    hG.fc_congr fun r _ => by rw [star_gap]; simp [gap]; ring
  rw [hG.logCalc_gap hφ, K.J_fc_complex (continuousOn_gap_mul hφ),
    K.J_fc_complex continuous_gap.continuousOn, e, hG.logCalc_gap hφ.comp_neg.star]
  refine congrArg (fun A : H →L[ℂ] H => A (K.J w)) (hG.fc_congr fun r _ => ?_)
  simp only [star_mul', star_gap, logit_two_sub]
  congr 1
  simp [gap]; ring

/-- The conjugation commutes with the group. -/
theorem J_flow (t : ℝ) (v : H) : K.J (flow K.R t v) = flow K.R t (K.J v) := by
  rw [flow, K.J_logCalc (isBoundedFun_phase t)]
  congr 2
  funext x
  rw [star_phase, phase, phase]
  push_cast; ring_nf

end StandardSubspace

end TomitaTakesaki
