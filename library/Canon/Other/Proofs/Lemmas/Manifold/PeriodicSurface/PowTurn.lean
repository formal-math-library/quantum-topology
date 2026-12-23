import Canon.Other.Proofs.Lemmas.Analysis.RadialScale
import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.PeriodicSurface.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Topology.Maps.Proper.Basic

/-!
# The radial winding of the plane

The map `powTurn p` multiplies angles by a positive integer `p` and keeps the radius. It is a
quotient map of the plane, its fibres are the orbits of the rotations of order dividing `p`, and
away from the centre it is a local diffeomorphism with positive Jacobian.

## Main results

* `Canon.powTurn_eq_powTurn_iff`, `Canon.isQuotientMap_powTurn`;
* `Canon.det_fderiv_powTurn_pos`, `Canon.isLocalDiffeomorphAt_powTurn`.
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon

variable {p : ℕ} {z : ℂ}

/-- The winding keeps the radius. -/
theorem norm_powTurn (hp : 0 < p) (z : ℂ) : ‖powTurn p z‖ = ‖z‖ := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  rcases eq_or_ne z 0 with rfl | hz
  · simp [powTurn]
  · rw [powTurn, norm_div, norm_pow, norm_pow, Nat.add_sub_cancel, Complex.norm_real,
      norm_norm, pow_succ, mul_div_cancel_left₀ _ (pow_ne_zero _ (norm_ne_zero_iff.2 hz))]

theorem powTurn_eq_zero_iff (hp : 0 < p) : powTurn p z = 0 ↔ z = 0 := by
  rw [← norm_eq_zero, norm_powTurn hp, norm_eq_zero]

theorem contDiffAt_powTurn (hz : z ≠ 0) : ContDiffAt ℝ ∞ (powTurn p) z := by
  have hnum : ContDiffAt ℝ ∞ (fun w : ℂ => w ^ p) z := contDiffAt_id.pow p
  have hden : ContDiffAt ℝ ∞ (fun w : ℂ => ((‖w‖ : ℝ) : ℂ) ^ (p - 1)) z :=
    (Complex.ofRealCLM.contDiff.contDiffAt.comp z (contDiffAt_norm ℝ hz)).pow _
  have hne : ((‖z‖ : ℝ) : ℂ) ^ (p - 1) ≠ 0 := pow_ne_zero _ (by simpa using hz)
  exact hnum.mul (hden.inv hne)

theorem continuous_powTurn (hp : 0 < p) : Continuous (powTurn p) := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  rcases eq_or_ne z 0 with rfl | hz
  · have h0 : powTurn p 0 = 0 := (powTurn_eq_zero_iff hp).2 rfl
    rw [ContinuousAt, h0, tendsto_zero_iff_norm_tendsto_zero]
    simpa [norm_powTurn hp] using (continuous_norm.tendsto (0 : ℂ))
  · exact (contDiffAt_powTurn hz).continuousAt

theorem surjective_powTurn (hp : 0 < p) : Surjective (powTurn p) := by
  intro w
  rcases eq_or_ne w 0 with rfl | hw
  · exact ⟨0, (powTurn_eq_zero_iff hp).2 rfl⟩
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  obtain ⟨ξ, hξ⟩ := IsAlgClosed.exists_pow_nat_eq (w / (‖w‖ : ℂ)) (n := q + 1) (by omega)
  have hξn : ‖ξ‖ = 1 := by
    refine (pow_eq_one_iff_of_nonneg (norm_nonneg ξ) q.succ_ne_zero).1 ?_
    rw [← norm_pow, hξ, norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hw)]
  have hr : (‖w‖ : ℂ) ≠ 0 := by simpa using hw
  refine ⟨(‖w‖ : ℂ) * ξ, ?_⟩
  rw [powTurn, norm_mul, Complex.norm_real, norm_norm, hξn, mul_one, mul_pow, hξ,
    Nat.add_sub_cancel, pow_succ]
  field_simp

theorem isQuotientMap_powTurn (hp : 0 < p) : IsQuotientMap (powTurn p) := by
  refine (IsProperMap.isClosedMap ?_).isQuotientMap (continuous_powTurn hp) (surjective_powTurn hp)
  refine isProperMap_iff_isCompact_preimage.2 ⟨continuous_powTurn hp, fun K hK => ?_⟩
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn continuousOn_id
  exact (isCompact_closedBall (0 : ℂ) C).of_isClosed_subset
    (hK.isClosed.preimage (continuous_powTurn hp)) fun z hz => by
      simpa [norm_powTurn hp] using hC _ hz

/-- The winding identifies two points exactly when a rotation of order dividing `p` carries one
to the other. -/
theorem powTurn_eq_powTurn_iff {ζ : ℂ} (hp : 0 < p) (hζ : IsPrimitiveRoot ζ p) {z z' : ℂ} :
    powTurn p z = powTurn p z' ↔ ∃ i : ℕ, z' = ζ ^ i * z := by
  constructor
  · intro h
    have hn : ‖z‖ = ‖z'‖ := by rw [← norm_powTurn hp z, h, norm_powTurn hp]
    rcases eq_or_ne z 0 with rfl | hz
    · exact ⟨0, by simpa using norm_eq_zero.1 (hn.symm.trans norm_zero)⟩
    have hpow : z ^ p = z' ^ p := by
      rw [powTurn, powTurn, ← hn, div_left_inj' (pow_ne_zero _ (by simpa using hz))] at h
      exact h
    have : NeZero p := ⟨hp.ne'⟩
    obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one (ξ := z' / z)
      (by rw [div_pow, ← hpow, div_self (pow_ne_zero _ hz)])
    exact ⟨i, by rw [hi, div_mul_cancel₀ _ hz]⟩
  · rintro ⟨i, rfl⟩
    have hn : ‖ζ‖ = 1 := by
      refine (pow_eq_one_iff_of_nonneg (norm_nonneg ζ) hp.ne').1 ?_
      rw [← norm_pow, hζ.pow_eq_one, norm_one]
    rw [powTurn, powTurn, mul_pow, ← pow_mul, mul_comm i, pow_mul, hζ.pow_eq_one, one_pow,
      one_mul, norm_mul, norm_pow, hn, one_pow, one_mul]

/-- Off the centre the winding is a power followed by a radial map. -/
theorem powTurn_eventuallyEq (hp : 0 < p) (hz : z ≠ 0) :
    powTurn p =ᶠ[𝓝 z] fun w => rescaleRadius (· ^ (p⁻¹ : ℝ)) (w ^ p) := by
  filter_upwards [isOpen_ne.mem_nhds hz] with w hw
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  have hr : ((‖w‖ : ℝ) : ℂ) ≠ 0 := by simpa using hw
  rw [powTurn, rescaleRadius, norm_pow, Real.pow_rpow_inv_natCast (norm_nonneg w) q.succ_ne_zero,
    Complex.real_smul, Complex.ofReal_div, Complex.ofReal_pow, Nat.add_sub_cancel, pow_succ,
    pow_succ]
  field_simp

/-- Multiplication of the plane by a number multiplies areas by the square of its norm. -/
theorem det_restrictScalars_toSpanSingleton (c : ℂ) :
    LinearMap.det ((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ).toLinearMap =
      Complex.normSq c := by
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Complex.normSq_apply]

/-- Off the centre the winding has positive Jacobian. -/
theorem det_fderiv_powTurn_pos (hp : 0 < p) (hz : z ≠ 0) :
    0 < LinearMap.det (fderiv ℝ (powTurn p) z).toLinearMap := by
  have hzp : 0 < ‖z ^ p‖ := norm_pos_iff.2 (pow_ne_zero _ hz)
  have hd : DifferentiableAt ℝ (fun t : ℝ => t ^ (p⁻¹ : ℝ)) ‖z ^ p‖ :=
    (Real.hasDerivAt_rpow_const (Or.inl hzp.ne')).differentiableAt
  have hd' : 0 < deriv (fun t : ℝ => t ^ (p⁻¹ : ℝ)) ‖z ^ p‖ := by
    rw [(Real.hasDerivAt_rpow_const (Or.inl hzp.ne')).deriv]
    positivity
  have hg : HasFDerivAt (fun w : ℂ => w ^ p)
      ((ContinuousLinearMap.toSpanSingleton ℂ ((p : ℂ) * z ^ (p - 1))).restrictScalars ℝ) z :=
    ((hasDerivAt_pow p z).hasFDerivAt).restrictScalars ℝ
  have hR : DifferentiableAt ℝ (rescaleRadius fun t : ℝ => t ^ (p⁻¹ : ℝ)) (z ^ p) := by
    have hn : DifferentiableAt ℝ (fun w : ℂ => ‖w‖) (z ^ p) :=
      (contDiffAt_norm (n := 1) ℝ (pow_ne_zero _ hz)).differentiableAt one_ne_zero
    have hq : DifferentiableAt ℝ (fun w : ℂ => ‖w‖ ^ (p⁻¹ : ℝ) * ‖w‖⁻¹) (z ^ p) :=
      (hd.comp (z ^ p) hn).mul (hn.inv hzp.ne')
    exact hq.smul differentiableAt_id
  rw [(powTurn_eventuallyEq hp hz).fderiv_eq]
  have hc : HasFDerivAt (fun w => rescaleRadius (fun t : ℝ => t ^ (p⁻¹ : ℝ)) (w ^ p))
      ((fderiv ℝ (rescaleRadius fun t : ℝ => t ^ (p⁻¹ : ℝ)) (z ^ p)).comp
        ((ContinuousLinearMap.toSpanSingleton ℂ ((p : ℂ) * z ^ (p - 1))).restrictScalars ℝ)) z :=
    hR.hasFDerivAt.comp z hg
  rw [hc.fderiv, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp,
    det_restrictScalars_toSpanSingleton]
  exact mul_pos (det_fderiv_rescaleRadius_pos hd (Real.rpow_pos_of_pos hzp _) hd'
    (pow_ne_zero _ hz)) (Complex.normSq_pos.2 (by simp [hp.ne', hz]))

/-- Off the centre the winding is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_powTurn (hp : 0 < p) (hz : z ≠ 0) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (powTurn p) z := by
  refine isLocalDiffeomorphAt_of_bijective_mfderiv isOpen_ne
    (fun w hw => (contDiffAt_powTurn hw).contMDiffAt.contMDiffWithinAt) hz ?_
  rw [mfderiv_eq_fderiv]
  exact (LinearMap.equivOfDetNeZero (fderiv ℝ (powTurn p) z).toLinearMap
    (det_fderiv_powTurn_pos hp hz).ne').bijective

end Canon

end
