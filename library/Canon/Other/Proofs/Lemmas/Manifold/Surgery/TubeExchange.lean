import Canon.Other.Proofs.Lemmas.Manifold.Surgery.DehnFilling
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Exchanging the circle factors of a punctured solid torus

On the open solid torus punctured along its core, the map that exchanges the two circle factors,
`(e (t), r e (u)) ↦ (e (u), r e (t))`, is an involution. Near each direction of the disc it lifts
to a smooth map of `ℝ × ℂ`, which reverses orientation.

## Main results

* `Canon.Link.tubeSwap_tubeSwap`, `Canon.Link.tubeCover_tubeSwapLift`
* `Canon.Link.exists_hasFDerivAt_tubeSwapLift_zero`
-/

noncomputable section

open Set Filter Complex Module Real
open scoped Manifold ContDiff Topology Real

namespace Canon.Link

/-- The exchange of the two circle factors of the open solid torus off its core. -/
def tubeSwap (p : Circle × ℂ) : Circle × ℂ := (Circle.exp p.2.arg, (‖p.2‖ : ℂ) * p.1)

/-- The exchange of the circle factors, lifted to `ℝ × ℂ` near the direction `u` of the disc. -/
def tubeSwapLift (u : ℝ) (p : ℝ × ℂ) : ℝ × ℂ :=
  (u + (log (p.2 * starRingEnd ℂ (unitPoint u))).im / (2 * π),
    Complex.exp (((log (p.2 * starRingEnd ℂ (unitPoint u))).re : ℂ) + (2 * π * p.1 : ℝ) * I))

lemma tubeSwap_tubeSwap {p : Circle × ℂ} (hp : p.2 ≠ 0) : tubeSwap (tubeSwap p) = p := by
  refine Prod.ext ?_ ?_
  · show Circle.exp (((‖p.2‖ : ℂ) * p.1).arg) = p.1
    rw [arg_real_mul _ (norm_pos_iff.2 hp), Circle.exp_arg]
  · show ((‖(‖p.2‖ : ℂ) * p.1‖ : ℝ) : ℂ) * (Circle.exp p.2.arg : ℂ) = p.2
    rw [norm_mul, Complex.norm_real, norm_norm, Circle.norm_coe, mul_one, Circle.coe_exp,
      norm_mul_exp_arg_mul_I]

/-- The basis `(1, 0)`, `(0, 1)`, `(0, i)` of `ℝ × ℂ`. -/
def solidTorusBasis : Basis (Fin 3) ℝ (ℝ × ℂ) :=
  .ofEquivFun
    { toFun := fun p => ![p.1, p.2.re, p.2.im]
      invFun := fun v => (v 0, ⟨v 1, v 2⟩)
      map_add' := fun p q => by ext i; fin_cases i <;> simp
      map_smul' := fun c p => by ext i; fin_cases i <;> simp
      left_inv := fun _ => rfl
      right_inv := fun v => by ext i; fin_cases i <;> rfl }

lemma solidTorusBasis_repr (p : ℝ × ℂ) (i : Fin 3) :
    solidTorusBasis.repr p i = ![p.1, p.2.re, p.2.im] i :=
  rfl

lemma solidTorusBasis_apply (i : Fin 3) :
    solidTorusBasis i = (![((1 : ℝ), (0 : ℂ)), (0, 1), (0, I)] : Fin 3 → ℝ × ℂ) i :=
  solidTorusBasis.repr.injective <| Finsupp.ext fun j => by
    rw [solidTorusBasis.repr_self, solidTorusBasis_repr]
    fin_cases i <;> fin_cases j <;> simp

/-- The lift of the exchange covers it. -/
lemma tubeCover_tubeSwapLift (u : ℝ) {p : ℝ × ℂ} (hp : p.2 ≠ 0) :
    tubeCover (tubeSwapLift u p) = tubeSwap (tubeCover p) := by
  set c : Circle := Circle.exp (2 * π * u)
  set w := p.2 * starRingEnd ℂ (unitPoint u) with hw
  have hc : starRingEnd ℂ (unitPoint u) = ((c⁻¹ : Circle) : ℂ) := by
    rw [Circle.coe_inv_eq_conj]; rfl
  have hw0 : w ≠ 0 := by
    rw [hw, hc]; exact mul_ne_zero hp (Circle.coe_ne_zero _)
  have hn : ‖w‖ = ‖p.2‖ := by rw [hw, hc, norm_mul, Circle.norm_coe, mul_one]
  refine Prod.ext ?_ ?_
  · show Circle.exp (2 * π * (u + (log w).im / (2 * π))) = Circle.exp p.2.arg
    rw [mul_add, mul_div_cancel₀ _ two_pi_pos.ne', Circle.exp_add, log_im]
    refine Circle.ext (mul_left_cancel₀ (ofReal_ne_zero.2 (norm_ne_zero_iff.2 hp)) ?_)
    rw [Circle.coe_exp p.2.arg, norm_mul_exp_arg_mul_I, Circle.coe_mul, mul_left_comm, ← hn,
      Circle.coe_exp w.arg, norm_mul_exp_arg_mul_I, hw, hc, mul_left_comm, ← Circle.coe_mul,
      mul_inv_cancel, Circle.coe_one, mul_one]
  · show Complex.exp (((log w).re : ℂ) + (2 * π * p.1 : ℝ) * I) =
      (‖p.2‖ : ℂ) * (Circle.exp (2 * π * p.1) : ℂ)
    rw [Complex.exp_add, ← ofReal_exp, log_re, Real.exp_log (norm_pos_iff.2 hw0), hn,
      Circle.coe_exp]

/-- The lift is smooth near the direction it is centred at. -/
lemma contDiffAt_tubeSwapLift {u : ℝ} {p : ℝ × ℂ}
    (hp : p.2 * starRingEnd ℂ (unitPoint u) ∈ slitPlane) :
    ContDiffAt ℝ ∞ (tubeSwapLift u) p := by
  have hlog : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => log (q.2 * starRingEnd ℂ (unitPoint u))) p :=
    ((Complex.contDiffAt_log hp).restrict_scalars ℝ).comp p (contDiffAt_snd.mul contDiffAt_const)
  exact (contDiffAt_const.add ((imCLM.contDiff.contDiffAt.comp p hlog).div_const _)).prodMk
    (((ofRealCLM.contDiff.contDiffAt.comp p (reCLM.contDiff.contDiffAt.comp p hlog)).add
      ((ofRealCLM.contDiff.contDiffAt.comp p (contDiffAt_const.mul contDiffAt_fst)).mul
        contDiffAt_const)).cexp)

/-- At `(0, 1)` the lifted exchange has determinant `-1`. -/
lemma exists_hasFDerivAt_tubeSwapLift_zero :
    ∃ D : ℝ × ℂ →L[ℝ] ℝ × ℂ, HasFDerivAt (tubeSwapLift 0) D (0, 1) ∧
      LinearMap.det D.toLinearMap < 0 := by
  let R : ℝ × ℂ →L[ℝ] ℝ := reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)
  let J : ℝ × ℂ →L[ℝ] ℝ := imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)
  let F : ℝ × ℂ →L[ℝ] ℝ := (2 * π) • ContinuousLinearMap.fst ℝ ℝ ℂ
  refine ⟨((2 * π)⁻¹ • J).prod (ofRealCLM.comp R + (ofRealCLM.comp F).smulRight I), ?_, ?_⟩
  · have h1 : starRingEnd ℂ (unitPoint 0) = 1 := by simp [unitPoint]
    have hlog : HasFDerivAt (fun q : ℝ × ℂ => log q.2) (ContinuousLinearMap.snd ℝ ℝ ℂ) (0, 1) := by
      have := ((hasStrictDerivAt_log (x := (1 : ℂ)) (by simp)).hasDerivAt.hasFDerivAt
        |>.restrictScalars ℝ).comp ((0, 1) : ℝ × ℂ) (hasFDerivAt_snd (𝕜 := ℝ))
      refine this.congr_fderiv ?_
      ext v <;> simp
    have hA : HasFDerivAt (fun q : ℝ × ℂ => (log q.2).im / (2 * π)) ((2 * π)⁻¹ • J) (0, 1) := by
      simpa [div_eq_inv_mul] using (imCLM.hasFDerivAt.comp _ hlog).const_mul (2 * π)⁻¹
    have hB : HasFDerivAt
        (fun q : ℝ × ℂ => Complex.exp (((log q.2).re : ℂ) + (2 * π * q.1 : ℝ) * I))
        (ofRealCLM.comp R + (ofRealCLM.comp F).smulRight I) (0, 1) := by
      have hre : HasFDerivAt (fun q : ℝ × ℂ => ((log q.2).re : ℂ)) (ofRealCLM.comp R) (0, 1) :=
        ofRealCLM.hasFDerivAt.comp _ (reCLM.hasFDerivAt.comp _ hlog)
      have him : HasFDerivAt (fun q : ℝ × ℂ => ((2 * π * q.1 : ℝ) : ℂ) * I)
          ((ofRealCLM.comp F).smulRight I) (0, 1) :=
        ((ofRealCLM.comp F).smulRight I).hasFDerivAt.congr_of_eventuallyEq
          (.of_forall fun q => by simp [F])
      exact (hre.add him).cexp.congr_fderiv (by simp)
    have e : tubeSwapLift 0 = fun q : ℝ × ℂ =>
        ((log q.2).im / (2 * π),
          Complex.exp (((log q.2).re : ℂ) + (2 * π * q.1 : ℝ) * I)) :=
      funext fun q => by simp [tubeSwapLift, h1]
    rw [e]
    exact hA.prodMk hB
  · rw [← LinearMap.det_toMatrix solidTorusBasis, Matrix.det_fin_three]
    simp [LinearMap.toMatrix_apply, R, J, F, solidTorusBasis_repr, solidTorusBasis_apply,
      Real.pi_pos]

end Canon.Link
