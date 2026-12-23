/-
Existence of the deformed Drinfeld tensor product of two modules over the quantum loop algebra.
-/
import Canon.Lemmas.StatementNotions.MeromorphicTensor.LoopTensor.Generic
import Canon.Lemmas.StatementNotions.MeromorphicTensor.LoopTensor.Hom

/-!
# The deformed Drinfeld tensor product exists for generic parameters

The matrix entries of the currents of a finite-dimensional module satisfy a linear recurrence.  For
generic `ζ` the recurrence of `V(ζ)` is coprime to that of `W`, and then the quantum loop algebra
acts on `V ⊗ W` by the deformed Drinfeld coproduct.

## Main results

* `StatementNotions.MeromorphicTensor.eventually_exists_isDrinfeldTensor_loop`
-/

open Filter Polynomial QuantumGroup QuantumGroup.GTL QuantumGroup.QuantumAffine TensorProduct
open scoped ModuleCat

namespace StatementNotions.MeromorphicTensor

/-- A rotation fixes `c^{1/2}`. -/
theorem scaleAffine_cHalf {I : Type} {C : CartanDatum I} {q : ℂˣ} (a : ℂˣ) (s : ℤˣ) :
    GarsideBaxter.Borel.scaleAffine C q a (cHalf C q s) = cHalf C q s := by
  rw [GarsideBaxter.Borel.scaleAffine, cHalf, QuantumAffine.lift_mk,
    GarsideBaxter.Borel.lift_scaleGen_freeC]

/-- **Two finite-dimensional modules of type `1` over the quantum loop algebra have a deformed
Drinfeld tensor product for a generic parameter.** -/
theorem eventually_exists_isDrinfeldTensor_loop {I : Type} [Fintype I] {C : CartanDatum I} {q : ℂˣ}
    (hq : ‖(q : ℂ)‖ ≠ 1) (V W : ModuleCat.{0} (QuantumAffine C q)) [FiniteDimensional ℂ V]
    [FiniteDimensional ℂ W] (hV : ∀ v : V, cHalf C q 1 • v = v)
    (hW : ∀ w : W, cHalf C q 1 • w = w) :
    ∀ᶠ s in codiscrete ℂ, ∃ (U : ModuleCat.{0} (QuantumAffine C q)) (e : V ⊗[ℂ] W ≃ₗ[ℂ] U),
      QuantumAffine.IsDrinfeldTensor C q (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I * s))
        (Complex.exp_ne_zero _)) e := by
  have hq4 := fun i => qPow_pow_four_ne_one (C := C) hq i
  obtain ⟨p, hp⟩ := exists_isCurrentDenominator (V := V) hV hq4
  obtain ⟨e, he⟩ := exists_isCurrentDenominator (V := W) hW hq4
  have he1 : e ≠ 0 := by
    rintro rfl
    exact he.1 (coeff_zero 0)
  have hA := finite_poleSet (V := V) hV hq4
  filter_upwards [eventually_isCoprime_comp hp.1 he1,
    eventually_disjoint_cycExp_smul hA.1 hA.2 (finite_poleSet (V := W) hW hq4).1] with s hpe hd
  set ζ : ℂˣ := Units.mk0 (Complex.exp (2 * Real.pi * Complex.I * s)) (Complex.exp_ne_zero _)
  have hζ : cycExp s = ζ := rfl
  rw [hζ] at hpe
  set p' := p.comp (Polynomial.C (ζ : ℂ)⁻¹ * Polynomial.X) with hp'
  have hpV : ∀ s i, aeval (seqShift (Module.End ℂ V)) p'
      (fun k => (ζ : ℂ) ^ k • Algebra.lsmul ℂ ℂ V (x C q s i k)) = 0 := fun s i => by
    funext k
    rw [hp', aeval_seqShift_comp (inv_ne_zero ζ.ne_zero)]
    simp only [smul_smul, ← mul_zpow, inv_mul_cancel₀ ζ.ne_zero, one_zpow, one_smul]
    rw [aeval_x_eq_zero hp, Pi.zero_apply, smul_zero]
  have hl : leftAction C q V W ζ (cHalf C q 1) = 1 := by
    rw [leftAction, AlgHom.comp_apply, AlgHom.comp_apply, scaleAffine_cHalf,
      show Algebra.lsmul ℂ ℂ V (cHalf C q 1) = 1 from LinearMap.ext hV, map_one]
  have hr : rightAction C q V W (cHalf C q 1) = 1 := by
    rw [rightAction, AlgHom.comp_apply,
      show Algebra.lsmul ℂ ℂ W (cHalf C q 1) = 1 from LinearMap.ext hW, map_one]
  have hlx : ∀ s i, aeval (seqShift (Module.End ℂ (V ⊗[ℂ] W))) p'
      (fun k => leftAction C q V W ζ (x C q s i k)) = 0 := fun s i => by
    simp only [leftAction_x]
    funext k
    exact (map_aeval_seqShift (Module.End.rTensorAlgHom ℂ V W).toLinearMap p' _ k).symm.trans
      (by rw [hpV, Pi.zero_apply, map_zero, Pi.zero_apply])
  have hrx : ∀ s i, aeval (seqShift (Module.End ℂ (V ⊗[ℂ] W))) e
      (fun k => rightAction C q V W (x C q s i k)) = 0 := fun s i => by
    funext k
    exact (map_aeval_seqShift (Module.End.lTensorAlgHom ℂ W V).toLinearMap e
      (fun k => Algebra.lsmul ℂ ℂ W (x C q s i k)) k).symm.trans
        (by rw [aeval_x_eq_zero he, Pi.zero_apply, map_zero, Pi.zero_apply])
  have hqi : ∀ i, ¬ IsOfFinOrder (qPow C q i) := fun i h =>
    hq (Units.isOfFinOrder_val.2 (h.of_pow (C.d_pos i).ne')).norm_eq_one
  obtain ⟨D, hD, hphi, h1, h2, h3, h4⟩ := exists_drinfeldHom hqi
    (commute_leftAction_rightAction (C := C) (V := V) (W := W) ζ) hl hr hpe hlx hrx
  exact ⟨_, twistEquiv D, isDrinfeldTensor_of_recurrences hq4 hV hW hd hpe
    (by simpa [hp'] using hp.1) he.1 hpV (aeval_x_eq_zero he) D hD hphi h1 h2 h3 h4⟩

end StatementNotions.MeromorphicTensor
