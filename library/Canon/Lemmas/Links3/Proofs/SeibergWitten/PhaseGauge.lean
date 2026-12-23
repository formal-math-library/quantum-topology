import Canon.Lemmas.SeibergWitten.Cylinder.EndModuli.ScreenedGauge.Phase
import Canon.Lemmas.SeibergWitten.GaugeGroup.Exponential
import Canon.Published3.SeibergWitten.GaugeAction

/-!
# The action of phases

The proofs about manifolds with an end let a function `k` act on pairs of a spinor and a one-form by
`SeibergWitten.Cylinder.phaseGauge`: the spinor is turned by the angle `k`, and `2 dk` is added to
the one-form.  This is the official action of the gauge transformation `exp (i k)`.

## Main result

* `Published3.Links.PhaseGauge.phaseGauge_eq_gaugeAction`
-/

open Manifold Quaternion Set
open scoped ContDiff

namespace Published3.Links.PhaseGauge

open _root_.SeibergWitten Cylinder

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- **A function acts by its phases** as the gauge transformation `exp (i k)`. -/
theorem phaseGauge_eq_gaugeAction (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) {k : M → ℝ} (hk : MDifferentiable I 𝓘(ℝ) k)
    (c : M → ℍ[ℝ] × (Fin 3 → ℝ)) :
    phaseGauge he u k c =
      Published3.SeibergWitten.gaugeAction he u (fun x => Complex.exp (k x * Complex.I)) c := by
  refine funext fun x => Prod.ext ?_ (funext fun i => ?_)
  · simp only [phaseGauge, phaseQuat, Published3.SeibergWitten.gaugeAction, spinorSMul,
      ← Complex.exp_neg, ← neg_mul, ← Complex.ofReal_neg, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg, neg_smul, sub_neg_eq_add]
  · simp only [phaseGauge, Published3.SeibergWitten.gaugeAction]
    rw [frameDeriv_expI (hk x) i, mul_smul_comm, mul_comm Complex.I,
      inv_mul_cancel_left₀ (Complex.exp_ne_zero _)]
    simp

end Published3.Links.PhaseGauge
