/-
The vector field of monopole Floer theory on the blow-up commutes with gauge transformations.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.Gauge

/-!
# Gauge transformations on the blow-up

A tame perturbation is gauge equivariant, so the vector field on the blow-up is so too, and the
number `Λ` is gauge invariant.

## Main results

* `MonopoleFloer.isConfiguration_gauge_point`: gauge transformations act on the blow-up.
* `MonopoleFloer.rate_gauge_of_isTame`: the number `Λ` is invariant.
* `MonopoleFloer.blownGradient_gauge_of_isTame`: the vector field is equivariant.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory SeibergWitten FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

/-- Multiplication of spinors by a complex number commutes with derivatives. -/
theorem deriv_spinorSMul {n : Fin 3 → ℝ} (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) {z : ℂ}
    (hz : z ≠ 0) (f : ℝ → ℍ[ℝ]) (t : ℝ) :
    deriv (fun s => spinorSMul n z (f s)) t = spinorSMul n z (deriv f t) := by
  have h1 (ψ : ℍ[ℝ]) : spinorSMul n 1 ψ = ψ := by simp [spinorSMul]
  let L : ℍ[ℝ] ≃ₗ[ℝ] ℍ[ℝ] :=
    { toFun := spinorSMul n z
      map_add' := spinorSMul_add n z
      map_smul' := fun c ψ => spinorSMul_smul n z c ψ
      invFun := spinorSMul n z⁻¹
      left_inv := fun ψ => by rw [spinorSMul_spinorSMul hn, mul_inv_cancel₀ hz, h1]
      right_inv := fun ψ => by rw [spinorSMul_spinorSMul hn, inv_mul_cancel₀ hz, h1] }
  exact congrArg (fun A : ℝ →L[ℝ] ℍ[ℝ] => A 1)
    (L.toContinuousLinearEquiv.comp_fderiv (f := f) (x := t))

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y} {g : Y → ℂ}
  (hu : ∀ y, u y ≠ 0) (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hg : g ∈ gaugeGroup Y) {c : BlownUp Y}
include hu hn hg

/-- Gauge transformations preserve the configurations. -/
theorem isConfiguration_gauge_point [MeasurableSpace Y] [BorelSpace Y] (hc : IsConfiguration e c) :
    IsConfiguration e (c.gauge (e := e) he u g) := by
  refine ⟨isSmoothField_gaugeField hn hg hc.1, hc.2.1, ?_⟩
  rw [← hc.2.2]
  exact integral_congr_ae (ae_of_all _ fun y => congrArg (· ^ 2)
    (norm_spinorSMul (direction_sq_add_sq_add_sq he u (hu y)) (hg.2 y) (c.spinor y)))

/-- The Dirac operator is gauge equivariant. -/
theorem diracOperator_gauge (hc : IsSmoothField (c.form, c.spinor)) (y : Y) :
    diracOperator he u (c.gauge (e := e) he u g).form (c.gauge (e := e) he u g).spinor y =
      spinorSMul (direction he u y) (g y) (diracOperator he u c.form c.spinor y) := by
  have h := congrArg (fun x : Field Y => x.2 y)
    (gradient_gaugeField_of_equivariant (q := fun _ => 0) hu hn hg hc
      (Prod.ext rfl (funext fun y => by simp [turnField, spinorSMul])))
  simp only [gradient, turnField, Prod.snd_zero, Pi.zero_apply, add_zero] at h
  exact h

variable [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y] (hq : IsTame he u q)
  (hc : IsSmoothField (c.form, c.spinor))
include hq hc

/-- A tame perturbation is equivariant on the blow-up. -/
theorem blownPerturbation_gauge (y : Y) :
    blownPerturbation q (c.gauge (e := e) he u g) y =
      spinorSMul (direction he u y) (g y) (blownPerturbation q c y) := by
  have h (s : ℝ) : (q ((c.gauge (e := e) he u g).form, s • (c.gauge (e := e) he u g).spinor)).2 y =
      spinorSMul (direction he u y) (g y) ((q (c.form, s • c.spinor)).2 y) := by
    have h0 : gaugeField he u g (c.form, s • c.spinor) =
        ((c.gauge (e := e) he u g).form, s • (c.gauge (e := e) he u g).spinor) :=
      Prod.ext rfl (funext fun y => spinorSMul_smul _ _ _ _)
    rw [← h0]
    exact congrArg (fun x : Field Y => x.2 y) (apply_gaugeField_of_isTame hq hu hn hg
      (x := (c.form, s • c.spinor))
      ⟨hc.1, (s • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hc.2⟩)
  have hr : (c.gauge (e := e) he u g).radius = c.radius := rfl
  simp only [blownPerturbation, hr, BlownUp.blowDown, h]
  split_ifs
  · exact (spinorSMul_smul _ _ _ _).symm
  · exact deriv_spinorSMul (direction_sq_add_sq_add_sq he u (hu y))
      (norm_ne_zero_iff.1 (by simp [hg.2 y])) _ 0

/-- The perturbed Dirac operator is gauge equivariant on the blow-up. -/
private theorem spinorGradient_gauge (y : Y) :
    spinorGradient he u q (c.gauge (e := e) he u g) y =
      spinorSMul (direction he u y) (g y) (spinorGradient he u q c y) := by
  simp only [spinorGradient, diracOperator_gauge hu hn hg hc,
    blownPerturbation_gauge hu hn hg hq hc, spinorSMul_add]

/-- **The number `Λ` is gauge invariant.** -/
theorem rate_gauge_of_isTame : rate he u q (c.gauge (e := e) he u g) = rate he u q c := by
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [spinorGradient_gauge hu hn hg hq hc]
  exact inner_spinorSMul (direction_sq_add_sq_add_sq he u (hu y)) (hg.2 y) _ _

/-- **The vector field on the blow-up is gauge equivariant.** -/
theorem blownGradient_gauge_of_isTame :
    blownGradient he u q (c.gauge (e := e) he u g) =
      ((blownGradient he u q c).1, (blownGradient he u q c).2.1, fun y =>
        spinorSMul (direction he u y) (g y) ((blownGradient he u q c).2.2 y)) := by
  have hdown : (c.gauge (e := e) he u g).blowDown = gaugeField he u g c.blowDown :=
    Prod.ext rfl (funext fun y => (spinorSMul_smul _ _ _ _).symm)
  have hgrad := gradient_gaugeField_of_equivariant (q := q) hu hn hg (x := c.blowDown)
    ⟨hc.1, (c.radius • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hc.2⟩
    (apply_gaugeField_of_isTame hq hu hn hg
      ⟨hc.1, (c.radius • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hc.2⟩)
  refine Prod.ext ?_ (Prod.ext ?_ (funext fun y => ?_))
  · simp only [blownGradient, hdown, hgrad, turnField]
  · simp only [blownGradient, rate_gauge_of_isTame hu hn hg hq hc]
    rfl
  · simp only [blownGradient, rate_gauge_of_isTame hu hn hg hq hc,
      spinorGradient_gauge hu hn hg hq hc, sub_eq_add_neg, spinorSMul_add, ← neg_smul,
      spinorSMul_smul]
    rfl

end MonopoleFloer
