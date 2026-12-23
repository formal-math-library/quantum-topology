/-
Zeros of the gradients and flow lines for two fields which give the same spin-c structure.
-/
import Canon.Lemmas.MonopoleFloer.Conjugate.Functional
import Canon.Lemmas.MonopoleFloer.Conjugate.Trajectory
import Canon.Lemmas.MonopoleFloer.ConjugateHessian
import Canon.Lemmas.MonopoleFloer.Levels.FlowLimits

/-!
# Monopoles for conjugate data

Right multiplication of the spinors carries zeros of the gradient where the functional is Morse,
flow lines and the monopoles of a critical class to those for a conjugate field.

## Main results

* `MonopoleFloer.AreConjugate.isMorseAt`: **zeros of the gradients**.
* `MonopoleFloer.AreConjugate.isFlowLine`: **flow lines**.
* `MonopoleFloer.AreConjugate.isRepresentedBy_blowUp_iff`: the monopoles of a class.
-/

open Filter Manifold MeasureTheory Quaternion FurtherProofs.MonopoleKnot SeibergWitten Set
open scoped ContDiff Manifold Quaternion RealInnerProductSpace

noncomputable section

namespace MonopoleFloer.AreConjugate

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {g : Y → ℍ[ℝ]}
  {u u' : (y : Y) → TangentSpace (𝓡 3) y} {q q' : Field Y → Field Y} {x y : Field Y}
  {z : ℝ → Field Y} (h : AreConjugate he g u u' q q')
include h

/-- **Morse zeros** of the gradients. -/
theorem isMorseAt (hq : IsSmoothMap q) (hq' : IsSmoothMap q') (hx : IsMorseAt he u q x) :
    IsMorseAt he u' q' (conjugateField he u g x) where
  toIsStationary := h.isStationary hx.toIsStationary
  eq_zero v hv h1 h2 := by
    set w := conjugateVariation (fun y => star (g y)) v
    have hw : IsSmoothField w := isSmoothField_conjugateVariation h.symm.contMDiff hv
    have h3 : conjugateVariation g w = v := by
      simpa only [star_star] using conjugateVariation_star (g := fun y => star (g y))
        (fun y => (normSq_star (a := g y)).trans (h.normSq_eq_one y)) v
    rw [← h3] at h1 h2 ⊢
    rw [orbitAdjoint_conjugateField h.normSq_eq_one h.imQ_direction] at h1
    rw [fieldDerivative_gradient_conjugateField h.contMDiff_direction h.field_ne_zero h.contMDiff
      h.normSq_eq_one h.imQ_direction hq hq' h.perturbation hx.smooth hw] at h2
    have h4 : MonopoleFloer.fieldDerivative (gradient he u q) ![w] x = 0 :=
      (conjugateVariation_star h.normSq_eq_one _).symm.trans
        ((congrArg (conjugateVariation _) h2).trans (Prod.ext rfl (funext fun y => zero_mul _)))
    rw [hx.eq_zero w hw h1 h4]
    exact Prod.ext rfl (funext fun y => zero_mul _)

/-- **Flow lines.** -/
theorem isFlowLine [T2Space Y] [CompactSpace Y] (hz : IsFlowLine he u q x y z) :
    IsFlowLine he u' q' (conjugateField he u g x) (conjugateField he u g y)
      fun t => conjugateField he u g (z t) := by
  have hs := isSmoothField_slice hz.smooth
  have h1 := contMDiff_conjugationForm h.contMDiff_direction h.contMDiff
  have h2 {l : Filter ℝ} [l.NeBot] [l.IsCountablyGenerated] {x : Field Y}
      (hl : TendsToField e l z x) : TendsToField e l (fun t => conjugateField he u g (z t))
        (conjugateField he u g x) := by
    have hx := hl.isSmoothField he hs
    exact ⟨tendsSmoothly_add he (fun t => (hs t).1) (fun _ => h1) hx.1 h1 hl.1
      fun w ε hε => .of_forall fun t y => by simpa using hε,
      hl.2.mul_right he h.contMDiff (fun t => (hs t).2) hx.2⟩
  refine ⟨hz.smooth.conjugateField h.contMDiff_direction h.contMDiff, fun t => ?_,
    h2 hz.tendsto_atBot, h2 hz.tendsto_atTop⟩
  rw [gradient_conjugateField h.contMDiff_direction h.field_ne_zero h.contMDiff h.normSq_eq_one
    h.imQ_direction (hs t) (h.perturbation _)]
  have h3 : timeDeriv 1 (fun t => conjugateField he u g (z t)) t =
      conjugateVariation g (timeDeriv 1 z t) := by
    simp only [timeDeriv, iteratedDeriv_one]
    exact Prod.ext (funext fun y => deriv_add_const _)
      (funext fun y => deriv_mul_right_of_normSq_eq_one (h.normSq_eq_one y) _ t)
  rw [h3, hz.flow]
  exact Prod.ext rfl (funext fun y => neg_mul _ _)

/-- Each pair for the conjugate field is a conjugate pair. -/
theorem exists_conjugateField_eq (x : Field Y) : ∃ x₀, conjugateField he u g x₀ = x :=
  ⟨_, by simpa only [star_star] using h.symm.conjugateField_conjugateField x⟩

variable [MeasurableSpace Y] [BorelSpace Y]

/-- Conjugates of pairs, on the blow-up. -/
theorem conjugatePoint_blowUp (x : Field Y) :
    conjugatePoint he g u (blowUp e x) = blowUp e (conjugateField he u g x) := by
  have h1 (y : Y) : ‖x.2 y * g y‖ = ‖x.2 y‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, inner_mul_right_of_normSq_eq_one (h.normSq_eq_one y)]
  have h2 : √(∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume e) =
      √(∫ y, ‖(conjugateField he u g x).2 y‖ ^ 2 ∂frameVolume e) :=
    congrArg Real.sqrt (integral_congr_ae (ae_of_all _ fun y => congrArg (· ^ 2) (h1 y).symm))
  exact BlownUp.ext rfl h2 (funext fun y => (smul_mul_assoc (√_)⁻¹ (x.2 y) (g y)).trans
    (congrArg (fun r : ℝ => r⁻¹ • (x.2 y * g y)) h2))

/-- The pairs of corresponding classes. -/
theorem isRepresentedBy_blowUp_iff {a : CriticalClass he u q} :
    (h.classMap a).IsRepresentedBy he u' q' (blowUp e (conjugateField he u g x)) ↔
      a.IsRepresentedBy he u q (blowUp e x) := by
  refine ⟨fun h1 => ?_, fun h1 => h.conjugatePoint_blowUp x ▸ h.isRepresentedBy h1⟩
  have h2 := h.symm.isRepresentedBy h1
  rwa [h.symm.conjugatePoint_blowUp, h.classMap_classMap, h.conjugateField_conjugateField] at h2

end MonopoleFloer.AreConjugate
