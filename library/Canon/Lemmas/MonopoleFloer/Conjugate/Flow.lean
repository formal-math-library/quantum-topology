/-
The monopole equations on the blow-up for two fields which give the same spin-c structure.
-/
import Canon.Lemmas.MonopoleFloer.Conjugate.Basic

/-!
# The flow for conjugate data

Right multiplication of the spinors carries the gradient on the blow-up and its derivative for one
field to those for a conjugate field.

## Main results

* `MonopoleFloer.AreConjugate.blownGradient`, `MonopoleFloer.AreConjugate.hessian`: the gradient on
  the blow-up and its derivative.
* `MonopoleFloer.AreConjugate.isNondegenerate`: non-degenerate critical points.
-/

open Manifold MeasureTheory Quaternion SeibergWitten Set
open scoped ContDiff Manifold Quaternion RealInnerProductSpace

noncomputable section

namespace MonopoleFloer

/-- The derivative of a product with a constant of length one, even where it does not exist. -/
theorem deriv_mul_right_of_normSq_eq_one {G : ℍ[ℝ]} (hG : normSq G = 1) (f : ℝ → ℍ[ℝ]) (t : ℝ) :
    deriv (fun s => f s * G) t = deriv f t * G := by
  by_cases hf : DifferentiableAt ℝ f t
  · exact (hf.hasDerivAt.mul_const G).deriv
  · have h1 : ¬DifferentiableAt ℝ (fun s => f s * G) t := fun h => hf <| by
      have h2 := h.mul_const (star G)
      simpa only [mul_assoc, self_mul_star, hG, coe_one, mul_one] using h2
    rw [deriv_zero_of_not_differentiableAt hf, deriv_zero_of_not_differentiableAt h1, zero_mul]

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {g : Y → ℍ[ℝ]}
  {u u' : (y : Y) → TangentSpace (𝓡 3) y} {q q' : Field Y → Field Y} {c : BlownUp Y} {v : Tangent Y}

/-- The pair below the conjugate point. -/
theorem blowDown_conjugatePoint (c : BlownUp Y) :
    (conjugatePoint he g u c).blowDown = conjugateField he u g c.blowDown :=
  Prod.ext rfl (funext fun y => (smul_mul_assoc c.radius (c.spinor y) (g y)).symm)

/-- Moved points. -/
theorem conjugatePoint_move (c : BlownUp Y) (s : ℝ) (v : Tangent Y) :
    (conjugatePoint he g u c).move s (conjugateTangent g v) =
      conjugatePoint he g u (c.move s v) := by
  refine BlownUp.ext ?_ rfl (funext fun y => ?_)
  · exact add_right_comm _ _ _
  · change c.spinor y * g y + s • (v.2.2 y * g y) = (c.spinor y + s • v.2.2 y) * g y
    rw [add_mul, smul_mul_assoc]

/-- The conjugate of a smooth point. -/
theorem isSmoothField_conjugatePoint (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g) (hc : IsSmoothField (c.form, c.spinor)) :
    IsSmoothField ((conjugatePoint he g u c).form, (conjugatePoint he g u c).spinor) :=
  hc.conjugateField hn hg

namespace AreConjugate

variable (h : AreConjugate he g u u' q q')
include h

/-- **Gauge transforms** of points of the blow-up. -/
theorem gauge (θ : Y → ℂ) (c : BlownUp Y) :
    (conjugatePoint he g u c).gauge (e := e) he u' θ =
      conjugatePoint he g u (c.gauge (e := e) he u θ) := by
  have h1 := conjugateField_gaugeField (x := (c.form, c.spinor)) h.normSq_eq_one h.imQ_direction θ
  exact BlownUp.ext (congrArg Prod.fst h1).symm rfl (congrArg Prod.snd h1).symm

/-- Infinitesimal gauge transformations. -/
theorem gaugeDirection (c : BlownUp Y) (f : Y → ℝ) :
    MonopoleFloer.gaugeDirection (e := e) he u' (conjugatePoint he g u c) f =
      conjugateTangent g (MonopoleFloer.gaugeDirection (e := e) he u c f) := by
  refine Prod.ext rfl (Prod.ext rfl (funext fun y => ?_))
  change f y • spinorSMul (direction he u' y) Complex.I (c.spinor y * g y) =
    f y • spinorSMul (direction he u y) Complex.I (c.spinor y) * g y
  rw [direction_eq_conjVec h.imQ_direction, spinorSMul_conjVec_mul (h.normSq_eq_one y),
    smul_mul_assoc]

/-- Variations which are tangent to the gauge orbit. -/
theorem isOrbitTangent (hv : IsOrbitTangent he u c v) :
    IsOrbitTangent he u' (conjugatePoint he g u c) (conjugateTangent g v) := by
  obtain ⟨f, hf, rfl⟩ := hv
  exact ⟨f, hf, (h.gaugeDirection c f).symm⟩

/-- The perturbation on the blow-up. -/
theorem blownPerturbation (c : BlownUp Y) (y : Y) :
    MonopoleFloer.blownPerturbation q' (conjugatePoint he g u c) y =
      MonopoleFloer.blownPerturbation q c y * g y := by
  have h1 (x : Field Y) : (q' (conjugateField he u g x)).2 y = (q x).2 y * g y :=
    congrFun (congrArg Prod.snd (h.perturbation x)) y
  by_cases hr : c.radius = 0
  · have h2 (s : ℝ) : (q' ((conjugatePoint he g u c).form,
        s • (conjugatePoint he g u c).spinor)).2 y = (q (c.form, s • c.spinor)).2 y * g y := by
      rw [← h1]
      refine congrArg (fun x => (q' x).2 y) (Prod.ext rfl (funext fun z => ?_))
      exact (smul_mul_assoc s (c.spinor z) (g z)).symm
    have h3 : MonopoleFloer.blownPerturbation q' (conjugatePoint he g u c) y = _ :=
      if_neg (not_not.2 hr)
    rw [h3, MonopoleFloer.blownPerturbation, if_neg (not_not.2 hr)]
    simp only [h2]
    exact deriv_mul_right_of_normSq_eq_one (h.normSq_eq_one y) _ 0
  · have h3 : MonopoleFloer.blownPerturbation q' (conjugatePoint he g u c) y =
        c.radius⁻¹ • (q' (conjugatePoint he g u c).blowDown).2 y := if_pos hr
    rw [h3, blowDown_conjugatePoint, h1, MonopoleFloer.blownPerturbation, if_pos hr, smul_mul_assoc]

/-- The perturbed Dirac operators. -/
theorem spinorGradient (hc : IsSmoothField (c.form, c.spinor)) (y : Y) :
    MonopoleFloer.spinorGradient he u' q' (conjugatePoint he g u c) y =
      MonopoleFloer.spinorGradient he u q c y * g y := by
  have h1 := dirac_conjugateField (x := (c.form, c.spinor)) h.contMDiff_direction h.field_ne_zero
    h.contMDiff h.normSq_eq_one h.imQ_direction (hc.2.mdifferentiableAt (x := y) (by simp))
  rw [MonopoleFloer.spinorGradient, MonopoleFloer.spinorGradient, h.blownPerturbation, add_mul]
  refine congrArg (· + _) ((congrArg Neg.neg h1).trans (neg_mul _ _).symm)

variable [MeasurableSpace Y] [BorelSpace Y]

/-- Configurations. -/
theorem isConfiguration (hc : IsConfiguration e c) :
    IsConfiguration e (conjugatePoint he g u c) := by
  refine ⟨isSmoothField_conjugatePoint h.contMDiff_direction h.contMDiff hc.1, hc.2.1, ?_⟩
  have h1 (y : Y) : ‖g y‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, sq, ← normSq_eq_norm_mul_self, h.normSq_eq_one,
      one_pow]
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun y => ?_)) hc.2.2
  change ‖c.spinor y * g y‖ ^ 2 = ‖c.spinor y‖ ^ 2
  rw [norm_mul, h1, mul_one]

/-- Variations which are tangent to the blow-up. -/
theorem isTangent (hv : IsTangent e c v) :
    IsTangent e (conjugatePoint he g u c) (conjugateTangent g v) := by
  refine ⟨isSmoothField_conjugateVariation (h := (v.1, v.2.2)) h.contMDiff hv.1, ?_⟩
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun y => ?_)) hv.2
  exact inner_mul_right_of_normSq_eq_one (h.normSq_eq_one y) _ _

/-- The eigenvalues. -/
theorem rate (hc : IsSmoothField (c.form, c.spinor)) :
    MonopoleFloer.rate he u' q' (conjugatePoint he g u c) = MonopoleFloer.rate he u q c := by
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  refine Eq.trans (congrArg (fun z => ⟪c.spinor y * g y, z⟫) (h.spinorGradient hc y)) ?_
  exact inner_mul_right_of_normSq_eq_one (h.normSq_eq_one y) _ _

/-- **The gradient on the blow-up.** -/
theorem blownGradient (hc : IsSmoothField (c.form, c.spinor)) :
    MonopoleFloer.blownGradient he u' q' (conjugatePoint he g u c) =
      conjugateTangent g (MonopoleFloer.blownGradient he u q c) := by
  have h0 : IsSmoothField c.blowDown :=
    ⟨hc.1, (c.radius • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hc.2⟩
  have h1 := gradient_conjugateField h.contMDiff_direction h.field_ne_zero h.contMDiff
    h.normSq_eq_one h.imQ_direction h0 (h.perturbation _)
  rw [← blowDown_conjugatePoint] at h1
  have h2 := congrArg Prod.fst h1
  refine Prod.ext h2 (Prod.ext ?_ (funext fun y => ?_))
  · exact congrArg (· * c.radius) (h.rate hc)
  · change MonopoleFloer.spinorGradient he u' q' (conjugatePoint he g u c) y -
        MonopoleFloer.rate he u' q' (conjugatePoint he g u c) • (c.spinor y * g y) =
      (MonopoleFloer.spinorGradient he u q c y - MonopoleFloer.rate he u q c • c.spinor y) * g y
    rw [h.spinorGradient hc, h.rate hc, sub_mul, smul_mul_assoc]

/-- **The derivative of the gradient on the blow-up.** -/
theorem hessian (hc : IsSmoothField (c.form, c.spinor)) (hv : IsSmoothField (v.1, v.2.2)) :
    MonopoleFloer.hessian he u' q' (conjugatePoint he g u c) (conjugateTangent g v) =
      conjugateTangent g (MonopoleFloer.hessian he u q c v) := by
  have h1 (s : ℝ) : MonopoleFloer.blownGradient he u' q'
      ((conjugatePoint he g u c).move s (conjugateTangent g v)) =
        conjugateTangent g (MonopoleFloer.blownGradient he u q (c.move s v)) := by
    rw [conjugatePoint_move]
    exact h.blownGradient ⟨hc.1.add ((s • ContinuousLinearMap.id ℝ _).contMDiff.comp hv.1),
      hc.2.add ((s • ContinuousLinearMap.id ℝ _).contMDiff.comp hv.2)⟩
  simp only [MonopoleFloer.hessian, h1]
  exact Prod.ext rfl (Prod.ext rfl (funext fun y =>
    deriv_mul_right_of_normSq_eq_one (h.normSq_eq_one y) _ 0))

/-- **Critical points.** -/
theorem isCriticalPoint (hc : IsCriticalPoint he u q c) :
    IsCriticalPoint he u' q' (conjugatePoint he g u c) := by
  refine ⟨h.isConfiguration hc.1, ?_⟩
  rw [h.blownGradient hc.1.1, hc.2]
  exact Prod.ext rfl (Prod.ext rfl (funext fun y => zero_mul _))

/-- **Non-degenerate critical points.** -/
theorem isNondegenerate (hc : IsNondegenerate he u q c) :
    IsNondegenerate he u' q' (conjugatePoint he g u c) := by
  refine ⟨h.isCriticalPoint hc.1, fun v hv hw => ?_⟩
  have h1 := h.symm.isTangent hv
  have h2 := h.symm.isOrbitTangent hw
  have h3 := h.symm.hessian (isSmoothField_conjugatePoint h.contMDiff_direction h.contMDiff
    hc.1.1.1) hv.1
  rw [h.conjugatePoint_conjugatePoint] at h1 h2 h3
  rw [← h3] at h2
  have h4 := h.isOrbitTangent (hc.2 _ h1 h2)
  have h5 := conjugateTangent_star (g := fun y => star (g y)) h.symm.normSq_eq_one v
  simp only [star_star] at h5
  rwa [h5] at h4

end AreConjugate

end MonopoleFloer
