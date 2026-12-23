/-
The operators of the points of the blow-up, from the derivative of the spinor part of the gradient.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.LinearisedFlow
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.MixedTerm

/-!
# The operator of a point of the blow-up

The operator that orients a point `(a, r, φ)` of the blow-up contains the derivative of the vector
field on the blow-up, whose last components are `Λ r` and `S - Λ φ` with the spinor part `S` of the
gradient and `Λ = ⟪φ, S⟫`.  Here it is expressed by the extended Hessian of the pair `(a, r φ)` and
the derivative of `S`, on the boundary of the blow-up as well.

## Main results

* `MonopoleFloer.hessian_eq`: the derivative of the vector field.
* `MonopoleFloer.extendedHessian_eq`: the operator of a point.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory FurtherProofs.MonopoleKnot
open SeibergWitten (direction spinorSMul contMDiff_direction)

noncomputable section

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y} {c : BlownUp Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)

include hu hu0 hq

/-- **The derivative of the vector field on the blow-up** at any point, from the derivative of its
spinor part before the projection to the unit sphere. -/
theorem hessian_eq (hc : IsSmoothField (c.form, c.spinor)) {v : Tangent Y}
    (hv : IsSmoothField (v.1, v.2.2)) {S : Y → ℍ[ℝ]}
    (hS : ∀ y, HasDerivAt (fun s : ℝ => spinorGradient he u q (c.move s v) y) (S y) 0) {l : ℝ}
    (hl : l = ∫ y, (⟪v.2.2 y, spinorGradient he u q c y⟫ + ⟪c.spinor y, S y⟫) ∂frameVolume e) :
    hessian he u q c v =
      ((fieldDerivative (gradient he u q) ![pushTangent c v] c.blowDown).1,
        l * c.radius + rate he u q c * v.2.1,
        fun y => S y - l • c.spinor y - rate he u q c • v.2.2 y) := by
  have hφs (y : Y) : HasDerivAt (fun s : ℝ => (c.move s v).spinor y) (v.2.2 y) 0 :=
    (((hasDerivAt_id (0 : ℝ)).smul_const (v.2.2 y)).const_add (c.spinor y)).congr_deriv
      (one_smul ℝ _)
  have hrs : HasDerivAt (fun s : ℝ => (c.move s v).radius) v.2.1 0 :=
    (((hasDerivAt_id (0 : ℝ)).mul_const v.2.1).const_add c.radius).congr_deriv (one_mul _)
  have hz := isSmoothFamily_add_smul hc hv
  have hR : HasDerivAt (fun s : ℝ => rate he u q (c.move s v)) l 0 := by
    refine (hasDerivAt_integral he ((contDiff_inner (𝕜 := ℝ) (E := ℍ[ℝ]) (n := ∞)).contMDiff.comp
      (hz.2.prodMk_space (contMDiff_spinorGradient_family hu hu0 hq hz
        (r := fun s => c.radius + s * v.2.1) (contDiff_const.add (contDiff_id.mul
          contDiff_const))))) 0).congr_deriv (Eq.trans ?_ hl.symm)
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    refine ((hφs y).inner ℝ (hS y)).deriv.trans ?_
    rw [move_zero, add_comm]
  refine Prod.ext (funext fun y => funext fun k => ?_) (Prod.ext ?_ (funext fun y => ?_))
  · have h1 := (hasDerivAt_apply_curve (isSmoothMap_gradient (contMDiff_direction he u hu hu0)
      hq.smooth) (isSmoothField_blowDown hc) (isSmoothField_pushTangent hc hv)
      (k := (0, v.2.1 • v.2.2))
      ⟨contMDiff_const, (v.2.1 • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hv.2⟩ y).1
    simp only [← blowDown_move] at h1
    exact (hasDerivAt_pi.1 h1 k).deriv
  · refine (hR.mul hrs).deriv.trans ?_
    rw [move_zero]
  · refine ((hS y).sub (hR.smul (hφs y))).deriv.trans ?_
    rw [move_zero]
    module

/-- The spinor part of the gradient at a point is smooth. -/
theorem contMDiff_spinorGradient_point (hc : IsSmoothField (c.form, c.spinor)) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (spinorGradient he u q c) := by
  have h : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
      fun p : ℝ × Y => spinorGradient he u q c p.2 :=
    contMDiff_spinorGradient_family hu hu0 hq (isSmoothFamily_const hc) contDiff_const
  have hi : ContMDiff (𝓡 3) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ fun y : Y => ((0 : ℝ), y) :=
    contMDiff_const.prodMk contMDiff_id
  exact (h.comp hi).congr fun y => rfl

/-- **The operator of a point of the blow-up**, from the derivative of the spinor part of the vector
field before the projection to the unit sphere. -/
theorem extendedHessian_eq (hc : IsConfiguration e c) {w : Extended Y} (hw : IsSmoothExtended w)
    {A S : Y → ℍ[ℝ]} (hA : Continuous A)
    (hS : ∀ y, HasDerivAt (fun s : ℝ => spinorGradient he u q (c.move s (toTangent e c w.2)) y)
      (S y) 0)
    (hAS : ∀ y, A y = S y + (toTangent e c w.2).2.1 • spinorGradient he u q c y +
      w.1 y • spinorSMul (direction he u y) Complex.I (c.spinor y)) :
    extendedHessian he u q c w =
      ((pairHessian he u q c.blowDown (spread e c w)).1 + fun y => ‖c.spinor y‖ ^ 2 *
          ∫ z, ⟪spinorSMul (direction he u z) Complex.I (c.spinor z), w.2.2 z⟫ ∂frameVolume e,
        (pairHessian he u q c.blowDown (spread e c w)).2.1,
        fun y => A y - rate he u q c • (toTangent e c w.2).2.2 y + ((c.radius - 1) *
          (∫ z, ⟪spinorGradient he u q c z, w.2.2 z⟫ ∂frameVolume e +
            ∫ z, ⟪c.spinor z, A z⟫ ∂frameVolume e -
              2 * rate he u q c * (toTangent e c w.2).2.1)) • c.spinor y) := by
  set v := toTangent e c w.2 with hv
  have hvs : IsSmoothField (v.1, v.2.2) := (isTangent_toTangent he hc hw.2).1
  set l := ∫ y, (⟪v.2.2 y, spinorGradient he u q c y⟫ + ⟪c.spinor y, S y⟫) ∂frameVolume e with hl
  have hH := hessian_eq hu hu0 hq hc.1 hvs hS hl
  have hφ := hc.1.2.continuous
  have hs := (contMDiff_spinorGradient_point hu hu0 hq hc.1).continuous
  have hη := hvs.2.continuous
  have i0 (y : Y) : ⟪c.spinor y, spinorSMul (direction he u y) Complex.I (c.spinor y)⟫ = 0 :=
    inner_spinorSMul_I _
  have hl' : l = ∫ z, ⟪spinorGradient he u q c z, w.2.2 z⟫ ∂frameVolume e +
      ∫ z, ⟪c.spinor z, A z⟫ ∂frameVolume e - 2 * rate he u q c * v.2.1 := by
    have i1 := integrable_frameVolume he (hs.inner hw.2.2.continuous)
    have i2 := integrable_frameVolume he (hφ.inner hA)
    have i3 := integrable_frameVolume he (hφ.inner hs)
    have i4 : Integrable (fun y => ⟪spinorGradient he u q c y, w.2.2 y⟫ + ⟪c.spinor y, A y⟫)
      (frameVolume e) := i1.add i2
    rw [hl, rate, mul_right_comm, ← integral_const_mul, ← integral_add i1 i2,
      ← integral_sub i4 (i3.const_mul _)]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    have h1 : ⟪v.2.2 y, spinorGradient he u q c y⟫ = ⟪spinorGradient he u q c y, w.2.2 y⟫ -
        v.2.1 * ⟪c.spinor y, spinorGradient he u q c y⟫ := by
      rw [real_inner_comm, show v.2.2 y = w.2.2 y - v.2.1 • c.spinor y from rfl, inner_sub_right,
        real_inner_smul_right, real_inner_comm (c.spinor y)]
    simp only [h1, hAS, inner_add_right, real_inner_smul_right, i0]
    ring
  refine Prod.ext (funext fun y => ?_) (Prod.ext (funext fun y => ?_) (funext fun y => ?_))
  · have h3 : ⟪spinorSMul (direction he u y) Complex.I (c.spinor y), c.spinor y⟫ = 0 := by
      rw [real_inner_comm, inner_spinorSMul_I]
    simp only [spread, extendedHessian, gaugeFixing, pairHessian, orbitAdjoint, pushTangent,
      toTangent, BlownUp.blowDown, Pi.add_apply, Pi.smul_apply, SeibergWitten.spinorSMul_smul,
      inner_add_right, inner_sub_right, real_inner_smul_left, real_inner_smul_right, h3]
    ring
  · have h1 : (extendedHessian he u q c w).2.1 =
        (hessian he u q c v).1 + (gaugeDirection (e := e) he u c w.1).1 := rfl
    rw [h1, hH]
    rfl
  · have h1 : (extendedHessian he u q c w).2.2 y = (hessian he u q c v).2.2 y +
        w.1 y • spinorSMul (direction he u y) Complex.I (c.spinor y) +
          ((hessian he u q c v).2.1 + 0) • c.spinor y +
            v.2.1 • (spinorGradient he u q c y - rate he u q c • c.spinor y) := rfl
    rw [h1, hH, ← hl']
    dsimp only
    rw [hAS]
    module

end MonopoleFloer
