/-
The slopes of the levels of stationary pairs for multiples of a perturbation.
-/
import Canon.Lemmas.MonopoleFloer.Levels.Slow
import Canon.Lemmas.MonopoleFloer.Levels.StationaryDerivative
import Canon.Lemmas.MonopoleFloer.Levels.StationaryValue

/-!
# Levels for multiples of a perturbation

Let the perturbations along a path of data be the exterior derivatives of one-forms.  For the
multiples of the perturbations by a number `r`, the level of a stationary pair is its value, divided
by `π r`.  Its slope is given by the changes of the one-forms and of the metrics.

## Main result

* `FurtherProofs.MonopoleKnot.DataPath.hasDerivAt_levelAt_scale`
-/

open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace Topology
open Filter Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set SeibergWitten

noncomputable section

namespace FurtherProofs.MonopoleKnot.DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] (P : DataPath Y) {l : ℝ → Y → Fin 3 → ℝ}
  (hl : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => l p.1 p.2)
  (hdl : ∀ t k y, frameCurl (P.isLocalFrameOn t) (fun k y => l t y k) k y = P.form t y k)

include hl hdl in
/-- **The slope of the level of a stationary pair** for a large multiple of the perturbation. -/
theorem hasDerivAt_levelAt_scale {r : ℝ} (hr : 0 < r) {t : ℝ} {x : MonopoleFloer.Field Y}
    (hx : IsStationary ((P.scale r).datum t).isLocalFrameOn ((P.scale r).datum t).field
      ((P.scale r).datum t).perturbation x) {φ : Y → ℍ[ℝ]} (hφ : φ = (√r)⁻¹ • x.2) {c : ℝ → ℝ}
    {c' : ℝ} (hc : HasDerivAt c c' t) (m : ℤ) :
    HasDerivAt ((P.scale r).levelAt (fun _ => (Real.pi * r)⁻¹) c t x m)
      ((4 * Real.pi)⁻¹ * (∫ y, P.formSpeed l t y ⬝ᵥ
          (starCurvature (P.isLocalFrameOn t) (P.datum t).field x.1 y -
            starCurvature (P.isLocalFrameOn t) (P.datum t).field 0 y) ∂frameVolume (P.frame t) -
        2 * ∫ y, ∑ j, ∑ k, P.strain t y j k *
          ⟪φ y, imQ (Pi.single k 1) * spinorDeriv (P.isLocalFrameOn t) (P.datum t).field y (x.1 y)
            (φ y) (fun i => frameDeriv (P.frame t) i φ y) j⟫ ∂frameVolume (P.frame t)) + c') t := by
  have h1 : diracOperator (P.isLocalFrameOn t) (P.datum t).field x.1 x.2 = 0 :=
    funext fun y => (add_zero _).symm.trans (congrFun (congrArg Prod.snd hx.gradient_eq_zero) y)
  have h2 := (P.scale r).hasDerivAt_value_of_diracOperator_eq_zero (l := fun t y => r • l t y)
    ((r • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)).contMDiff.comp hl) (fun t k y => by
      refine (frameCurl_const_mul (P.isLocalFrameOn t) r (fun j => ?_) k).trans ?_
      · exact (((contMDiff_pi_space.1 (hl.comp (contMDiff_const.prodMk contMDiff_id)) j :
          ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun y => l t y j)) y).mdifferentiableAt (by simp)
      · rw [hdl]
        rfl) hx.smooth h1 m
  have h3 : ∫ y, (P.scale r).formSpeed (fun t y => r • l t y) t y ⬝ᵥ
      (starCurvature (P.isLocalFrameOn t) (P.datum t).field x.1 y -
        starCurvature (P.isLocalFrameOn t) (P.datum t).field 0 y) ∂frameVolume (P.frame t) =
      r * ∫ y, P.formSpeed l t y ⬝ᵥ
        (starCurvature (P.isLocalFrameOn t) (P.datum t).field x.1 y -
          starCurvature (P.isLocalFrameOn t) (P.datum t).field 0 y) ∂frameVolume (P.frame t) := by
    have h4 (y : Y) : (P.scale r).formSpeed (fun t y => r • l t y) t y = r • P.formSpeed l t y :=
      funext fun k => by
        simp only [formSpeed, Pi.smul_apply, Matrix.mulVec_smul, smul_eq_mul]
        exact deriv_const_mul_field r
    simp only [h4, smul_dotProduct, smul_eq_mul]
    exact integral_const_mul r _
  have h4 : ∫ y, ∑ j, ∑ k, P.strain t y j k *
      ⟪x.2 y, imQ (Pi.single k 1) * spinorDeriv (P.isLocalFrameOn t) (P.datum t).field y (x.1 y)
        (x.2 y) (fun i => frameDeriv (P.frame t) i x.2 y) j⟫ ∂frameVolume (P.frame t) =
      r * ∫ y, ∑ j, ∑ k, P.strain t y j k *
        ⟪φ y, imQ (Pi.single k 1) * spinorDeriv (P.isLocalFrameOn t) (P.datum t).field y (x.1 y)
          (φ y) (fun i => frameDeriv (P.frame t) i φ y) j⟫ ∂frameVolume (P.frame t) := by
    have h5 : √r • φ = x.2 := by rw [hφ, smul_inv_smul₀ (Real.sqrt_pos.2 hr).ne']
    have h6 : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ :=
      hφ ▸ ((√r)⁻¹ • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hx.smooth.2
    have h7 (y : Y) (j k : Fin 3) : ⟪x.2 y, imQ (Pi.single k 1) * spinorDeriv (P.isLocalFrameOn t)
        (P.datum t).field y (x.1 y) (x.2 y) (fun i => frameDeriv (P.frame t) i x.2 y) j⟫ =
        r * ⟪φ y, imQ (Pi.single k 1) * spinorDeriv (P.isLocalFrameOn t) (P.datum t).field y
          (x.1 y) (φ y) (fun i => frameDeriv (P.frame t) i φ y) j⟫ := by
      have h8 (i : Fin 3) : frameDeriv (P.frame t) i x.2 y = √r • frameDeriv (P.frame t) i φ y := by
        rw [← h5, frameDeriv_const_smul i _ (h6.mdifferentiableAt (by simp))]
      have h9 : x.2 y = √r • φ y := (congrFun h5 y).symm
      simp only [spinorDeriv, h8, h9, mul_smul_comm, smul_mul_assoc, smul_comm _ (√r),
        ← smul_add, ← smul_sub, real_inner_smul_left, real_inner_smul_right]
      rw [← mul_assoc, Real.mul_self_sqrt hr.le]
    simp only [h7, mul_left_comm _ r, ← Finset.mul_sum]
    exact integral_const_mul r _
  refine ((h2.const_mul (Real.pi * r)⁻¹).add hc).congr_deriv ?_
  refine (congrArg₂ (fun a b => (Real.pi * r)⁻¹ * (1 / 4 * a - 1 / 2 * b) + c') h3 h4).trans ?_
  field_simp
  ring

end FurtherProofs.MonopoleKnot.DataPath
