/-
Phases of the spinors in the frames to which an isometry carries them.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.Gauge
import Canon.Lemmas.SeibergWitten.VortexSurface.FrameTurns

/-!
# Phases of isometries between two frames

The unit quaternions with which an isometry turns the spinors may be multiplied by any smooth phase.
This changes only the difference of the connections.

## Main result

* `SeibergWitten.VortexSurface.FrameTurn.Carries.phase`
-/

open Complex Manifold MonopoleFloer FurtherProofs.MonopoleKnot Set
open scoped ContDiff Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface.FrameTurn

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e e' : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ}
  {u u' : (y : Y) → TangentSpace (𝓡 3) y} {T : FrameTurn Y}

/-- **Every smooth phase** on the spinors gives another isometry. -/
theorem Carries.phase (hT : T.Carries he u he' u')
    (hu' : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun y => (⟨y, u' y⟩ : TangentBundle (𝓡 3) Y))) (hu0' : ∀ y, u' y ≠ 0) {θ : Y → ℝ}
    (hθ : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ θ) : Carries { T with
      unit := fun y => spinorSMul (direction he' u' y) (exp (θ y * I)) (T.unit y)
      base := (gaugeField he' u' (fun y => exp (θ y * I)) (T.base, 0)).1 } he u he' u' := by
  have hn := contMDiff_direction he' u' hu' hu0'
  have hn1 (y : Y) := direction_sq_add_sq_add_sq he' u' (hu0' y)
  let γ (y : Y) : ℂ := exp (θ y * I)
  have hγ : γ ∈ gaugeGroup Y :=
    ⟨(ofRealCLM.contDiff.mul contDiff_const).cexp.comp_contMDiff hθ,
      fun y => norm_exp_ofReal_mul_I (θ y)⟩
  have h0 : turnField he' u' γ 0 = 0 :=
    Prod.ext rfl (funext fun y => by simp [turnField, spinorSMul])
  refine { hT with
    contMDiff_unit := contMDiff_spinorSMul hn hγ.1 hT.contMDiff_unit
    contMDiff_base := (isSmoothField_gaugeField hn hγ ⟨hT.contMDiff_base, contMDiff_const⟩).1
    norm_unit := fun y => (norm_spinorSMul (hn1 y) (hγ.2 y) _).trans (hT.norm_unit y)
    imQ_direction := fun y => ?_
    dirac_eq := fun {φ} hφ y => ?_ }
  · let N := imQ (direction he' u' y)
    let c : ℍ[ℝ] := ((γ y).re : ℍ[ℝ]) - (γ y).im • N
    have hz : (γ y).re ^ 2 + (γ y).im ^ 2 = 1 := by
      have h := normSq_eq_norm_sq (γ y)
      rw [hγ.2 y, normSq_apply] at h
      linarith
    have h1 : star c * c = 1 := by
      rw [Quaternion.star_mul_self, normSq_scalar_of_unit (hn1 y) hz, Quaternion.coe_one]
    have h2 : N * c = c * N := by
      simp only [c, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, Quaternion.coe_commutes]
    have h3 : N = star c * N * c := by rw [mul_assoc, h2, ← mul_assoc, h1, one_mul]
    refine h3.trans ?_
    rw [show N = _ from hT.imQ_direction y]
    simp only [spinorSMul, star_mul, mul_assoc]
    rfl
  · let ψ (y : Y) : ℍ[ℝ] := T.turn y (φ (T.map y))
    have hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ := by
      have h1 := hφ.comp T.map.contMDiff
      have h2 : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => rotQ (T.matrix y) (φ (T.map y)) := by
        simp only [rotQ_eq_reQL_add_rotImL]
        exact (reQL.contMDiff.comp h1).add (contMDiff_bilin rotImL (contMDiff_pi_space.2 fun i =>
          contMDiff_pi_space.2 fun k => hT.contMDiff_matrix i k) h1)
      exact contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) h2 hT.contMDiff_unit
    have h2 := congrFun (congrArg Prod.snd (gradient_gaugeField_of_equivariant hu0' hn hγ
      (q := fun _ => 0) (x := (T.base, ψ)) ⟨hT.contMDiff_base, hψ⟩ h0.symm)) y
    simp only [MonopoleFloer.gradient, turnField, diracOperator, Pi.zero_apply, Prod.snd_zero,
      add_zero] at h2
    have h3 (y : Y) (p : ℍ[ℝ]) : turnSpinor (T.matrix y)
        (spinorSMul (direction he' u' y) (γ y) (T.unit y)) p =
          spinorSMul (direction he' u' y) (γ y) (T.turn y p) := (mul_assoc _ _ _).symm
    intro φ'
    have h4 : φ' = (gaugeField he' u' γ (T.base, ψ)).2 := funext fun y => h3 y _
    refine Eq.trans ?_ (h3 y _).symm
    rw [h4, ← hT.dirac_eq hφ y]
    exact neg_injective (h2.trans (neg_mul _ _))

end SeibergWitten.VortexSurface.FrameTurn
