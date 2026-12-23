/-
The perturbed Dirac operator at a reducible pair as an operator on smooth spinors.
-/
import Canon.Lemmas.MonopoleFloer.Reducible.Dirac
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slice.Kernel
import Canon.Lemmas.SpectralFlow.RegularScale.Summand

/-!
# The Dirac operator at a reducible pair as an operator

On a closed manifold the perturbed Dirac operator at a reducible pair is an operator on the smooth
spinors with the inner product of `L²`.  It is a summand of the extended Hessian at the pair, so it
has the spectral theory of symmetric elliptic operators.

## Main definition and result

* `MonopoleFloer.reducibleOperator`: the operator.
* `MonopoleFloer.solvableOperator_reducibleOperator`: its spectral theory.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory FurtherProofs.MonopoleKnot
open SeibergWitten (spinorSMul contMDiff_direction)
open FarTopology.InstantonClosed (FrameFields)

noncomputable section

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y} {a : Y → Fin 3 → ℝ}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
  (ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a)

/-- The perturbed Dirac operator at a reducible pair as an operator on the smooth spinors. -/
def reducibleOperator : Module.End ℝ (FrameFields he ℍ[ℝ]) where
  toFun φ := .mk he (reducibleDirac he u q a φ) (contMDiff_reducibleDirac hu hu0 hq ha φ.contMDiff)
  map_add' φ η := FrameFields.ext' (reducibleDirac_add hu hu0 hq ha φ.contMDiff η.contMDiff)
  map_smul' c φ := FrameFields.ext' (reducibleDirac_smul hu hu0 hq ha φ.contMDiff c)

/-- **The perturbed Dirac operator at a reducible pair is solvable.** -/
theorem solvableOperator_reducibleOperator :
    SpectralFlow.SolvableOperator (reducibleOperator hu hu0 hq ha) := by
  have hn := contMDiff_direction he u hu hu0
  have hx : IsSmoothField ((a, 0) : Field Y) := ⟨ha, contMDiff_const⟩
  let i : FrameFields he ℍ[ℝ] →ₗ[ℝ] FrameFields he SpinorPair :=
    { toFun := fun φ => .mk he (extendedSection (0, (0, φ)))
        (contMDiff_extendedSection ⟨contMDiff_const, contMDiff_const, φ.contMDiff⟩)
      map_add' := fun φ η => FrameFields.ext' (by
        simp only [FrameFields.coe_mk, FrameFields.coe_add, ← map_add, Prod.mk_add_mk, add_zero])
      map_smul' := fun c φ => FrameFields.ext' (by
        simp only [FrameFields.coe_mk, FrameFields.coe_smul, ← map_smul, Prod.smul_mk, smul_zero,
          RingHom.id_apply]) }
  let p : FrameFields he SpinorPair →ₗ[ℝ] FrameFields he ℍ[ℝ] :=
    { toFun := fun v => .mk he (extendedSection.symm v).2.2 (isSmoothExtended_symm v.contMDiff).2.2
      map_add' := fun v w => rfl
      map_smul' := fun c v => rfl }
  have hp (v : FrameFields he SpinorPair) (φ : FrameFields he ℍ[ℝ]) : ⟪p v, φ⟫ = ⟪v, i φ⟫ := by
    rw [FrameFields.inner_def, FrameFields.inner_def]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    have h1 := inner_extendedSection (extendedSection.symm ⇑v) (0, (0, φ)) y
    rw [LinearEquiv.apply_symm_apply] at h1
    have h2 : ⟪v y, extendedSection (0, (0, ⇑φ)) y⟫ = ⟪(extendedSection.symm ⇑v).2.2 y, φ y⟫ :=
      h1.trans (by simp)
    exact h2.symm
  have hpi (φ : FrameFields he ℍ[ℝ]) : p (i φ) = φ := rfl
  refine (solvableOperator_sliceOperator hq.smooth hx hq hu hu0 hn).of_isometry
    ⟨i, fun φ => ?_⟩ p hp fun φ => FrameFields.ext' ?_
  · rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, ← hp, hpi]
  · refine (coe_sliceOperator hn hq.smooth hx (i φ)).trans (congrArg extendedSection ?_)
    rw [show extendedSection.symm ⇑(i φ) = (0, (0, ⇑φ)) from extendedSection.symm_apply_apply _]
    refine Prod.ext (funext fun y => ?_) ?_
    · simp [pairHessian, orbitAdjoint, spinorSMul, FrameHodge.frameDeriv_constant]
    · exact (congrArg₂ (· + ·) (fieldDerivative_reducible_spinor hu hu0 hq ha φ.contMDiff)
        orbitDirection_zero).trans (add_zero _)

end MonopoleFloer
