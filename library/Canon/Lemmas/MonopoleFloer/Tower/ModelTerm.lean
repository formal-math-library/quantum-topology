/-
The symmetric model of the extended Hessian over a flat connection.
-/
import Canon.Lemmas.FurtherTheory.MonopoleFloer.PathTerms
import Canon.Lemmas.MonopoleFloer.Tower.ExtendedHessian

/-!
# The symmetric model of the extended Hessian

The extended Hessian over a flat connection, without the terms that mix forms and spinors, is a
symmetric operator on the smooth sections.

## Main results

* `MonopoleFloer.HasOneZero.pairHessian_eq`: the extended Hessian of pairs.
* `MonopoleFloer.HasOneZero.exists_modelHessian_eq`: the model.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory
open SeibergWitten (direction spinorSMul contMDiff_direction)
open Manifold.FrameHodge (codifferential)
open FurtherProofs FurtherProofs.MonopoleKnot
open FarTopology.InstantonClosed (FrameFields)
open SpectralFlow (SolvableOperator)

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y} {a : Y → Fin 3 → ℝ}
  (h : HasOneZero he u q a)

include h

/-- **The extended Hessian of pairs** at the reducible pair over the flat connection. -/
theorem HasOneZero.pairHessian_eq {x : Extended Y} (hx : IsSmoothExtended x) :
    pairHessian he u q (a, 0) x =
      (fun y => -(1 / 2) * codifferential he (fun i z => x.2.1 z i) y,
        (fun y k => frameCurl he (fun i z => x.2.1 z i) k y - 2 * frameDeriv e k x.1 y,
          reducibleDirac he u q a x.2.2)) := by
  obtain ⟨ξ, b, Φ⟩ := x
  have h1 := fieldDerivative_reducible h.contMDiff_field h.field_ne_zero h.isTame h.contMDiff
    hx.2.1 hx.2.2
  rw [h.fst_fieldDerivative_gradient hx.2.1] at h1
  refine Prod.ext (funext fun y => ?_) (Prod.ext (funext fun y => funext fun k => ?_)
    (funext fun y => ?_))
  · simp only [pairHessian, orbitAdjoint, codifferential, Pi.zero_apply, spinorSMul, zero_mul,
      inner_zero_left]
    ring
  · simp only [pairHessian, h1, orbitDirection, Prod.fst_add, Pi.add_apply]
    ring
  · simp [pairHessian, h1, orbitDirection, spinorSMul]

/-- **The symmetric model** is the free operator up to a symmetric term of order zero. -/
theorem HasOneZero.exists_modelHessian_eq {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)}
    (hT : SolvableOperator (freeOperator hn)) {ψ : Y → ℍ[ℝ]}
    (hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ) (μ ν : ℝ) :
    ∃ Q ∈ adjointableTerms hT, Q.IsSymmetric ∧ ∀ v : FrameFields he SpinorPair, extendedSection
      (modelHessian he u q a ψ μ ν (extendedSection.symm ⇑v)) = ⇑(Q v - freeOperator hn v) := by
  obtain ⟨o, e, rfl⟩ := PropertyP.exists_orientedFrame he
  have hu := h.contMDiff_field
  have hu0 := h.field_ne_zero
  have hx : IsSmoothField ((a, 0) : Field Y) := ⟨h.contMDiff, contMDiff_const⟩
  have hI : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y =>
      spinorSMul (direction e.isFrame u y) Complex.I (ψ y) :=
    contMDiff_spinorSMul hn (g := fun _ => Complex.I) contMDiff_const hψ
  have hc : IsSmoothExtended ((fun _ => 1, 0, 0) : Extended Y) :=
    ⟨contMDiff_const, contMDiff_const, contMDiff_const⟩
  have h1 := isJetScale_freeOperator hu hu0 hn hT
  obtain ⟨L, hL⟩ := exists_isGradientOf_gradient (he := e.isFrame) hu hu0 h.isTame
  set S := fieldMul e (contMDiff_const (c := sectionSpinor)) with hS
  have hr (f : FrameFields e.isFrame SpinorPair) : ((innerₛₗ ℝ f).smulRight f).IsSymmetric :=
    fun v w => by simp [real_inner_smul_right, real_inner_comm, mul_comm]
  have hSs : S.IsSymmetric := fun v w => by
    rw [FrameFields.inner_def, FrameFields.inner_def]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp [hS, fieldMul_apply, sectionSpinor, WithLp.prod_inner_apply]
  refine ⟨sliceOperator hn h.isTame.isSmoothMap hx + freeOperator hn - μ • S +
    ν • ((innerₛₗ ℝ (spinorField e hψ)).smulRight (spinorField e hψ) +
      (innerₛₗ ℝ (spinorField e hI)).smulRight (spinorField e hI)) -
        (innerₛₗ ℝ (tripleField e hc)).smulRight (tripleField e hc), ?_, ?_, fun v => ?_⟩
  · exact sub_mem (add_mem (sub_mem
      (sliceOperator_add_mem_adjointableTerms hu hu0 hn h.isTame hT hx)
      ((adjointableTerms hT).smul_mem (fieldMul_mem_adjointableTerms h1 contMDiff_const) μ))
        ((adjointableTerms hT).smul_mem (add_mem (smulRight_mem_adjointableTerms _ _)
          (smulRight_mem_adjointableTerms _ _)) ν)) (smulRight_mem_adjointableTerms _ _)
  · exact (((((isSymmetric_sliceOperator hn h.isTame.isSmoothMap hx hL).add hT.isSymmetric).sub
      (hSs.smul (by simp))).add (((hr _).add (hr _)).smul (by simp))).sub (hr _))
  · set w := extendedSection.symm ⇑v with hw
    have hws : IsSmoothExtended w := isSmoothExtended_symm v.contMDiff
    have h2 : ⟪tripleField e hc, v⟫ = ∫ y, w.1 y ∂frameVolume e.toFun := by
      rw [FrameFields.inner_def]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      have h3 := inner_extendedSection (fun _ => 1, 0, 0) w y
      rw [hw, LinearEquiv.apply_symm_apply] at h3
      exact h3.trans (by simp [hw])
    have h3 : modelHessian e.isFrame u q a ψ μ ν w = pairHessian e.isFrame u q (a, 0) w -
        μ • ((0, 0, w.2.2) : Extended Y) + ν • (⟪spinorField e hψ, v⟫ • ((0, 0, ψ) : Extended Y) +
          ⟪spinorField e hI, v⟫ • ((0, 0, fun y => spinorSMul (direction e.isFrame u y) Complex.I
            (ψ y)) : Extended Y)) - ⟪tripleField e hc, v⟫ • ((fun _ => 1, 0, 0) : Extended Y) := by
      have h4 {φ : Y → ℍ[ℝ]} (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ) : ⟪spinorField e hφ, v⟫ =
          ∫ y, ⟪φ y, w.2.2 y⟫ ∂frameVolume e.toFun := inner_tripleField _ v
      rw [h.pairHessian_eq hws, h2, h4, h4]
      refine Prod.ext (funext fun y => ?_) (Prod.ext (funext fun y => funext fun k => ?_)
        (funext fun y => ?_)) <;> simp [modelHessian, smul_smul]
    have h5 : extendedSection ((0, 0, w.2.2) : Extended Y) = ⇑(S v) := funext fun y => by
      rw [hS, fieldMul_apply, ← congrFun (extendedSection.apply_symm_apply ⇑v) y]
      have h6 : SeibergWitten.imQ 0 = 0 := by simpa using SeibergWitten.imQ_smul 0 0
      exact congrArg (fun p => WithLp.toLp 2 (p, w.2.2 y)) (by simp [h6])
    rw [h3, map_sub, map_add, map_sub, map_smul, map_smul, map_add, map_smul, map_smul, map_smul,
      h5]
    refine (congrArg DFunLike.coe (?_ : sliceOperator hn h.isTame.isSmoothMap hx v - μ • S v +
      ν • (⟪spinorField e hψ, v⟫ • spinorField e hψ + ⟪spinorField e hI, v⟫ • spinorField e hI) -
        ⟪tripleField e hc, v⟫ • tripleField e hc = _))
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.smulRight_apply, innerₛₗ_apply_apply]
    abel

end MonopoleFloer
