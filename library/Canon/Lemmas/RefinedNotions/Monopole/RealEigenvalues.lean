/-
The eigenvalues of the derivative of the vector field on the blow-up at its critical points.
-/
import Canon.Lemmas.MonopoleFloer.Reducible.Nondegenerate
import Canon.Lemmas.MonopoleFloer.Reducible.Operator
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.FlowLines
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.ImaginaryEigenvalue

/-!
# The eigenvalues at a critical point on the blow-up

The eigenvalues of the derivative of the gradient at a stationary pair are, apart from zero, those
of the extended Hessian.  At a critical point on the blow-up the derivative of the vector field has
the eigenvalues of the pair below, and on the boundary also their differences with the rate.  So a
bounded interval contains finitely many.

## Main result

* `RefinedNotions.Monopole.finite_eigenvalues`: the eigenvalues are discrete.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot
open SeibergWitten (contMDiff_direction)
open FarTopology.InstantonClosed (FrameFields)

noncomputable section

namespace RefinedNotions.Monopole

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
  {x : MonopoleFloer.Field Y} {c : BlownUp Y}

include hu hu0 hq

/-- Eigenvectors of the derivative of the gradient are orthogonal to the gauge orbit, if their
eigenvalue is not zero. -/
private theorem orbitAdjoint_eq_zero (hx : IsStationary he u q x) {p : MonopoleFloer.Field Y}
    (hp : IsSmoothField p) {m : ℝ} (hm : m ≠ 0)
    (h : fieldDerivative (gradient he u q) ![p] x = m • p) : orbitAdjoint he u x p = 0 := by
  have hn := contMDiff_direction he u hu hu0
  have hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (orbitAdjoint he u x p) :=
    (isSmoothExtended_pairHessian hn hq.smooth hx.smooth (w := (0, p)) ⟨contMDiff_const, hp⟩).1
  have h1 := hx.fieldInner_fieldDerivative_orbitDirection hu hu0 hq hp hf
  rw [h, fieldInner_smul_left, fieldInner_comm, fieldInner_orbitDirection hn hx.smooth hp hf] at h1
  have h2 := eq_zero_of_fieldInner_self he (x := (0, fun y => orbitAdjoint he u x p y • (1 : ℍ[ℝ])))
    ⟨contMDiff_const, hf.smul contMDiff_const⟩ (by
      refine Eq.trans ?_ ((mul_eq_zero.1 h1).resolve_left hm)
      simp [fieldInner, sq])
  funext y
  simpa using congrFun (congrArg Prod.snd h2) y

/-- The eigenvalues of the derivative of the gradient at a stationary pair are discrete. -/
private theorem finite_eigenvalues_pair (hx : IsStationary he u q x) (a b : ℝ) :
    {m ∈ Icc a b | ∃ p, IsSmoothField p ∧ p ≠ 0 ∧
      fieldDerivative (gradient he u q) ![p] x = m • p}.Finite := by
  have hn := contMDiff_direction he u hu hu0
  have := (solvableOperator_sliceOperator hq.smooth hx.smooth hq hu hu0
    hn).toRegularOperator.finiteDimensional_spectralSubspace a b
  refine ((SpectralFlow.finite_setOf_eigenspace_ne_bot
    ((sliceOperator hn hq.smooth hx.smooth).toPMap ⊤) (Icc a b)).insert 0).subset ?_
  rintro m ⟨hm, p, hp, hp0, h⟩
  refine or_iff_not_imp_left.2 fun hm0 => ⟨hm, (Submodule.ne_bot_iff _).2
    ⟨.mk he (extendedSection (0, p)) (contMDiff_extendedSection ⟨contMDiff_const, hp⟩),
      SpectralFlow.mem_eigenspace_toPMap_iff.2 (FrameFields.ext' ?_), fun h2 => hp0 ?_⟩⟩
  · refine (coe_sliceOperator hn hq.smooth hx.smooth _).trans ?_
    rw [FrameFields.coe_mk, FrameFields.coe_smul, FrameFields.coe_mk, LinearEquiv.symm_apply_apply,
      ← map_smul, pairHessian, orbitAdjoint_eq_zero hu hu0 hq hx hp hm0 h, h, orbitDirection_zero,
      add_zero]
    exact congrArg extendedSection (Prod.ext (smul_zero m).symm rfl)
  · exact congrArg Prod.snd ((map_eq_zero_iff _ extendedSection.injective).1
      (congrArg DFunLike.coe h2))

/-- **The eigenvalues are discrete**: a bounded interval contains finitely many eigenvalues of the
derivative of the vector field at a critical point. -/
theorem finite_eigenvalues (hc : IsCriticalPoint he u q c) (a b : ℝ) :
    {m ∈ Icc a b | ∃ v, IsTangent e c v ∧ v ≠ 0 ∧ hessian he u q c v = m • v}.Finite := by
  have hn := contMDiff_direction he u hu hu0
  have hF := finite_eigenvalues_pair hu hu0 hq (isStationary_blowDown hu hu0 hq hc)
  by_cases hr : c.radius = 0
  · obtain ⟨A, r, φ⟩ := c
    obtain rfl : r = 0 := hr
    have hA : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ A := hc.1.1.1
    have h0 : BlownUp.blowDown ⟨A, 0, φ⟩ = (A, 0) := Prod.ext rfl (zero_smul ℝ φ)
    have hK := hc.reducibleDirac_eq
    rw [h0] at hF
    set Λ := rate he u q ⟨A, 0, φ⟩ with hΛ
    refine (((hF a b).union ((hF (a + Λ) (b + Λ)).preimage
      (add_left_injective Λ).injOn)).insert Λ).subset ?_
    rintro m ⟨hm, ⟨B, t, η⟩, ⟨⟨hB, hη⟩, h1⟩, hv, h⟩
    rw [hessian_reducible hu hu0 hq hA hB hc.1.1.2 hη hK h1, ← hΛ] at h
    by_cases hB0 : B = 0
    · subst hB0
      by_cases ht : t = 0
      · subst ht
        refine Or.inr (Or.inr ⟨⟨by simpa using hm.1, by simpa using hm.2⟩, (0, η),
          ⟨contMDiff_const, hη⟩, fun h2 => hv ?_, ?_⟩)
        · exact congrArg (fun x : MonopoleFloer.Field Y => ((0, 0, x.2) : Tangent Y)) h2
        · rw [fieldDerivative_reducible_spinor hu hu0 hq hA hη]
          refine Prod.ext (smul_zero _).symm (funext fun y => ?_)
          simpa [diracVariation, sub_eq_iff_eq_add, add_smul] using
            congrFun (congrArg (fun v : Tangent Y => v.2.2) h) y
      · exact Or.inl (mul_right_cancel₀ ht (congrArg (fun v : Tangent Y => v.2.1) h)).symm
    · refine Or.inr (Or.inl ⟨hm, (B, 0), ⟨hB, contMDiff_const⟩,
        fun h2 => hB0 (congrArg Prod.fst h2),
        (fieldDerivative_reducible hu hu0 hq hA (φ := 0) hB contMDiff_const).trans
          (Prod.ext (congrArg (fun v : Tangent Y => v.1) h) ?_)⟩)
      simpa using reducibleDirac_smul hu hu0 hq hA (φ := 0) contMDiff_const 0
  · refine (hF a b).subset fun m ⟨hm, v, hv, hv0, h⟩ => ⟨hm, pushTangent c v,
      isSmoothField_pushTangent hc.1.1 hv.1, fun h1 => hv0 ?_, ?_⟩
    · rw [← liftTangent_pushTangent he hc.1 hr hv.1.2.continuous hv.2, h1]
      simp [liftTangent]
    · rw [← pushTangent_hessian hn hq.smooth hc.1.1 hr hv.1, hc.2, h]
      exact Prod.ext (by simp [pushTangent]) (by simp [pushTangent, smul_smul, mul_comm m])

end RefinedNotions.Monopole
