/-
The spaces along the derivative of a form with the conditions on the parts.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.SpaceDifference.Existence

/-!
# The segment along `d λ`

For a form `λ` smooth at pairs of distinct points with the conditions on the parts, adding
`t · dλ` to the propagator of a space of residual fields gives a space with the same
representatives: `dλ` is closed and has no integral over small spheres.

## Main definitions

* `QuantisationTheory.BVBFV.primitiveShift`: the space.

This file contains auxiliary definitions only.
-/

open Set Filter
open scoped Manifold ContDiff Topology
open Manifold Manifold.LocalCohomology FieldTheoryResults.BV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV AcyclicPair

variable {m : ℕ} {P : PolarisedManifold (m + 1)}

/-- The conditions on the parts at tangent vectors of the boundary. -/
theorem conditions_of_isAdmissible {η : P.PairForm (m + 1)} (h : IsAdmissible P univ η) :
    (∀ z ∈ P.aPart, ∀ y : P.M, P.incl z ≠ y → ∀ (u : Fin (m + 1) → TangentSpace (𝓡 (m + 1)) z)
      (w : Fin (m + 1) → TangentSpace (𝓡∂ (m + 1 + 1)) y), η (P.incl z, y)
        (fun i => (mfderiv (𝓡 (m + 1)) (𝓡∂ (m + 1 + 1)) P.incl z (u i), w i)) = 0) ∧
    ∀ z ∈ P.bPart, ∀ x : P.M, x ≠ P.incl z → ∀ (u : Fin (m + 1) → TangentSpace (𝓡 (m + 1)) z)
      (w : Fin (m + 1) → TangentSpace (𝓡∂ (m + 1 + 1)) x), η (x, P.incl z)
        (fun i => (w i, mfderiv (𝓡 (m + 1)) (𝓡∂ (m + 1 + 1)) P.incl z (u i))) = 0 := by
  have hb := fun z => Manifold.mfderiv_apply_zero_eq_zero
    (P.smooth_incl.mdifferentiableAt (x := z) (by simp)) BoundarylessManifold.isInteriorPoint
    (isBoundaryPoint_incl P z)
  exact ⟨fun z hz y hne u w => (vanishesOnParts_iff.1 h.vanishes).1 z hz y hne (mem_univ _) _
      fun i => hb z (u i),
    fun z hz x hne u w => (vanishesOnParts_iff.1 h.vanishes).2 z hz x hne (mem_univ _) _
      fun i => hb z (u i)⟩

variable (W : ResidualSpace P) {lam : P.PairForm m}

/-- `dλ` with a factor keeps the conditions. -/
theorem isAdmissible_smul_extDeriv (hlam : IsSmoothOnTwoPoints P lam)
    (hparts : VanishesOnParts P univ lam) (t : ℝ) : IsAdmissible P univ
    (t • Manifold.extDeriv ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) lam) :=
  have h : IsAdmissible P univ lam := ⟨isSmoothOnTwoPointsIn_univ_iff.2 hlam, hparts⟩
  ⟨(h.extDeriv isOpen_univ).smooth.smul t, (h.extDeriv isOpen_univ).vanishes.smul t⟩

/-- **The space with `t · dλ` added to the propagator.** -/
@[reducible]
def primitiveShift (hlam : IsSmoothOnTwoPoints P lam) (hparts : VanishesOnParts P univ lam)
    (t : ℝ) : ResidualSpace P :=
  { W with
    propagator := W.propagator +
      t • Manifold.extDeriv ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) lam
    smooth_propagator := isSmoothOnTwoPointsIn_univ_iff.1
      ((isAdmissible_propagator W).add (isAdmissible_smul_extDeriv hlam hparts t)).smooth
    propagator_aPart := (conditions_of_isAdmissible
      ((isAdmissible_propagator W).add (isAdmissible_smul_extDeriv hlam hparts t))).1
    propagator_bPart := (conditions_of_isAdmissible
      ((isAdmissible_propagator W).add (isAdmissible_smul_extDeriv hlam hparts t))).2
    extDeriv_propagator := fun x hx w => by
      have hlam' := isSmoothOnTwoPointsIn_univ_iff.2 hlam
      have hz : x ∈ (univ : Set (P.M × P.M)) ∩ {z | z.1 ≠ z.2} := ⟨mem_univ x, hx⟩
      have hU : IsOpen ((univ : Set (P.M × P.M)) ∩ {z | z.1 ≠ z.2}) :=
        isOpen_inter_offDiagonal isOpen_univ
      refine (DFunLike.congr_fun
        (((isAdmissible_propagator W).smooth.1.extDeriv_add
            ((hlam'.extDeriv isOpen_univ).1.smul t) hz).trans
          (congrArg (_ + ·) ((congrFun (Manifold.extDeriv_smul t _) x).trans
            ((congrArg (t • ·) (extDeriv_extDeriv_apply hU hlam'.1 hz)).trans
              (smul_zero t))))) w).trans ?_
      exact (add_zero _).trans (W.extDeriv_propagator x hx w)
    propagator_sphere := fun y hy => by
      refine (W.propagator_sphere y hy).congr' ?_
      filter_upwards [eventually_contMDiff_spherePair hy] with s hs
      have hS : ∀ {q : ℕ} {θ : P.PairForm q}, IsSmoothOnTwoPoints P θ →
          IsSmoothForm (𝓡 (m + 1)) (Manifold.pullback (𝓡 (m + 1))
            ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) (spherePair P y s) θ) := fun hθ =>
        Manifold.isSmoothForm_of_forall_contDiffWithinAt fun v =>
          Manifold.contDiffWithinAt_formInChart_pullback (Eventually.of_forall fun v' => hs.1 v')
            (hθ.contDiffWithinAt _ (hs.2 v))
      have hd := hS (isSmoothOnTwoPointsIn_univ_iff.1
        ((isSmoothOnTwoPointsIn_univ_iff.2 hlam).extDeriv isOpen_univ))
      refine congrArg (chartSign P y * ·) ?_
      rw [Manifold.pullback_add, Manifold.pullback_smul]
      refine Eq.trans ?_ (Manifold.integral_add_of_continuousInCharts (I := 𝓡 (m + 1))
          (Manifold.sphereOrientation (m + 1)) (hS W.smooth_propagator).continuousInCharts
          (hd.const_smul t).continuousInCharts finrank_euclideanSpace_fin.symm).symm
      refine Eq.trans ?_ (congrArg (_ + ·)
        (integral_smul_form _ t _ finrank_euclideanSpace_fin.symm).symm)
      have hcomm : Manifold.pullback (𝓡 (m + 1)) ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1)))
          (spherePair P y s) (Manifold.extDeriv ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) lam) =
          Manifold.extDeriv (𝓡 (m + 1)) (Manifold.pullback (𝓡 (m + 1))
            ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) (spherePair P y s) lam) :=
        funext fun v => (extDeriv_pullback_apply (Eventually.of_forall fun v' => hs.1 v')
          ((hlam.contDiffWithinAt _ (hs.2 v)).differentiableWithinAt (by simp))).symm
      rw [hcomm, integral_extDeriv_eq_zero _ finrank_euclideanSpace_fin.symm (hS hlam),
        mul_zero, add_zero] }

end QuantisationTheory.BVBFV
