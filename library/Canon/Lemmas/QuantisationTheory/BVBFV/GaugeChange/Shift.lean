/-
A space of residual fields with a closed smooth form added to its propagator.
-/
import Canon.FieldTheoryResults.BVBFV.ResidualSpace
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.SmoothPairForm
import Canon.Lemmas.Manifold.DifferentialForm.LocalSmooth

/-!
# Shifts of the propagator by closed smooth forms

A smooth closed form on pairs meeting the boundary conditions of a propagator may be added to the
propagator of a space of residual fields: the representatives and the differential are kept.

## Main definitions

* `QuantisationTheory.BVBFV.shiftPropagator`: the space with the form added.

This file contains lemmas and auxiliary definitions only.
-/

open Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

variable {n : ℕ} {P : PolarisedManifold n}

/-- **The space with the propagator shifted** by a smooth closed form that vanishes with the first
point on `∂₁M` and with the second on `∂₂M`. -/
@[reducible]
def shiftPropagator (W : ResidualSpace P) (γ : P.PairForm n)
    (hγ : Manifold.IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) γ)
    (hclosed : Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) γ = 0)
    (hA : ∀ z ∈ P.aPart, ∀ y : P.M, ∀ (u : Fin n → TangentSpace (𝓡 n) z)
      (w : Fin n → TangentSpace (𝓡∂ (n + 1)) y),
      γ (P.incl z, y) (fun i => (mfderiv (𝓡 n) (𝓡∂ (n + 1)) P.incl z (u i), w i)) = 0)
    (hB : ∀ z ∈ P.bPart, ∀ x : P.M, ∀ (u : Fin n → TangentSpace (𝓡 n) z)
      (w : Fin n → TangentSpace (𝓡∂ (n + 1)) x),
      γ (x, P.incl z) (fun i => (w i, mfderiv (𝓡 n) (𝓡∂ (n + 1)) P.incl z (u i))) = 0) :
    ResidualSpace P :=
  { W with
    propagator := W.propagator + γ
    smooth_propagator := by
      have h := W.smooth_propagator.sub (isSmoothOnTwoPoints_of_isSmoothForm hγ.neg)
      rwa [sub_neg_eq_add] at h
    propagator_aPart := fun z hz y hne u w => by
      exact (congrArg₂ (· + ·) (W.propagator_aPart z hz y hne u w) (hA z hz y u w)).trans
        (add_zero _)
    propagator_bPart := fun z hz x hne u w => by
      exact (congrArg₂ (· + ·) (W.propagator_bPart z hz x hne u w) (hB z hz x u w)).trans
        (add_zero _)
    extDeriv_propagator := fun x hx w => by
      rw [Manifold.extDeriv_add_apply
          ((W.smooth_propagator.contDiffWithinAt x hx).differentiableWithinAt (by simp))
          (((isSmoothOnTwoPoints_of_isSmoothForm hγ).contDiffWithinAt x hx).differentiableWithinAt
            (by simp)),
        hclosed, Pi.zero_apply, add_zero]
      exact W.extDeriv_propagator x hx w
    propagator_sphere := fun y hy => by
      have h := tendsto_integral_spherePair_sub W.smooth_propagator hγ.neg hy
        (W.propagator_sphere y hy)
      rwa [sub_neg_eq_add] at h }

end QuantisationTheory.BVBFV
