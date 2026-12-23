/-
The operator of the master equation under a smooth change of the propagator.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.Variation.FaceGerm

/-!
# The master operator does not see admissible smooth changes of the propagator

A smooth form on pairs that vanishes with the first point on `∂₁M` and with the second on `∂₂M`
is negligible at the boundary: adding it to a propagator changes neither a term of the perturbative
boundary operator nor the operator of the master equation.

## Main results

* `QuantisationTheory.BVBFV.isNegligibleAt_of_boundaryConditions`
* `QuantisationTheory.BVBFV.masterOperator_withEta_of_negligible`
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3
-- the fields of insertions agree for two propagators only by unfolding their matchers
set_option smartUnfolding false

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV

variable {n : ℕ} {P : PolarisedManifold n}

/-- **A smooth form meeting both boundary conditions is negligible** at every boundary point. -/
theorem isNegligibleAt_of_boundaryConditions {γ : P.PairForm n}
    (hγ : Manifold.IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) γ)
    (hA : ∀ z ∈ P.aPart, ∀ y : P.M, ∀ (u : Fin n → TangentSpace (𝓡 n) z)
      (w : Fin n → TangentSpace (𝓡∂ (n + 1)) y),
      γ (P.incl z, y) (fun i => (mfderiv (𝓡 n) (𝓡∂ (n + 1)) P.incl z (u i), w i)) = 0)
    (hB : ∀ z ∈ P.bPart, ∀ x : P.M, ∀ (u : Fin n → TangentSpace (𝓡 n) z)
      (w : Fin n → TangentSpace (𝓡∂ (n + 1)) x),
      γ (x, P.incl z) (fun i => (w i, mfderiv (𝓡 n) (𝓡∂ (n + 1)) P.incl z (u i))) = 0)
    (y : P.N) : IsNegligibleAt y γ := by
  refine isNegligibleAt_of_isSmoothForm hγ (ContinuousAlternatingMap.ext fun v => ?_)
  by_cases hy : y ∈ P.aPart
  · exact hA y hy (P.incl y) v fun i => inclDeriv P y (v i)
  · exact hB y hy (P.incl y) v fun i => inclDeriv P y (v i)

variable {ι : Type} {V : Interaction n P.M ι} {G : GaugeData n P.M P.N} {η η' : P.PairForm n}
  (hincl : G.incl = P.incl) (hη : IsSmoothOnTwoPoints P η) (hη' : IsSmoothOnTwoPoints P η')
  (hδ : ∀ y, IsNegligibleAt y (η' - η)) (oN : Manifold.Orientation (𝓡 n) P.N)

include hincl hη hη' hδ

/-- The terms of the perturbative boundary operator agree. -/
theorem collapseTerm_withEta_of_negligible (k' : ℕ) (F : List (G.variables ι).Point → StateRing)
    (l : List (G.variables ι).Point) :
    collapseTerm V { G with eta := η' } oN k' F l =
      collapseTerm V { G with eta := η } oN k' F l := by
  classical
  unfold collapseTerm
  refine Finset.sum_congr rfl fun inA _ => Finset.sum_congr rfl fun A hA =>
    Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun Pj hP => ?_
  have hS : ∀ x ∈ ((List.finRange l.length).filter fun a => a ∈ A).map l.get,
      ∃ J, CompositeIndex.block? x.1 = some (inA, J) := fun x hx => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    exact ((@Finset.mem_filter _ _ (_) _ _).1 hA).2 a (of_decide_eq_true (List.mem_filter.1 ha).2)
  have hj : IsJoining V G τ (((List.finRange l.length).filter fun a => a ∈ A).map l.get) Pj :=
    ((@Finset.mem_filter _ _ (_) _ _).1 hP).2.1
  exact congrArg (fun σ => _ * collapsedValue G oN inA _ _ σ F _)
    (boundaryFaceForm_congr_of_negligible hincl hS hj hη hη' (fun y _ => hδ y) oN)

/-- **The operator of the master equation does not see a negligible change.** -/
theorem masterOperator_withEta_of_negligible [Fintype ι]
    (F : List (G.variables ι).Point → StateRing) :
    masterOperator V { G with eta := η' } oN F = masterOperator V { G with eta := η } oN F := by
  refine congrArg₂ (· + ·) rfl (funext fun l => ?_)
  show boundaryDeRhamOperator { G with eta := η' } F l +
      perturbativeBoundaryOperator V { G with eta := η' } oN F l =
    boundaryDeRhamOperator { G with eta := η } F l +
      perturbativeBoundaryOperator V { G with eta := η } oN F l
  refine congrArg₂ (· + ·) ?_ ?_
  · have h0 : ∀ (l pre : List (G.variables ι).Point),
        boundaryDeRhamAux { G with eta := η' } F pre l =
          boundaryDeRhamAux { G with eta := η } F pre l := fun l => by
      induction l with
      | nil => exact fun _ => rfl
      | cons x l ih => exact fun pre => congrArg₂ (· + ·) rfl (ih _)
    exact congrArg (_ * ·) (h0 l [])
  · unfold perturbativeBoundaryOperator
    exact congrArg PowerSeries.mk (funext fun K => Finset.sum_congr rfl fun k' _ =>
      congrArg _ (collapseTerm_withEta_of_negligible hincl hη hη' hδ oN k' F l))

end QuantisationTheory.BVBFV
