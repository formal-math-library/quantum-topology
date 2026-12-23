/-
The left boundary twist in a marking by the free group.
-/
import Canon.Lemmas.StableMappingClass.BoundaryTwist.Existence
import Canon.Lemmas.StableMappingClass.BoundaryTwist.OneCircle

/-!
# The boundary twist in the model

A surface with one boundary circle has a left boundary twist.  In a marking in which that circle
is the relator, it is the conjugation by the relator or by its inverse.

## Main results

* `StableMappingClass.exists_isLeftBoundaryTwist_of_isOfType`: the twist exists.
* `StableMappingClass.exists_markedAction_leftTwist`: its action in a marking.
-/

open Set Function Surface
open scoped Manifold ContDiff

namespace StableMappingClass

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {g : ℕ}

/-- A surface with one boundary circle has a left boundary twist. -/
theorem exists_isLeftBoundaryTwist_of_isOfType (o : Manifold.Orientation (𝓡∂ 2) S)
    (hS : IsOfType S g 1 0) : ∃ t : Mod o (∅ : Set S), IsLeftBoundaryTwist o t := by
  have := hS.t2Space
  have := hS.compactSpace
  exact exists_isLeftBoundaryTwist o (isPathConnected_boundary_model_of_isOfType hS).isConnected

/-- In a marking in which the boundary circle is the relator the left boundary twist is the
conjugation by the relator or by its inverse. -/
theorem exists_markedAction_leftTwist {o : Manifold.Orientation (𝓡∂ 2) S}
    (hS : IsOfType S g 1 0) {c : C(Circle, S)} (hci : Injective c)
    (hcr : range c = (𝓡∂ 2).boundary S) (hx : c 1 ∈ (𝓡∂ 2).boundary S)
    (μ : FundamentalGroup S (c 1) ≃* FreeGroup (Fin g ⊕ Fin g))
    (hμ : μ (FundamentalGroup.circleClass c) = surfaceRelator g)
    {t : Mod o (∅ : Set S)} (ht : IsLeftBoundaryTwist o t) :
    ∃ ε : ℤˣ, markedAction hx μ t = MulAut.conj (surfaceRelator g ^ (ε : ℤ)) := by
  have := hS.t2Space
  obtain ⟨b, hb, hbx, -, -, hbr, hact⟩ := exists_boundaryAction_eq_conj
    (isPathConnected_boundary_model_of_isOfType hS).isConnected.isPreconnected ht hx
  obtain ⟨ε, hε⟩ := bottomClass_eq_circleClass_zpow hb hci hbx (hbr.trans hcr.symm)
  refine ⟨ε, MulEquiv.ext fun w => ?_⟩
  change μ (boundaryAction hx t (μ.symm w)) = _
  rw [hact, hε, MulAut.conj_apply, map_mul, map_mul, map_inv, map_zpow, hμ,
    MulEquiv.apply_symm_apply, MulAut.conj_apply]

end StableMappingClass
