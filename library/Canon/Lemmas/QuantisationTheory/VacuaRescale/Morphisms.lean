/-
Identifications with sections rescaled by a power for each connected component.
-/
import Canon.TopologicalTheories.ConformalBlocks.VacuaFunctor
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Connected.TotallyDisconnected

/-!
# Identifications rescaled by the number of components

An identification of the spaces of a modular functor with sections may be multiplied on each
surface by a scalar.  When this scalar is the same on isomorphic surfaces and multiplicative on
disjoint unions, the compatibility with morphisms and with disjoint unions is kept.  Two to the
power of the number of connected components is such a scalar.

## Main results

* `QuantisationTheory.VacuaRescale.isSectionImage_rescale`: rescaling keeps morphisms.
* `QuantisationTheory.VacuaRescale.isSectionProduct_rescale`: rescaling keeps disjoint unions.
-/

noncomputable section

open scoped TensorProduct Manifold
open BordismB CFT FarTopology.ConformalBlocks

namespace QuantisationTheory.VacuaRescale

/-- The connected components of a disjoint sum are those of the two summands. -/
theorem card_connectedComponents_sum {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [Finite (ConnectedComponents X)] [Finite (ConnectedComponents Y)] :
    Nat.card (ConnectedComponents (X ⊕ Y)) =
      Nat.card (ConnectedComponents X) + Nat.card (ConnectedComponents Y) := by
  have hc : Continuous
      (Sum.map (ConnectedComponents.mk : X → _) (ConnectedComponents.mk : Y → _)) :=
    ConnectedComponents.continuous_coe.sumMap ConnectedComponents.continuous_coe
  let F : ConnectedComponents (X ⊕ Y) → ConnectedComponents X ⊕ ConnectedComponents Y :=
    hc.connectedComponentsLift
  let G : ConnectedComponents X ⊕ ConnectedComponents Y → ConnectedComponents (X ⊕ Y) :=
    Sum.elim (continuous_inl.connectedComponentsMap) (continuous_inr.connectedComponentsMap)
  have e : ConnectedComponents (X ⊕ Y) ≃ ConnectedComponents X ⊕ ConnectedComponents Y :=
    { toFun := F
      invFun := G
      left_inv := fun c => by
        obtain ⟨a | b, rfl⟩ := ConnectedComponents.surjective_coe c <;> rfl
      right_inv := fun c => by
        rcases c with c | c <;> obtain ⟨a, rfl⟩ := ConnectedComponents.surjective_coe c <;> rfl }
  rw [Nat.card_congr e, Nat.card_sum]

/-- A closed surface has finitely many connected components. -/
theorem finite_connectedComponents (M : BordismB.ClosedOrientedManifold 2) :
    Finite (ConnectedComponents M.carrier) := by
  have : LocallyConnectedSpace M.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) M.carrier
  exact finite_of_compact_of_discrete

/-- Two to the power of the number of connected components of a marked surface. -/
def componentScalar (S : MarkedSurface) : ℂˣ :=
  Units.mk0 2 two_ne_zero ^ Nat.card (ConnectedComponents S.surface.carrier)

/-- The scalar of a disjoint union is the product of the scalars. -/
theorem componentScalar_union (S T : MarkedSurface) :
    componentScalar (S.union T) = componentScalar S * componentScalar T := by
  have := finite_connectedComponents S.surface
  have := finite_connectedComponents T.surface
  change Units.mk0 (2 : ℂ) two_ne_zero ^
    Nat.card (ConnectedComponents (S.surface.carrier ⊕ T.surface.carrier)) = _
  rw [card_connectedComponents_sum, pow_add]
  rfl

/-- Surfaces related by a diffeomorphism have the same scalar. -/
theorem componentScalar_eq_of_markedDiffeo {S T : MarkedSurface}
    (φ : MarkedSurface.Morphism.MarkedDiffeo S T) : componentScalar S = componentScalar T := by
  refine congrArg (Units.mk0 (2 : ℂ) two_ne_zero ^ ·) (Nat.card_congr
    { toFun := φ.1.toHomeomorph.continuous.connectedComponentsMap
      invFun := φ.1.toHomeomorph.symm.continuous.connectedComponentsMap
      left_inv := fun c => ?_
      right_inv := fun c => ?_ }) <;>
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  · exact congrArg ConnectedComponents.mk (φ.1.toHomeomorph.symm_apply_apply x)
  · exact congrArg ConnectedComponents.mk (φ.1.toHomeomorph.apply_symm_apply x)

variable {N : ℕ} {hN : 2 ≤ N} {K : ℕ}

/-- An identification multiplied on each surface by two for each connected component. -/
def rescale {V : BordismB.ModularFunctor (LevelLabel hN K)} (e : SectionIdentification V) :
    SectionIdentification V :=
  fun X => (e X).trans (LinearEquiv.smulOfUnit (componentScalar X.toMarkedSurface))

/-- The rescaled identification multiplies a section by the scalar of its surface. -/
theorem rescale_apply {V : BordismB.ModularFunctor (LevelLabel hN K)}
    (e : SectionIdentification V) (X : MarkedSurface.Labeled (LevelLabel hN K)) (x : V.obj X) :
    rescale e X x = (componentScalar X.toMarkedSurface : ℂ) • e X x :=
  rfl

/-- The rescaled identification keeps the compatibility with morphisms. -/
theorem isSectionImage_rescale {V : BordismB.ModularFunctor (LevelLabel hN K)}
    {e : SectionIdentification V} (H : IsVacuaIdentification V e)
    (X Y : MarkedSurface.Labeled (LevelLabel hN K)) (f : X ⟶ Y) (x : V.obj X) :
    IsSectionImage f (rescale e X x) (rescale e Y (V.map f x)) := by
  intro φ hφ m c c' hc u u' h1 h2
  have h := H.1 X Y f x φ hφ m c c' hc u u' h1 h2
  rw [rescale_apply, rescale_apply, ← componentScalar_eq_of_markedDiffeo φ]
  simp only [Submodule.coe_smul, Pi.smul_apply, LinearMap.smul_apply, smul_eq_mul] at h ⊢
  rw [h]
  ring

/-- The rescaled identification keeps the compatibility with disjoint unions. -/
theorem isSectionProduct_rescale {V : BordismB.ModularFunctor (LevelLabel hN K)}
    {e : SectionIdentification V} (H : IsVacuaIdentification V e)
    (X Y : MarkedSurface.Labeled (LevelLabel hN K)) (x : V.obj X) (y : V.obj Y) :
    IsSectionProduct (rescale e X x) (rescale e Y y)
      (rescale e (X.sum Y) ((V.unionIso X Y).symm (x ⊗ₜ[ℂ] y))) := by
  intro m₁ m₂ c₁ c₂ c hc u₁ u₂ u h1 h2 h3 h4
  have h := H.2.1 X Y x y m₁ m₂ c₁ c₂ c hc u₁ u₂ u h1 h2 h3 h4
  have hS : componentScalar (X.sum Y).toMarkedSurface =
      componentScalar X.toMarkedSurface * componentScalar Y.toMarkedSurface :=
    componentScalar_union _ _
  rw [rescale_apply, rescale_apply, rescale_apply, hS]
  simp only [Submodule.coe_smul, Pi.smul_apply, LinearMap.smul_apply, smul_eq_mul, Units.val_mul, h]
  ring

end QuantisationTheory.VacuaRescale

end
