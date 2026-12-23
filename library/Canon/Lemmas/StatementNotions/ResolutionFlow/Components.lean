/-
The category of the components of the spaces of morphisms of a topological category.
-/
import Mathlib.CategoryTheory.Quotient
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Constructions.SumProd

/-!
# The components of the spaces of morphisms

The connected components of the spaces of morphisms of a topological category are the morphisms of a
category with the same objects, the quotient by the relation `StatementNotions.ResolutionFlow.joined`.

## Main definitions

* `StatementNotions.ResolutionFlow.IsTopologicalCategory C`: the composition of `C` is continuous.
* `StatementNotions.ResolutionFlow.joined C`: two morphisms lie in one component.
-/

open CategoryTheory

namespace StatementNotions.ResolutionFlow

/-- A category whose sets of morphisms are topological spaces is a topological category if the
composition is continuous. -/
class IsTopologicalCategory (C : Type*) [Category C] [∀ x y : C, TopologicalSpace (x ⟶ y)] :
    Prop where
  /-- The composition is continuous. -/
  continuous_comp : ∀ x y z : C, Continuous fun p : (x ⟶ y) × (y ⟶ z) => p.1 ≫ p.2

/-- Two morphisms are joined if they lie in one component of the space of morphisms. -/
def joined (C : Type*) [Category C] [∀ x y : C, TopologicalSpace (x ⟶ y)] : HomRel C :=
  fun _ _ f g => g ∈ connectedComponent f

variable {C : Type*} [Category C] [∀ x y : C, TopologicalSpace (x ⟶ y)]

/-- The component of a composite depends on the components of the factors only. -/
instance congruence_joined [IsTopologicalCategory C] : Congruence (joined C) where
  comp_left {x y z} f {g g'} h :=
    (isPreconnected_connectedComponent.image (f ≫ ·)
      ((IsTopologicalCategory.continuous_comp x y z).comp
        (Continuous.prodMk_right f)).continuousOn).subset_connectedComponent
      ⟨g, mem_connectedComponent, rfl⟩ ⟨g', h, rfl⟩
  comp_right {x y z} f f' g h :=
    (isPreconnected_connectedComponent.image (· ≫ g)
      ((IsTopologicalCategory.continuous_comp x y z).comp
        (Continuous.prodMk_left g)).continuousOn).subset_connectedComponent
      ⟨f, mem_connectedComponent, rfl⟩ ⟨f', h, rfl⟩
  equivalence :=
    { refl := fun _ => mem_connectedComponent
      symm := fun {f g} h => show f ∈ connectedComponent g from
        connectedComponent_eq h ▸ mem_connectedComponent
      trans := fun {f _ k} h h' => show k ∈ connectedComponent f from
        (connectedComponent_eq h).symm ▸ h' }

end StatementNotions.ResolutionFlow
