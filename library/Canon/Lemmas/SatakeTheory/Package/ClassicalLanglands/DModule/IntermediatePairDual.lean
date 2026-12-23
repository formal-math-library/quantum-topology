import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Extension pairs from duality

Let `Q` and `Q'` be complexes in degree zero, as `j_* L` and `j_* D L`. If duality keeps holonomic
modules and is an involution on the cohomology of `Q'`, then `H⁰ D Q'` and `H⁰ Q` form an extension
pair once the latter have the properties of direct images and the two agree away from the boundary.

## Main results

* `DerivedCategory.nonempty_iso_singleFunctor_homology`
-/

universe w v u

noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TopologicalSpace

namespace SatakePackage.DerivedCategory

open _root_.DerivedCategory

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- An object whose cohomology is in degree zero is its cohomology in degree zero. -/
theorem nonempty_iso_singleFunctor_homology (X : DerivedCategory C)
    (h : ∀ i : ℤ, i ≠ 0 → IsZero ((homologyFunctor C i).obj X)) :
    Nonempty (X ≅ (singleFunctor C 0).obj ((homologyFunctor C 0).obj X)) := by
  have : X.IsGE 0 := (isGE_iff _ 0).2 fun i hi => h i hi.ne
  have : X.IsLE 0 := (isLE_iff _ 0).2 fun i hi => h i hi.ne'
  obtain ⟨Y, ⟨e⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE X 0
  exact ⟨e ≪≫ (singleFunctor C 0).mapIso (((singleFunctorCompHomologyFunctorIso C 0).app Y).symm ≪≫
    (homologyFunctor C 0).mapIso e.symm)⟩

end SatakePackage.DerivedCategory
