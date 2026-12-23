import Canon.Bridge.Proofs.TensorCat.TC.Universe.Nerve.GroupoidFibres
import Canon.FieldTheoryResults.Dicategory.Data

/-!
# Identities of equal objects

The library has two predicates for a morphism that is an identity up to an equality of its ends:
the class `FieldTheoryResults.IsEqToHom` and the proposition `Canon.IsEqToHom` of the lemmas on nerves of
groupoids. They agree for every morphism of every category in which both make sense.
-/

universe w

open CategoryTheory

namespace SharedLemmasB

/-- A morphism is an identity up to an equality of its ends in the sense of the lemmas on nerves
of groupoids exactly when it is one in the sense of dicategories. -/
theorem isEqToHom_iff {C : Type w} [Category.{w} C] {x y : C} (f : x ⟶ y) :
    Canon.IsEqToHom f ↔ FieldTheoryResults.IsEqToHom f :=
  ⟨fun h => ⟨h⟩, fun h => h.exists_eq⟩

end SharedLemmasB
