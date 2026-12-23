import Mathlib.Algebra.Category.CommAlgCat.FiniteType

/-!
# Algebras of finite type as objects of a category

Names for the objects and morphisms of the category `FGAlgCat k` of algebras of finite type.
-/

universe u

open CategoryTheory

namespace StatementNotions.EtaleCohomology.FGAlgCat

variable {k : Type u} [CommRing k]

variable (k) in
/-- The object of an algebra of finite type. -/
abbrev of (R : Type u) [CommRing R] [Algebra k R] [Algebra.FiniteType k R] : FGAlgCat.{u} k :=
  ⟨.of k R, ‹_›⟩

/-- The morphism of a homomorphism of algebras of finite type. -/
abbrev ofHom {R S : Type u} [CommRing R] [Algebra k R] [Algebra.FiniteType k R] [CommRing S]
    [Algebra k S] [Algebra.FiniteType k S] (f : R →ₐ[k] S) : of k R ⟶ of k S :=
  ObjectProperty.homMk (CommAlgCat.ofHom f)

variable (k) in
/-- The inclusion in the category of all algebras. -/
abbrev ι : FGAlgCat.{u} k ⥤ CommAlgCat.{u} k := ObjectProperty.ι _

end StatementNotions.EtaleCohomology.FGAlgCat
