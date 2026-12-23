import Canon.LanglandsStatement.SquareRootGerbe
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.Algebras
import Canon.Lemmas.LanglandsTheory.Tori.BunPicard.InducedStack

/-!
# Free atlases of bundles of a given type

Let `P → M` be a homomorphism of groups, for instance from a Borel subgroup to its torus, and `V` a
family of bundles for `M`. The bundles for `P` of type `V` are those whose bundle for `M` is a base
change of `V`. They often have a free atlas: one of them whose product with each other one is an
affine space over the other. Integrals over these bundles may then be computed on the atlas.

## Main definitions

* `MainEquivalence.IsFreeAtlas`: free atlases of categories over algebras.
* `MainEquivalence.BundlesOfType`: the bundles of a given type.
* `MainEquivalence.CoefficientDatum`: a type, a function on the bundles of this type and square
  roots of a line at these bundles.
* `MainEquivalence.CoefficientDatum.Hom`: base changes of these data.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands DerivedGeometry LanglandsStatement
open LanglandsTheory.BunPicard

namespace MainEquivalence

/-- An object of a category over algebras is a *free atlas* if it has a coproduct with every object
and the algebra of the coproduct is a polynomial algebra over that of the object. -/
def IsFreeAtlas {k : Type u} [CommRing k] {E : Type*} [Category E] (p : E ⥤ CommAlgCat.{u} k)
    (b : E) : Prop :=
  ∀ a : E, ∃ (c : BinaryCofan a b) (_ : IsColimit c) (n : ℕ) (x : Fin n → p.obj c.pt),
    BunUnipotent.IsFreeExtension (p.map c.inl) x

variable {k : Type u} [CommRing k] (X : Over (Spec (.of k))) {P M G : Over (Spec (.of k))}
  [GrpObj P] [GrpObj M] [GrpObj G] (π : P ⟶ M) [IsMonHom π] [IsAffineHom M.hom] [Flat M.hom]
  [LocallyOfFinitePresentation M.hom]

/-- The bundles for `P` of type `V`: their bundle for `M` is a base change of `V`. -/
abbrev BundlesOfType (V : BunPoint X M) :=
  StructuredArrow V (inducedFunctor X π)

/-- The algebra of a bundle of a given type. -/
abbrev BundlesOfType.toAlgebra (V : BunPoint X M) : BundlesOfType X π V ⥤ CommAlgCat.{u} k :=
  StructuredArrow.proj V _ ⋙ (bunStack X P).p

variable {X} (j : P ⟶ G) [IsMonHom j] [IsAffineHom G.hom] [Flat G.hom]
  [LocallyOfFinitePresentation G.hom] (L : StackLine (bunStack X G))

/-- What a coefficient of half-twisted crystals depends on: a family of bundles for `M`, square
roots of the line `L` at the bundles of this type, and a function on these bundles. -/
structure CoefficientDatum where
  /-- The type. -/
  type : BunPoint X M
  /-- The points of the gerbe of square roots. -/
  point : BundlesOfType X π type ⥤ (squareRootGerbe L).obj
  /-- They lie over the induced bundles. -/
  iso : point ⋙ (squareRootGerbeProj L).toFunctor ≅ StructuredArrow.proj _ _ ⋙ inducedFunctor X j
  /-- The function. -/
  function (E : BundlesOfType X π type) : E.right.algebra
  map_function {E E' : BundlesOfType X π type} (m : E ⟶ E') :
    m.right.map (function E) = function E'

namespace CoefficientDatum

variable {π j L}

/-- The algebra of a bundle is that of its point of the gerbe. -/
abbrev toPoint (D : CoefficientDatum π j L) (E : BundlesOfType X π D.type) :
    E.right.algebra ⟶ (squareRootGerbe L).p.obj (D.point.obj E) :=
  (D.iso.inv.app E).map

/-- A base change of types that keeps the functions and the points of the gerbe. -/
structure Hom (D D' : CoefficientDatum π j L) where
  /-- The base change of the types. -/
  type : D.type ⟶ D'.type
  /-- The points are the same. -/
  point : StructuredArrow.map type ⋙ D.point ≅ D'.point
  toPoint_map (E : BundlesOfType X π D'.type) :
    D.toPoint ((StructuredArrow.map type).obj E) ≫ (squareRootGerbe L).p.map (point.hom.app E) =
      D'.toPoint E
  function_map (E : BundlesOfType X π D'.type) :
    D.function ((StructuredArrow.map type).obj E) = D'.function E

end CoefficientDatum

end MainEquivalence

end
