import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory.Free
import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory.Transformation
import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square.Solve

/-!
# Squares at all sentences from squares at the generators

Let `H` and `K` be homomorphisms out of `P.Free` and suppose given components at all words with
2-cells `Π` and `M`, and invertible squares at the generating 1-morphisms. The equations
(MBTA1)–(MBTA3), (BTA1), the naturality of `Π` and functoriality then determine a square at every
sentence.
-/

universe w v u u'

namespace Canon

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategoryData

variable {P : SymmetricMonoidalPresentation.{u}} {C : Type u'} [Bicategory.{w, v} C]
  [SymmetricMonoidalBicategoryData C]

namespace SymmetricMonoidalPresentation.Free

open SymmetricMonoidalComputad

/-- Components of a transformation at the objects with the 2-cells `Π` and `M`. -/
structure Components (H K : SymmetricMonoidalHomomorphismData P.Free C) where
  /-- The components. -/
  app (a : P.Free) : H.obj a ⟶ K.obj a
  /-- The 2-cells `Π`. -/
  tensorCell (a b : P.Free) : BicatSquare (H.tensorComparison a b).hom
    (K.tensorComparison a b).hom (tensorHom (app a) (app b)) (app (tensorObj a b))
  /-- The 2-cell `M`. -/
  unitCell : H.unitComparison.hom ≫ app unit ≅ K.unitComparison.hom

namespace Components

variable {H K : SymmetricMonoidalHomomorphismData P.Free C} (D : Components H K)

/-- The 2-cell `M` as a square over the identity of the unit. -/
abbrev unitSquare : BicatSquare H.unitComparison.hom K.unitComparison.hom (𝟙 unit) (D.app unit) :=
  λ_ _ ≪≫ D.unitCell.symm

/-- Squares on the images of a 1-morphism between two components. -/
abbrev SquareAt {a b : P.Free} (f : a ⟶ b) :=
  BicatSquare (H.map f) (K.map f) (D.app a) (D.app b)

/-- The square at an inverse up to invertible 2-cells. -/
abbrev inverseSquare {a b : P.Free} {f : a ⟶ b} {g : b ⟶ a} (i : WeakInverse f g)
    (s : D.SquareAt f) : D.SquareAt g :=
  BicatSquare.solveLeft (i.map H.toPseudofunctor) s
    (BicatSquare.changeEnds (i.map H.toPseudofunctor).unit (i.map K.toPseudofunctor).unit
      (BicatSquare.id (D.app a)))

/-- The square at an identity. -/
abbrev idSquare (a : P.Free) : D.SquareAt (𝟙 a) :=
  BicatSquare.changeEnds (H.mapId a).symm (K.mapId a).symm (BicatSquare.id (D.app a))

/-- The square at a composite. -/
abbrev compSquare {a b c : P.Free} {f : a ⟶ b} {g : b ⟶ c} (s : D.SquareAt f)
    (t : D.SquareAt g) : D.SquareAt (f ≫ g) :=
  BicatSquare.changeEnds (H.mapComp f g).symm (K.mapComp f g).symm (BicatSquare.paste s t)

/-- The square at a tensor product, from naturality of `Π`. -/
abbrev tensorSquare {a a' b b' : P.Free} {f : a ⟶ a'} {g : b ⟶ b'} (s : D.SquareAt f)
    (t : D.SquareAt g) : D.SquareAt (tensorHom f g) :=
  BicatSquare.solveLeft (WeakInverse.ofEquivalence (H.tensorComparison a b)) (D.tensorCell a b)
    (BicatSquare.changeEnds (H.tensorComparisonNat f g) (K.tensorComparisonNat f g)
      (BicatSquare.paste (BicatSquare.tensor s t) (D.tensorCell a' b')))

/-- The square at an associator, from (MBTA1). -/
abbrev associatorSquare (a b c : P.Free) : D.SquareAt (associator a b c).hom :=
  BicatSquare.solveLeft (WeakInverse.ofEquivalence (H.tensorComparison (tensorObj a b) c))
    (D.tensorCell (tensorObj a b) c)
    (BicatSquare.solveLeft
      ((WeakInverse.ofEquivalence (H.tensorComparison a b)).tensorRight (H.obj c))
      (BicatSquare.tensor (D.tensorCell a b) (BicatSquare.id (D.app c)))
      (BicatSquare.changeEnds (H.associativityCell a b c) (K.associativityCell a b c)
        (BicatSquare.paste (associatorNat (D.app a) (D.app b) (D.app c))
          (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (D.app a)) (D.tensorCell b c))
            (D.tensorCell a (tensorObj b c))))))

/-- The square at a left unitor, from (MBTA2). -/
abbrev leftUnitorSquare (a : P.Free) : D.SquareAt (leftUnitor a).hom :=
  BicatSquare.solveLeft (WeakInverse.ofEquivalence (H.tensorComparison unit a))
    (D.tensorCell unit a)
    (BicatSquare.solveLeft ((WeakInverse.ofEquivalence H.unitComparison).tensorRight (H.obj a))
      (BicatSquare.tensor D.unitSquare (BicatSquare.id (D.app a)))
      (BicatSquare.changeEnds (H.leftUnitCell a).symm (K.leftUnitCell a).symm
        (leftUnitorNat (D.app a))))

/-- The square at a right unitor, from (MBTA3). -/
abbrev rightUnitorSquare (a : P.Free) : D.SquareAt (rightUnitor a).hom :=
  BicatSquare.changeEnds (H.rightUnitCell a).symm (K.rightUnitCell a).symm
    (BicatSquare.paste (rightUnitorNat (D.app a))
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (D.app a)) D.unitSquare)
        (D.tensorCell a unit)))

/-- The square at a braiding, from (BTA1). -/
abbrev braidingSquare (a b : P.Free) : D.SquareAt (braiding a b) :=
  BicatSquare.solveLeft (WeakInverse.ofEquivalence (H.tensorComparison a b)) (D.tensorCell a b)
    (BicatSquare.changeEnds (H.braidingCell a b).symm (K.braidingCell a b).symm
      (BicatSquare.paste (braidingNat (D.app a) (D.app b)) (D.tensorCell b a)))

/-- The squares at all sentences determined by squares at the generating 1-morphisms. -/
def sentenceSquare (σ : ∀ {x y : Word P.Obj} (f : P.Hom x y), D.SquareAt (ofHom f)) :
    ∀ {x y : Word P.Obj} (g : Sentence P.Hom x y),
      D.SquareAt (show Free.mk (P := P) x ⟶ Free.mk y from g)
  | _, _, .of f => σ f
  | _, _, .id x => D.idSquare (Free.mk x)
  | _, _, .idInv x =>
    D.inverseSquare ⟨cohIso (Coherence.idUnit x), cohIso (Coherence.idCounit x)⟩
      (D.idSquare (Free.mk x))
  | _, _, .assoc x y z => D.associatorSquare (Free.mk x) (Free.mk y) (Free.mk z)
  | _, _, .assocInv x y z =>
    D.inverseSquare (WeakInverse.ofEquivalence
      (SymmetricMonoidalBicategoryData.associator (Free.mk x) (Free.mk y) (Free.mk z)))
      (D.associatorSquare (Free.mk x) (Free.mk y) (Free.mk z))
  | _, _, .leftUnitor x => D.leftUnitorSquare (Free.mk x)
  | _, _, .leftUnitorInv x =>
    D.inverseSquare (WeakInverse.ofEquivalence
      (SymmetricMonoidalBicategoryData.leftUnitor (Free.mk x))) (D.leftUnitorSquare (Free.mk x))
  | _, _, .rightUnitor x => D.rightUnitorSquare (Free.mk x)
  | _, _, .rightUnitorInv x =>
    D.inverseSquare (WeakInverse.ofEquivalence
      (SymmetricMonoidalBicategoryData.rightUnitor (Free.mk x))) (D.rightUnitorSquare (Free.mk x))
  | _, _, .braiding x y => D.braidingSquare (Free.mk x) (Free.mk y)
  | _, _, .braidingInv x y =>
    D.inverseSquare ⟨cohIso (Coherence.braidingUnit x y), cohIso (Coherence.braidingCounit x y)⟩
      (D.braidingSquare (Free.mk x) (Free.mk y))
  | _, _, .comp g g' => D.compSquare (sentenceSquare σ g) (sentenceSquare σ g')
  | _, _, .tensor g g' => D.tensorSquare (sentenceSquare σ g) (sentenceSquare σ g')

end Components

end SymmetricMonoidalPresentation.Free

end Canon
