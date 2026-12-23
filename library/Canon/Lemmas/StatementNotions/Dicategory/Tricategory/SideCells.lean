/-
Comparisons of identities in a composite of a dicategory object.
-/
import Canon.Lemmas.StatementNotions.Dicategory.Tricategory.AssociatorCells

/-!
# Identities in a composite

An identity beside or between two 1-morphisms of a dicategory object can be absorbed by one of them
or by their composite. The associator compares the two ways, up to an isomorphism of 2-morphisms.

## Main definitions

* `StatementNotions.HomBicategory.sideCell`: the 3-morphism of an isomorphism of 2-cells over an
  isomorphism of 1-cells and an identity.
* `StatementNotions.HomBicategory.leftSide`, `StatementNotions.HomBicategory.middleSide`,
  `StatementNotions.HomBicategory.rightSide`: the comparisons, for an identity in the first, in the
  second and in the third place.
-/

universe u v

noncomputable section

open CategoryTheory Bicategory FieldTheoryResults FieldTheoryResults.ConcreteTwoCategory FieldTheoryResults.Dicategory

namespace StatementNotions.HomBicategory

variable {K : ConcreteTwoCategory.{u, v}} {C : Dicategory K} {a b c : ZeroCell C}

/-- The 3-morphism of an isomorphism `p` of 2-cells from `k` to `l` over an isomorphism `φ` of
1-cells and an identity: an identity is put above `k`, and it becomes the companion of `φ` while `k`
becomes `l`. -/
def sideCell {D E F : HomBicategory C a b} {k : D ⟶ F} {l : E ⟶ F} (φ : Tight D E) (p : k.1 ≅ l.1)
    (h : IsOver φ.1.hom (𝟙 F.1) p.hom) : k ≅ φ.companion ≫ l :=
  (λ_ k).symm ≪≫ ofCellIso (f := 𝟙 D ≫ k) (g := φ.companion ≫ l)
    (C.mapV φ.arrow p (φ.isOver_arrow.composable h)) (φ.isOver_arrow.stack h)

/-- The left unitor of `D` with `F` is the associator followed by the left unitor of the
composite. -/
def leftSide (D : HomBicategory C a b) (F : HomBicategory C b c) :
    whiskerR (leftOne D) F ≅ assocOne (idOne C a) D F ≫ leftOne (hcomp D F) :=
  sideCell (assocTight (idOne C a) D F) (idExpandL D F) (isOver_idExpandL D F)

/-- The right unitor of `D` with `F` is the associator followed by the left unitor of `F` with
`D`. -/
def middleSide (D : HomBicategory C a b) (F : HomBicategory C b c) :
    whiskerR (rightOne D) F ≅ assocOne D (idOne C b) F ≫ whiskerL D (leftOne F) :=
  sideCell (assocTight D (idOne C b) F) (flip D F) (isOver_flip D F)

/-- The right unitor of the composite is the associator followed by the right unitor of `F` with
`D`. -/
def rightSide (D : HomBicategory C a b) (F : HomBicategory C b c) :
    rightOne (hcomp D F) ≅ assocOne D F (idOne C c) ≫ whiskerL D (rightOne F) :=
  sideCell (assocTight D F (idOne C c)) (idExpandR D F) (isOver_idExpandR D F)

end StatementNotions.HomBicategory
