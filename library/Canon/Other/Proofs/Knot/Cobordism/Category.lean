import Canon.Other.Proofs.Knot.Diagram.Drawing
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.StackAssoc
import Mathlib.CategoryTheory.Category.Basic

/-!
# The category of oriented link cobordisms up to isotopy

Objects are oriented links in `ℝ³`, morphisms are isotopy classes of collared cobordisms,
composition is stacking in time and the identities are the product cobordisms. Restricting the
objects to links in general position with drawn diagrams gives Bar-Natan's category of cobordisms
between diagrams modulo isotopy.

## Main definitions

* `Canon.CollaredCobordism.toHom`: the morphism given by a collared cobordism, its isotopy class;
* `Canon.Link.category`: the category of links and isotopy classes of cobordisms;
* `Canon.DrawnDiagram`, `Canon.DrawnDiagram.category`: drawn diagrams, and the category on them.
-/

noncomputable section

open CategoryTheory

namespace Canon

namespace CollaredCobordism

variable {L₀ L₁ L₂ : Link}

/-- The product cobordism of a link with the interval. -/
def product (L : Link) : CollaredCobordism L L :=
  ⟨LinkCobordism.product L, LinkCobordism.isCollared_product L⟩

/-- Stacking: the first cobordism compressed into `[0, 1/2]` in time, the second into `[1/2, 1]`,
with their orientations. -/
def stack (S : CollaredCobordism L₀ L₁) (T : CollaredCobordism L₁ L₂) :
    CollaredCobordism L₀ L₂ :=
  ⟨LinkCobordism.stack S.toLinkCobordism T.toLinkCobordism S.isCollared T.isCollared,
    LinkCobordism.isCollared_stack S.isCollared T.isCollared⟩

/-- Collared cobordisms under isotopy fixed near the ends. -/
instance isotopySetoid (L₀ L₁ : Link) : Setoid (CollaredCobordism L₀ L₁) where
  r S T := S.toLinkCobordism.IsIsotopicRelCollars T.toLinkCobordism
  iseqv := ⟨fun _ => LinkCobordism.IsIsotopicRelCollars.refl _,
    fun h => LinkCobordism.IsIsotopicRelCollars.symm h,
    fun h h' => LinkCobordism.IsIsotopicRelCollars.trans h h'⟩

/-- Stacking respects isotopy. -/
theorem stack_congr {S S' : CollaredCobordism L₀ L₁} {T T' : CollaredCobordism L₁ L₂}
    (hS : S ≈ S') (hT : T ≈ T') : S.stack T ≈ S'.stack T' :=
  LinkCobordism.IsIsotopicRelCollars.trans
    (LinkCobordism.IsIsotopicRelCollars.stack_left hS S.isCollared S'.isCollared T.isCollared)
    (LinkCobordism.IsIsotopicRelCollars.stack_right hT S'.isCollared T.isCollared T'.isCollared)

/-- The product is a left unit of stacking up to isotopy. -/
theorem product_stack (S : CollaredCobordism L₀ L₁) : (product L₀).stack S ≈ S :=
  LinkCobordism.isIsotopic_stack_product_left S.isCollared

/-- The product is a right unit of stacking up to isotopy. -/
theorem stack_product (S : CollaredCobordism L₀ L₁) : S.stack (product L₁) ≈ S :=
  LinkCobordism.isIsotopic_stack_product_right S.isCollared

/-- Stacking is associative up to isotopy. -/
theorem stack_assoc {L₃ : Link} (S : CollaredCobordism L₀ L₁) (T : CollaredCobordism L₁ L₂)
    (U : CollaredCobordism L₂ L₃) : (S.stack T).stack U ≈ S.stack (T.stack U) :=
  LinkCobordism.isIsotopic_stack_assoc S.isCollared T.isCollared U.isCollared

end CollaredCobordism

/-- The category of oriented links in `ℝ³` and isotopy classes of link cobordisms: composition is
stacking and the identity is the class of the product.

-/
instance Link.category : Category Link where
  Hom L₀ L₁ := Quotient (CollaredCobordism.isotopySetoid L₀ L₁)
  id L := Quotient.mk _ (CollaredCobordism.product L)
  comp := Quotient.map₂ CollaredCobordism.stack fun _ _ hS _ _ hT =>
    CollaredCobordism.stack_congr hS hT
  id_comp := by
    rintro X Y ⟨S⟩
    exact Quotient.sound S.product_stack
  comp_id := by
    rintro X Y ⟨S⟩
    exact Quotient.sound S.stack_product
  assoc := by
    rintro W X Y Z ⟨S⟩ ⟨T⟩ ⟨U⟩
    exact Quotient.sound (S.stack_assoc T U)

/-- The morphism given by a collared cobordism: its isotopy class.
-/
def CollaredCobordism.toHom {L₀ L₁ : Link} (S : CollaredCobordism L₀ L₁) : L₀ ⟶ L₁ :=
  Quotient.mk _ S

/-- An oriented link in general position for the vertical projection, together with a numbered
diagram of it: an object of the category of link diagrams on which Khovanov homology is functorial.

-/
structure DrawnDiagram where
  /-- A link whose vertical projection is the diagram. -/
  link : Link
  /-- The code of the diagram. -/
  diagram : LinkDiagram
  /-- Where the code is drawn. -/
  drawing : diagram.Drawing link

/-- Bar-Natan's category `Cob⁴/i(∅)`, on diagrams with a link over each: the morphisms are the
isotopy classes of cobordisms between the links, composed by stacking.

-/
instance DrawnDiagram.category : Category DrawnDiagram where
  Hom X Y := X.link ⟶ Y.link
  id X := 𝟙 X.link
  comp f g := f ≫ g

end Canon
