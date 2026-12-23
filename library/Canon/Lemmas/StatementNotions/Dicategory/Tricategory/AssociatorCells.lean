/-
The associators of a dicategory object as isomorphisms of cells with given ends.
-/
import Canon.Lemmas.StatementNotions.Dicategory.Tricategory.CompanionSystem
import Canon.StatementNotions.Dicategory.Identities

/-!
# The associators of a dicategory object

The associator of composition in a dicategory object is an isomorphism of 1-cells over identities.
Over it there are isomorphisms of 2-cells: the associators of a 2-morphism with two 1-morphisms, and
those that absorb an identity in a composite.

## Main definitions

* `StatementNotions.HomBicategory.whiskerAssocR`, `StatementNotions.HomBicategory.whiskerAssocM`,
  `StatementNotions.HomBicategory.whiskerAssocL`: a 2-morphism with two 1-morphisms.
* `StatementNotions.HomBicategory.idExpandL`, `StatementNotions.HomBicategory.flip`,
  `StatementNotions.HomBicategory.idExpandR`: an identity beside or between two 1-morphisms.
-/

universe u v

noncomputable section

open CategoryTheory FieldTheoryResults FieldTheoryResults.ConcreteTwoCategory FieldTheoryResults.Dicategory

namespace StatementNotions.HomBicategory

variable {K : ConcreteTwoCategory.{u, v}} {C : Dicategory K} {a b c d : ZeroCell C}
  {D D' : HomBicategory C a b} {F F' : HomBicategory C b c} {G G' : HomBicategory C c d}

/-- The associator of equal 1-cells. -/
theorem isEqUpTo_assocTight (D : HomBicategory C a b) (F : HomBicategory C b c)
    (G : HomBicategory C c d) {x y D' F' G' : C.C₁.carrier} {f : x ⟶ y} {e : C.tgt₀ D' = C.src₀ F'}
    {e' : C.tgt₀ F' = C.src₀ G'} (h : IsEqUpTo f (C.hassoc D' F' G' e e').hom) (hD : D' = D.1)
    (hF : F' = F.1) (hG : G' = G.1) : IsEqUpTo f (assocTight D F G).1.hom :=
  h.trans (C.hassoc_congr hD hF hG _ _ _ _)

/-- The associator of a 2-morphism with two 1-morphisms on its right. -/
def whiskerAssocR (h : D ⟶ D') (F : HomBicategory C b c) (G : HomBicategory C c d) :
    (whiskerR (whiskerR h F) G).1 ≅ (whiskerR h (hcomp F G)).1 :=
  C.whiskerAssocR h.1 F.1 G.1 (composableR h F) (composable F G)

/-- It is over associators. -/
theorem isOver_whiskerAssocR (h : D ⟶ D') (F : HomBicategory C b c) (G : HomBicategory C c d) :
    IsOver (assocTight D F G).1.hom (assocTight D' F G).1.hom (whiskerAssocR h F G).hom :=
  ⟨isEqUpTo_assocTight _ _ _ (C.whiskerAssocR_source ..) h.2.1 rfl rfl,
    isEqUpTo_assocTight _ _ _ (C.whiskerAssocR_target ..) h.2.2 rfl rfl⟩

/-- The associator of a 2-morphism between two 1-morphisms. -/
def whiskerAssocM (D : HomBicategory C a b) (h : F ⟶ F') (G : HomBicategory C c d) :
    (whiskerR (whiskerL D h) G).1 ≅ (whiskerL D (whiskerR h G)).1 :=
  C.whiskerAssocM D.1 h.1 G.1 (composableL D h) (composableR h G)

/-- It is over associators. -/
theorem isOver_whiskerAssocM (D : HomBicategory C a b) (h : F ⟶ F') (G : HomBicategory C c d) :
    IsOver (assocTight D F G).1.hom (assocTight D F' G).1.hom (whiskerAssocM D h G).hom :=
  ⟨isEqUpTo_assocTight _ _ _ (C.whiskerAssocM_source ..) rfl h.2.1 rfl,
    isEqUpTo_assocTight _ _ _ (C.whiskerAssocM_target ..) rfl h.2.2 rfl⟩

/-- The associator of a 2-morphism with two 1-morphisms on its left. -/
def whiskerAssocL (D : HomBicategory C a b) (F : HomBicategory C b c) (h : G ⟶ G') :
    (whiskerL (hcomp D F) h).1 ≅ (whiskerL D (whiskerL F h)).1 :=
  C.whiskerAssocL D.1 F.1 h.1 (composable D F) (composableL F h)

/-- It is over associators. -/
theorem isOver_whiskerAssocL (D : HomBicategory C a b) (F : HomBicategory C b c) (h : G ⟶ G') :
    IsOver (assocTight D F G).1.hom (assocTight D F G').1.hom (whiskerAssocL D F h).hom :=
  ⟨isEqUpTo_assocTight _ _ _ (C.whiskerAssocL_source ..) rfl rfl h.2.1,
    isEqUpTo_assocTight _ _ _ (C.whiskerAssocL_target ..) rfl rfl h.2.2⟩

/-- An identity on the left of a composite is absorbed by the left 1-morphism. -/
def idExpandL (D : HomBicategory C a b) (F : HomBicategory C b c) :
    (whiskerR (leftOne D) F).1 ≅ (leftOne (hcomp D F)).1 :=
  C.idExpandL D.1 F.1 (composable D F)

/-- It is over an associator and an identity. -/
theorem isOver_idExpandL (D : HomBicategory C a b) (F : HomBicategory C b c) :
    IsOver (assocTight (idOne C a) D F).1.hom (𝟙 (hcomp D F).1) (idExpandL D F).hom :=
  ⟨isEqUpTo_assocTight _ _ _ (C.idExpandL_source ..) (congrArg C.idCell₁ D.2.1) rfl rfl,
    (C.idExpandL_target ..).isEqUpTo (whiskerR (leftOne D) F).2.2⟩

/-- An identity between two 1-morphisms is absorbed by the left or the right one. -/
def flip (D : HomBicategory C a b) (F : HomBicategory C b c) :
    (whiskerR (rightOne D) F).1 ≅ (whiskerL D (leftOne F)).1 :=
  C.flip D.1 F.1 (composable D F)

/-- It is over an associator and an identity. -/
theorem isOver_flip (D : HomBicategory C a b) (F : HomBicategory C b c) :
    IsOver (assocTight D (idOne C b) F).1.hom (𝟙 (hcomp D F).1) (flip D F).hom :=
  ⟨isEqUpTo_assocTight _ _ _ (C.flip_source ..) rfl (congrArg C.idCell₁ D.2.2) rfl,
    (C.flip_target ..).isEqUpTo (whiskerR (rightOne D) F).2.2⟩

/-- An identity on the right of a composite is absorbed by the right 1-morphism. -/
def idExpandR (D : HomBicategory C a b) (F : HomBicategory C b c) :
    (rightOne (hcomp D F)).1 ≅ (whiskerL D (rightOne F)).1 :=
  (C.idExpandR D.1 F.1 (composable D F)).symm

/-- It is over an associator and an identity. -/
theorem isOver_idExpandR (D : HomBicategory C a b) (F : HomBicategory C b c) :
    IsOver (assocTight D F (idOne C c)).1.hom (𝟙 (hcomp D F).1) (idExpandR D F).hom :=
  ⟨isEqUpTo_assocTight _ _ _ (C.idExpandR_source_inv ..) rfl rfl (congrArg C.idCell₁ F.2.2),
    ((C.idExpandR_target ..).mapIsoInv).isEqUpTo (rightOne (hcomp D F)).2.2⟩

end StatementNotions.HomBicategory
