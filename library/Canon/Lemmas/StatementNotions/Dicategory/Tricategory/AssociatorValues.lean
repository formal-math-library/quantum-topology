/-
The associators of equal cells of a dicategory object.
-/
import Canon.Lemmas.StatementNotions.Dicategory.Tricategory.AssociatorCells

/-!
# The associators of equal cells

The associators of a dicategory object at equal cells are equal up to the equalities of their ends.
So equations between the associators of cells with given ends follow from the axioms.

## Main results

* `StatementNotions.HomBicategory.isEqUpTo_stackIso`,
  `StatementNotions.HomBicategory.isEqUpTo_stackIso_inv`: isomorphisms, one above the other.
* `StatementNotions.HomBicategory.isEqUpTo_whiskerAssocR`,
  `StatementNotions.HomBicategory.isEqUpTo_whiskerAssocM`,
  `StatementNotions.HomBicategory.isEqUpTo_whiskerAssocL`: a 2-cell with two 1-cells.
* `StatementNotions.HomBicategory.isEqUpTo_idExpandL`, `StatementNotions.HomBicategory.isEqUpTo_flip`,
  `StatementNotions.HomBicategory.isEqUpTo_idExpandR_inv`: an identity beside or between two 1-cells.
-/

universe u v

open CategoryTheory FieldTheoryResults FieldTheoryResults.ConcreteTwoCategory FieldTheoryResults.Dicategory

namespace StatementNotions.HomBicategory

variable {K : ConcreteTwoCategory.{u, v}} {C : Dicategory K} {a b c d : ZeroCell C}

section

variable {X Y Z X' Y' Z' : HomBicategory C a b} {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X' ⟶ Y'}
  {g' : Y' ⟶ Z'} {p : f.1 ≅ f'.1} {q : g.1 ≅ g'.1} {x y x' y' : C.C₂.carrier} {p' : x ≅ y}
  {q' : x' ≅ y'}

/-- Equal isomorphisms, one above the other. -/
theorem isEqUpTo_stackIso {w w'} (hp : IsEqUpTo p.hom p'.hom) (hq : IsEqUpTo q.hom q'.hom) :
    IsEqUpTo (stackIso p q w).hom (C.mapV p' q' w').hom :=
  (isEqUpTo_strictPullback hp hq).map C.vcomp.toFunctor

/-- The inverse of two isomorphisms, one above the other. -/
theorem isEqUpTo_stackIso_inv {w w'} (hp : IsEqUpTo p.inv p'.hom) (hq : IsEqUpTo q.inv q'.hom) :
    IsEqUpTo (stackIso p q w).inv (C.mapV p' q' w').hom :=
  (isEqUpTo_strictPullback hp hq).map C.vcomp.toFunctor

end

variable {D D' : HomBicategory C a b} {F F' : HomBicategory C b c} {G G' : HomBicategory C c d}

/-- The associator of a 2-cell with two 1-cells on its right. -/
theorem isEqUpTo_whiskerAssocR (h : D ⟶ D') (F : HomBicategory C b c) (G : HomBicategory C c d)
    {F₁ G₁ : C.C₁.carrier} {h₁ : C.C₂.carrier} (hh : h.1 = h₁) (hF : F.1 = F₁) (hG : G.1 = G₁)
    {e e'} : IsEqUpTo (whiskerAssocR h F G).hom (C.whiskerAssocR h₁ F₁ G₁ e e').hom := by
  subst hh hF hG
  exact isEqUpTo_refl _

/-- The associator of a 2-cell between two 1-cells. -/
theorem isEqUpTo_whiskerAssocM (D : HomBicategory C a b) (h : F ⟶ F') (G : HomBicategory C c d)
    {D₁ G₁ : C.C₁.carrier} {h₁ : C.C₂.carrier} (hD : D.1 = D₁) (hh : h.1 = h₁) (hG : G.1 = G₁)
    {e e'} : IsEqUpTo (whiskerAssocM D h G).hom (C.whiskerAssocM D₁ h₁ G₁ e e').hom := by
  subst hD hh hG
  exact isEqUpTo_refl _

/-- The associator of a 2-cell with two 1-cells on its left. -/
theorem isEqUpTo_whiskerAssocL (D : HomBicategory C a b) (F : HomBicategory C b c) (h : G ⟶ G')
    {D₁ F₁ : C.C₁.carrier} {h₁ : C.C₂.carrier} (hD : D.1 = D₁) (hF : F.1 = F₁) (hh : h.1 = h₁)
    {e e'} : IsEqUpTo (whiskerAssocL D F h).hom (C.whiskerAssocL D₁ F₁ h₁ e e').hom := by
  subst hD hF hh
  exact isEqUpTo_refl _

variable (D : HomBicategory C a b) (F : HomBicategory C b c) {D₁ F₁ : C.C₁.carrier}

/-- An identity on the left of two 1-cells. -/
theorem isEqUpTo_idExpandL (hD : D.1 = D₁) (hF : F.1 = F₁) {e} :
    IsEqUpTo (idExpandL D F).hom (C.idExpandL D₁ F₁ e).hom := by
  subst hD hF
  exact isEqUpTo_refl _

/-- An identity between two 1-cells. -/
theorem isEqUpTo_flip (hD : D.1 = D₁) (hF : F.1 = F₁) {e} :
    IsEqUpTo (flip D F).hom (C.flip D₁ F₁ e).hom := by
  subst hD hF
  exact isEqUpTo_refl _

/-- An identity on the right of two 1-cells. -/
theorem isEqUpTo_idExpandR_inv (hD : D.1 = D₁) (hF : F.1 = F₁) {e} :
    IsEqUpTo (idExpandR D F).inv (C.idExpandR D₁ F₁ e).hom := by
  subst hD hF
  exact isEqUpTo_refl _

end StatementNotions.HomBicategory
