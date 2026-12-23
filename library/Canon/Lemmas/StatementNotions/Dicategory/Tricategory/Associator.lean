/-
Laws of the associator of the tricategory of a dicategory object.
-/
import Canon.Lemmas.StatementNotions.Dicategory.HomotopyTwoCategory
import Canon.Lemmas.StatementNotions.Dicategory.Tricategory.AssociatorLaws
import Canon.Lemmas.StatementNotions.Tricategory.AssociatorEnds

/-!
# Laws of the associator

The associators of 1-morphisms of a dicategory object form squares with three 2-morphisms side by
side. These are natural and compatible with identities and composites, as a transformation between
pseudofunctors must be.

## Main definitions

* `StatementNotions.HomBicategory.assocSquare`: the square of three 2-morphisms.

## Main results

* `StatementNotions.HomBicategory.assocSquare_naturality`,
  `StatementNotions.HomBicategory.assocSquare_id`, `StatementNotions.HomBicategory.assocSquare_comp`:
  its laws.
-/

universe u v

noncomputable section

open CategoryTheory Bicategory FieldTheoryResults FieldTheoryResults.ConcreteTwoCategory FieldTheoryResults.Dicategory
open AlgebraicTricategory StatementNotions.HomotopyOneCategory
open scoped CategoryTheory.Prod

namespace StatementNotions.HomBicategory

variable {K : ConcreteTwoCategory.{u, v}} {C : Dicategory K} {a b c d : ZeroCell C}
  {D D' D'' : HomBicategory C a b} {F F' F'' : HomBicategory C b c} {G G' G'' : HomBicategory C c d}

/-- The associator of 1-morphisms is an equivalence. -/
instance isIso_homMk_assocOne (D : HomBicategory C a b) (F : HomBicategory C b c)
    (G : HomBicategory C c d) : IsIso (homMk (assocOne D F G)) :=
  have s := (assocTight D F G).2
  have s' := And.intro s.1.mapIsoInv s.2.mapIsoInv
  ⟨homMk (Tight.companion ⟨(assocTight D F G).1.symm, s'⟩),
    homMk_companion_comp_symm _ s.1 s.2 s'.1 s'.2, homMk_companion_comp_symm _ s'.1 s'.2 s.1 s.2⟩

/-- The square of the associators of 1-morphisms with three 2-morphisms side by side. -/
def assocSquare (f : D ⟶ D') (g : F ⟶ F') (h : G ⟶ G') :
    beside (beside f g) h ≫ assocOne D' F' G' ≅ assocOne D F G ≫ beside f (beside g h) :=
  companionCell (assocTight D F G) (assocTight D' F' G') (assocCell f g h)
    (isOver_assocCell f g h)

/-- It is natural in 3-morphisms. -/
theorem assocSquare_naturality {f f' : D ⟶ D'} {g g' : F ⟶ F'} {h h' : G ⟶ G'} (x : f ⟶ f')
    (y : g ⟶ g') (z : h ⟶ h') :
    besideMap (besideMap x y) z ▷ assocOne D' F' G' ≫ (assocSquare f' g' h').hom =
      (assocSquare f g h).hom ≫ assocOne D F G ◁ besideMap x (besideMap y z) :=
  companionCell_naturality (isOver_assocCell f g h) (isOver_assocCell f' g' h')
    (corresponds_assocCell_naturality x y z)

/-- It is compatible with identities. -/
theorem assocSquare_id (D : HomBicategory C a b) (F : HomBicategory C b c)
    (G : HomBicategory C c d) :
    (assocSquare (𝟙 D) (𝟙 F) (𝟙 G)).hom ≫
        assocOne D F G ◁ ((assocTarget (composition C) a b c d).mapId ((D, F), G)).hom =
      ((assocSource (composition C) a b c d).mapId ((D, F), G)).hom ▷ assocOne D F G ≫
        (λ_ (assocOne D F G)).hom ≫ (ρ_ (assocOne D F G)).inv := by
  have h := companionCell_naturality (isOver_assocCell (𝟙 D) (𝟙 F) (𝟙 G))
    (f' := 𝟙 (hcomp (hcomp D F) G)) (g' := 𝟙 (hcomp D (hcomp F G)))
    (p' := C.id₂.toFunctor.mapIso (assocTight D F G).1)
    (isOver_idMap (assocTight D F G).1.hom) (corresponds_assocCell_id D F G)
  rw [assocTarget_mapId]
  exact h.symm.trans (congrArg (_ ≫ ·) (companionCell_idMap (assocTight D F G)))

/-- It is compatible with composites. -/
theorem assocSquare_comp (f : D ⟶ D') (f' : D' ⟶ D'') (g : F ⟶ F') (g' : F' ⟶ F'')
    (h : G ⟶ G') (h' : G' ⟶ G'') :
    (assocSquare (f ≫ f') (g ≫ g') (h ≫ h')).hom ≫ assocOne D F G ◁
        ((assocTarget (composition C) a b c d).mapComp ((f ×ₘ g) ×ₘ h) ((f' ×ₘ g') ×ₘ h')).hom =
      ((assocSource (composition C) a b c d).mapComp ((f ×ₘ g) ×ₘ h) ((f' ×ₘ g') ×ₘ h')).hom ▷
          assocOne D'' F'' G'' ≫ (α_ _ _ _).hom ≫
        beside (beside f g) h ◁ (assocSquare f' g' h').hom ≫ (α_ _ _ _).inv ≫
          (assocSquare f g h).hom ▷ beside f' (beside g' h') ≫ (α_ _ _ _).hom := by
  have k := companionCell_naturality (isOver_assocCell (f ≫ f') (g ≫ g') (h ≫ h'))
    (f' := beside (beside f g) h ≫ beside (beside f' g') h')
    (g' := beside f (beside g h) ≫ beside f' (beside g' h'))
    (p' := stackIso (assocCell f g h) (assocCell f' g' h')
      ((isOver_assocCell f g h).composable (isOver_assocCell f' g' h')))
    ((isOver_assocCell f g h).stack (isOver_assocCell f' g' h'))
    (corresponds_assocCell_comp f f' g g' h h')
  rw [assocTarget_mapComp]
  exact k.symm.trans (congrArg (_ ≫ ·) (companionCell_stack (isOver_assocCell f g h)
    (isOver_assocCell f' g' h')))

end StatementNotions.HomBicategory
