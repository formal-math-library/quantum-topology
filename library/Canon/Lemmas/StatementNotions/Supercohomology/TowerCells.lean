import Canon.Lemmas.StatementNotions.Supercohomology.CellPullbacks
import Canon.Lemmas.StatementNotions.Supercohomology.ClassesOfFunctors
import Canon.Lemmas.StatementNotions.Supercohomology.EvenCells.Named
import Canon.Lemmas.StatementNotions.Supercohomology.PassageClasses
import Canon.Lemmas.StatementNotions.Supercohomology.PassagePseudofunctor
import Canon.Lemmas.StatementNotions.Supercohomology.Thickening

/-!
# Thick cells of towers

The first context `T₀` of a tower has an enlargement `L T₀`, which is isomorphic to the second
context `T₁`.  So the thick cells of `L T₀` are a cochain and even cells of `T₁`.  The classes of
their objects do not distinguish the two maps from `L T₀` to `L T₁`.

## Main definitions

* `StatementNotions.EnlargedPassages.thickCells`: the thick cells of the enlarged first contexts.
* `StatementNotions.EnlargedPassages.evenPart`: their even cells, on the second contexts.
* `StatementNotions.EnlargedPassages.evenSection`: even cells with the trivial cochain.

## Main results

* `StatementNotions.EnlargedPassages.classOf_enlargement`: the classes in the second enlargement.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherFusion HigherFusion.SimplicialCells

noncomputable section

namespace StatementNotions

open PassageContext (signs)
open SimplicialEnlargement.Tower (base)

variable {w : ℂ} {L : SimplicialEnlargement invertibleContexts} (P : EnlargedPassages L w)
  {m n : SimplexCategoryᵒᵖ}

theorem ThickCell.up_even_push {X Y : PassageContext w n} {f : X ⟶ Y} (hf : signs f = 0)
    (c : ThickCell X) : ULift.up (c.push f).even = (evenCells superLines.line).push
      (X := X.base) (Y := Y.base) f.1.1 ⟨c.even⟩ :=
  congrArg ULift.up (c.even_push hf)

namespace EnlargedPassages

/-- The thick cells of the enlarged first contexts of towers. -/
abbrev thickCells : SimplicialCells (signed L.towers) :=
  (StatementNotions.thickCells w).pullback P.toPseudofunctor

variable (L) in
/-- Even cells of the first contexts of towers. -/
abbrev bottomCells : SimplicialCells (forgetInvolution L.towers) :=
  (evenCells superLines.line).comap (forgetInvolutionMap L.bottom)

theorem cochain_push {S T : L.Tower n} (f : S ⟶ T) (c : ThickCell (P.enlarge (S.obj 0))) :
    ThickCell.cochain (P.thickCells.unsigned.push f c) = c.cochain :=
  ThickCell.cochain_push (f := (P.functor n).map (X := ⟨S⟩) (Y := ⟨T⟩) (f, 0)) rfl c

theorem up_even_push {S T : L.Tower n} (f : S ⟶ T) (c : ThickCell (P.enlarge (S.obj 0))) :
    ULift.up (ThickCell.even (P.thickCells.unsigned.push f c)) =
      (evenCells superLines.line).push ((L.functor n).map (base f))
        ⟨c.even⟩ :=
  (ThickCell.up_even_push (f := (P.functor n).map (X := ⟨S⟩) (Y := ⟨T⟩) (f, 0)) rfl c).trans
    (congrArg ((evenCells _).push · _) (P.map_zero _))

theorem cochain_pull (φ : m ⟶ n) (T : L.Tower m) (c : ThickCell (P.enlarge (T.obj 0))) :
    ThickCell.cochain (P.thickCells.unsigned.pull φ (X := T) c) =
      fun a b => c.cochain (φ.unop.toOrderHom a) (φ.unop.toOrderHom b) :=
  ThickCell.cochain_push (f := (P.restrictIso φ ⟨T⟩).inv) rfl _

theorem up_even_pull (φ : m ⟶ n) (T : L.Tower m) (c : ThickCell (P.enlarge (T.obj 0))) :
    ULift.up (ThickCell.even (P.thickCells.unsigned.pull φ (X := T) c)) =
      (evenCells superLines.line).push ((L.restrict φ).inv.app (T.obj 0))
        ((evenCells superLines.line).pull φ (X := (L.functor m).obj (T.obj 0)) ⟨c.even⟩) :=
  ThickCell.up_even_push (f := (P.restrictIso φ ⟨T⟩).inv) rfl _

/-- The even cells of the second contexts. -/
def evenPart : P.thickCells.unsigned.Map ((bottomCells L).comap L.shift) where
  app {n} (T : L.Tower n) (c : ThickCell (P.enlarge (T.obj 0))) :=
    (evenCells superLines.line).push (T.iso 0).hom ⟨c.even⟩
  push {n} (S T : L.Tower n) (f : S ⟶ T) (c : ThickCell (P.enlarge (S.obj 0))) := by
    refine (congrArg _ (P.up_even_push f c)).trans ?_
    refine ((evenCells _).push_comp _ _ _).symm.trans (Eq.trans ?_ ((evenCells _).push_comp _ _ _))
    exact congrArg ((evenCells _).push · _) (Iso.hom_inv_id_assoc _ _).symm
  pull {m n} φ (T : L.Tower m) (c : ThickCell (P.enlarge (T.obj 0))) := by
    refine (congrArg _ (P.up_even_pull φ T c)).trans ?_
    refine ((evenCells _).push_comp _ _ _).symm.trans ?_
    refine Eq.trans ?_ ((evenCells _).pull_push φ _ _).symm
    exact congrArg ((evenCells _).push · _) ((L.restrict φ).inv_hom_id_app_assoc _ _)

/-- Even cells of the second contexts, with the trivial cochain. -/
def sectionCell (T : L.Tower n) (c : ((bottomCells L).comap L.shift).cells T) :
    ThickCell (P.enlarge (T.obj 0)) :=
  ⟨0, ((evenCells superLines.line).push (T.iso 0).inv c).down⟩

theorem sectionCell_push {S T : L.Tower n} (f : S ⟶ T)
    (c : ((bottomCells L).comap L.shift).cells S) :
    P.sectionCell T (((bottomCells L).comap L.shift).push f c) =
      P.thickCells.unsigned.push f (P.sectionCell S c) := by
  refine ThickCell.ext (P.cochain_push f (P.sectionCell S c)).symm (ULift.up_injective ?_)
  refine Eq.trans ?_ (P.up_even_push f _).symm
  refine ((evenCells _).push_comp _ _ _).symm.trans (Eq.trans ?_ ((evenCells _).push_comp _ _ _))
  refine congrArg ((evenCells _).push · _) ?_
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  exact (Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (Iso.hom_inv_id _)).trans (Category.comp_id _))

theorem sectionCell_pull (φ : m ⟶ n) (T : L.Tower m)
    (c : ((bottomCells L).comap L.shift).cells T) :
    P.sectionCell (T.restrict φ) (((bottomCells L).comap L.shift).pull φ (X := T) c) =
      P.thickCells.unsigned.pull φ (X := T) (P.sectionCell T c) := by
  refine ThickCell.ext (P.cochain_pull φ T (P.sectionCell T c)).symm (ULift.up_injective ?_)
  refine Eq.trans ?_ (P.up_even_pull φ T _).symm
  refine Eq.trans ?_ (congrArg ((evenCells _).push _)
    ((evenCells superLines.line).pull_push φ (T.iso 0).inv c)).symm
  exact (evenCells _).push_comp _ _ _

/-- Even cells of the second contexts, with the trivial cochain, as a map of cells. -/
def evenSection : ((bottomCells L).comap L.shift).Map P.thickCells.unsigned where
  app {_} (T : L.Tower _) c := P.sectionCell T c
  push f c := P.sectionCell_push f c
  pull φ (T : L.Tower _) c := P.sectionCell_pull φ T c

theorem evenPart_evenSection (T : L.Tower n) (c : ((bottomCells L).comap L.shift).cells T) :
    P.evenPart.app (P.evenSection.app c) = c := by
  refine ((evenCells _).push_comp _ _ _).symm.trans ?_
  exact (congrArg ((evenCells _).push · _) (Iso.inv_hom_id _)).trans ((evenCells _).push_id _)

/-- The classes of thick cells of towers. -/
abbrev classOf : P.thickCells.Map ((objectClasses w).pullback P.toPseudofunctor) :=
  StatementNotions.classOf.pullback P.toPseudofunctor

include P in
/-- The two maps from the enlargement of the first context to that of the second one agree on the
classes of even cells. -/
theorem classes_push_eq (T : L.Tower n)
    (c : (evenCells superLines.line).cells ((L.functor n).obj (T.obj 0))) :
    ((evenCells _).push ((L.functor n).map (base T.toTail)) c).down.classes =
      ((evenCells _).push ((T.iso 0).hom ≫ (L.unit n).app (T.obj 1)) c).down.classes := by
  refine ObjectClasses.map_eq_map (P.enlarge (T.obj 0)).areSigns (P.enlarge (T.obj 1)).areSigns
    ((L.functor n).map (base T.toTail)).1.2
    ((T.iso 0).hom ≫ (L.unit n).app (T.obj 1)).1.2
    ((L.unit n).app (T.obj 0)).1.1.functor ?_ (T.obj 0).2.2 c.down.classes
  have h := ((L.unit n).naturality (base T.toTail)).symm.trans
    (Category.assoc ((L.unit n).app (T.obj 0)) (T.iso 0).hom ((L.unit n).app (T.obj 1)))
  exact congrArg (fun f : T.obj 0 ⟶ (L.functor n).obj (T.obj 1) => f.1.1.functor) h

/-- **The classes of thick cells in the second enlargement** do not depend on the map to it. -/
theorem classOf_enlargement (T : L.Tower n) (c : ThickCell (P.enlarge (T.obj 0))) :
    ((objectClasses w).pullback P.toPseudofunctor).unsigned.push (unitAt L.shiftUnit T)
        (P.classOf.unsigned.app (X := T) c) =
      P.classOf.unsigned.app (P.evenSection.app ((bottomCells L).push (unitAt L.shiftUnit _)
        (P.evenPart.app (X := T) c))) := by
  let E := evenCells superLines.line
  let g (c : E.cells ((L.functor n).obj (T.obj 1))) : ULift.{1} (ObjectClasses
    (centralOf ((L.functor n).obj (T.obj 1))).toGrayCat) := ⟨c.down.classes⟩
  refine Eq.trans (b := g (E.push (P.map (base T.toTail) 0) ⟨c.even⟩))
    rfl ?_
  refine (congrArg (fun f => g (E.push f ⟨c.even⟩)) (P.map_zero _)).trans ?_
  refine (congrArg ULift.up (P.classes_push_eq T ⟨c.even⟩)).trans (congrArg g ?_)
  refine (E.push_comp _ _ _).trans (Eq.symm ?_)
  refine (E.push_comp _ _ _).symm.trans (congrArg (E.push · _) ?_)
  exact (Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (Iso.hom_inv_id _)).trans (Category.comp_id _))

end EnlargedPassages

end StatementNotions
