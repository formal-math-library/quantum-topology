import Canon.Lemmas.MainEquivalence.Commutators.ModuleActions
import Canon.Lemmas.SatakeTheory.Tori.Orbit.FurtherColour

/-!
# Colours acting at marked labels

A colour acts on a module whose labels are marked among those of the colour.  The operators and the
operations are natural in the labels of the colour.

## Main definitions

* `SatakeTheory.PlainOperator.besideLabels`: colours beside a module with labels.
* `SatakeTheory.NewLabels.besideMarked`: the colours beside a module with marked labels.
* `SatakeTheory.NewLabels.actMarked`: they act, at the same labels.
-/

universe w u

open CategoryTheory LanglandsStatement SatakeTheory.ModuleFibre SatakeTheory.MainEquivalence
open LanglandsTheory.RanTuples (wholeObj)
open LanglandsStatement.HeckeActionOperad (ofPoints colourDiagonal)

noncomputable section

namespace SatakeTheory

/-- Colours beside a module with `s` labels. -/
@[simps obj]
def PlainOperator.besideLabels (s : ℕ) : FactorisationOperad.{w} ⥤ PlainOperator.{w} where
  obj P := ⟨P, s⟩
  map f := ofPoints f id
  map_id _ := HeckeActionOperad.Hom.ext_of rfl (funext fun i => Fin.elim0 i) (fun _ => rfl) rfl
    fun _ _ => Iff.rfl
  map_comp {P Q R} f g := by
    have h (a) : HeckeActionOperad.compAct (ofPoints f (id : Fin s → Fin s)) (ofPoints g id) a =
        none := by
      rcases h : f.index a with _ | b
      · exact HeckeActionOperad.compAct_of_none (ofPoints f id) (ofPoints g id) h
      · exact HeckeActionOperad.compAct_of_index (ofPoints f id) (ofPoints g id) h
    refine HeckeActionOperad.Hom.ext_of rfl (funext fun i => Fin.elim0 i) (fun a => (h a).symm) rfl
      fun a a' => ⟨fun h => h.elim, fun h' => ?_⟩
    have hs := h'.1.1
    rw [h a] at hs
    exact nomatch hs

/-- The colour acts at the given labels. -/
theorem MainEquivalence.act_actAt {r s t : ℕ} (e : Fin (r + 1) → Fin t) (l : Fin s → Fin t)
    (a : Fin 1) : HeckeActionOperad.Hom.act (actAt.{u} e l) a = some e :=
  HeckeActionOperad.compAct_of_index (relabelModule _ l) (colourAction r e) (a := a) (b := a) rfl

namespace NewLabels

/-- The labels without their marks. -/
@[simps obj]
def forgetMarks (s : ℕ) : NewLabels.{w} s ⥤ NewLabels.{w} 0 where
  obj Q := ⟨Q.card, Fin.elim0⟩
  map {Q Q'} f := (⟨Hom.label (X := Q) (Y := Q') f, Hom.surjective f, fun i => i.elim0⟩ :
    Hom (⟨Q.card, Fin.elim0⟩ : NewLabels.{w} 0) ⟨Q'.card, Fin.elim0⟩)

/-- The colours with given labels, beside a module whose labels are marked among them. -/
abbrev besideMarked (s : ℕ) : NewLabels.{w} s ⥤ PlainOperator.{w} :=
  forgetMarks s ⋙ colour ⋙ PlainOperator.besideLabels s

/-- The colour acts on the module, at the same labels. -/
def actMarked (s : ℕ) : besideMarked.{u + 1} s ⟶
    over (PlainOperator.moduleObject s) ⋙ LabelledOperator.relabel where
  app Q := actAt id Q.label
  naturality Q Q' f := by
    refine LanglandsTheory.hom_moduleObject_ext rfl (fun (a : Fin 1) => ?_)
      (funext fun i => (Hom.comm f i).symm) fun (a : Fin 1) a' _ _ => Subsingleton.elim a a'
    refine (HeckeActionOperad.compAct_of_index ((besideMarked s).map f) (actAt id Q'.label)
      (a := a) (b := (0 : Fin 1)) rfl).trans ?_
    refine Eq.trans ?_ (HeckeActionOperad.compAct_of_none (actAt id Q.label)
      ((over (PlainOperator.moduleObject s) ⋙ LabelledOperator.relabel).map f) (a := a) rfl).symm
    exact (congrArg (Option.map _) (act_actAt id Q'.label 0)).trans (congrArg (Option.map
      fun (l : Fin (Q.card + 1) → Fin (Q.card + 1)) i => Hom.label (X := Q) (Y := Q') f (l i))
        (act_actAt id Q.label a)).symm

end NewLabels

end SatakeTheory

end
