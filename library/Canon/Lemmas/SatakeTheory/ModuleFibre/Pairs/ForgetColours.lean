import Canon.Lemmas.SatakeTheory.ModuleFibre.ColourActions

/-!
# Forgetting the colours beside the module

## Main definitions and results

* `SatakeTheory.ModuleFibre.forgetColours`: all colours are forgotten.
* `SatakeTheory.ModuleFibre.ofPoints_comp_forgetColours`: it is natural in colours and labels.
-/

universe w

open CategoryTheory InfinityCat LanglandsStatement LanglandsStatement.HeckeActionOperad
  LanglandsTheory

namespace SatakeTheory.ModuleFibre

/-- All colours are forgotten. -/
def forgetAll (P : FactorisationOperad.{w}) :
    P ⟶ (⟨FinPtd.of 0, Fin.elim0⟩ : FactorisationOperad.{w}) where
  index _ := none
  label _ _ h := nomatch h
  reflects _ _ h := nomatch h
  isHecke_eq_false _ _ h := nomatch h
  exists_eq_label b := Fin.elim0 b
  before b := Fin.elim0 b
  before_congr b := Fin.elim0 b
  meets_of_before b := Fin.elim0 b
  acyclic _ h := (Relation.TransGen.head'_iff.1 h).elim fun _ hs => Fin.elim0 hs.1.choose
  before_trans b := Fin.elim0 b
  before_total b := Fin.elim0 b

/-- All colours beside the module are forgotten. -/
def forgetColours (P : FactorisationOperad.{w}) (s : ℕ) : withModule P s ⟶ moduleObject s :=
  ofPoints (forgetAll P) id

/-- A map of colours and labels followed by forgetting the colours. -/
theorem ofPoints_comp_forgetColours {P Q : FactorisationOperad.{w}} (f : P ⟶ Q) {s t : ℕ}
    (l : Fin s → Fin t) :
    ofPoints f l ≫ forgetColours Q t = forgetColours P s ≫ relabelModule _ l := by
  have h : ∀ a, ((ofPoints f l ≫ forgetColours Q t).act a) = none := fun a => by
    refine Option.not_isSome_iff_eq_none.1 fun ha => ?_
    rcases (isSome_compAct (ofPoints f l) (forgetColours Q t) a).1 ha with h | ⟨b, -, h⟩
    · exact nomatch h
    · exact nomatch h
  exact hom_moduleObject_ext rfl (fun a => (h a).trans
    (compAct_of_none (forgetColours P s) (relabelModule _ l) (a := a) rfl).symm) rfl
      fun a _ ha => nomatch (congrArg Option.isSome (h a)).symm.trans ha

end SatakeTheory.ModuleFibre
