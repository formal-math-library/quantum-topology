import Canon.LanglandsStatement.HeckeActionOperad.ScalarPart
import Canon.Lemmas.SatakeTheory.Tori.Scalars.AddLabel

/-!
# Base colours alone

A tuple of scalars is a tuple of base colours with one label each.  When the scalars of an operator
are treated as base colours, forgetting all others leaves these.

## Main definitions

* `SatakeTheory.constantColours`: the base colours of a tuple of scalars.
* `SatakeTheory.dropColours`: all colours are forgotten except those that stand for scalars.
-/

universe w

open CategoryTheory InfinityCat LanglandsStatement LanglandsStatement.HeckeActionOperad

noncomputable section

namespace SatakeTheory

/-- **Base colours with one label**, one for each position. -/
def constantColours : FinPtd.{w} ⥤ FactorisationOperad.{w} where
  obj n := ⟨n, fun _ => FactorisationColour.whole 0 false⟩
  map f :=
    { index := f
      label := fun _ _ _ i => i
      reflects := fun _ _ _ _ _ _ => trivial
      isHecke_eq_false := fun _ _ _ _ => rfl
      exists_eq_label := fun _ h => nomatch h
      before := fun _ _ _ _ => False
      before_congr := fun _ _ _ _ => rfl
      meets_of_before := fun _ _ _ _ h => h.elim
      acyclic := fun _ h =>
        (Relation.TransGen.head'_iff.1 h).elim fun _ hs => hs.1.elim fun _ ⟨_, h⟩ => h
      before_trans := fun _ _ _ _ _ h => h.elim
      before_total := fun _ _ _ _ h => nomatch h.1 }
  map_id _ := factorisation_hom_ext rfl (fun _ _ _ _ _ => Subsingleton.elim (α := Fin 1) _ _)
    fun _ _ _ _ _ _ h => h.elim
  map_comp _ _ := factorisation_hom_ext rfl (fun _ _ _ _ _ => Subsingleton.elim (α := Fin 1) _ _)
    fun _ _ _ _ _ _ h => h.elim

namespace WithBase

variable (P Q : FactorisationOperad.{w}) (s t : ℕ)

/-- The position of a further base colour. -/
def dropped : Fin (P.index.card + s) → Option (Fin s) :=
  Fin.addCases (fun _ => none) some

variable {P s}

lemma dropped_left (a : Fin P.index.card) : dropped P s (Fin.castAdd s a) = none :=
  Fin.addCases_left a

lemma dropped_right (i : Fin s) : dropped P s (Fin.natAdd _ i) = some i :=
  Fin.addCases_right i

lemma dropped_eq {a : Fin (P.index.card + s)} {i : Fin s} (h : dropped P s a = some i) :
    Fin.natAdd _ i = a := by
  induction a using Fin.addCases with
  | left a => exact nomatch (dropped_left a).symm.trans h
  | right j => rw [Option.some_injective _ ((dropped_right j).symm.trans h)]

variable (P s)

/-- The other colours are forgotten. -/
def drop : withBase P s ⟶ constantColours.obj (FinPtd.of s) :=
  partialMap (dropped P s) (fun _ i h => (congrArg _ (dropped_eq h).symm).trans (colour_right i))
    (fun _ _ _ h h' => (dropped_eq h).symm.trans (dropped_eq h')) fun _ h => nomatch h

variable {P Q s t}

/-- Maps of colours where all but the further base colours are forgotten. -/
lemma comp_drop (F : P ⟶ Q) (σ : Fin s → Option (Fin t)) :
    withBaseMap F σ ≫ drop Q t =
      drop P s ≫ constantColours.map (X := FinPtd.of s) (Y := FinPtd.of t) σ := by
  refine factorisation_hom_ext (funext fun a => ?_)
    (fun _ _ _ _ _ => Subsingleton.elim (α := Fin 1) _ _) fun b j a a' ha _ _ => ?_
  · change (index F σ a).bind (dropped Q t) = (dropped P s a).bind σ
    induction a using Fin.addCases with
    | left a =>
      rw [index_left, dropped_left]
      rcases F.index a with _ | b
      · rfl
      · exact dropped_left b
    | right i =>
      rw [index_right, dropped_right]
      rcases h : σ i with _ | j
      · exact h.symm
      · exact (dropped_right j).trans h.symm
  · exact nomatch ((drop P s ≫ constantColours.map (X := FinPtd.of s) (Y := FinPtd.of t)
      σ).isHecke_eq_false a b ha.2.1 rfl).symm.trans ha.1

end WithBase

/-- **All colours are forgotten except those that stand for scalars.** -/
def dropColours : scalarsAsColours.{w} ⋙ PlainOperator.colours ⟶ scalarPart ⋙ constantColours where
  app X := WithBase.drop X.points X.scalars.card
  naturality _ _ f := WithBase.comp_drop (Hom.points f) (ScalarsAsColours.scalars f)

end SatakeTheory
