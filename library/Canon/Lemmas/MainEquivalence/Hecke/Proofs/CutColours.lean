import Canon.Lemmas.LanglandsTheory.HeckeSteps.Steps
import Canon.Lemmas.MainEquivalence.Hecke.ActingColours

/-!
# Cutting an operation after one of the colours that act

An operation of Hecke actions is cut after one of the colours that act in it.  When the other
colours are forgotten, the first part is the action of this colour after that of the colours before
it.

## Main results

* `SatakeTheory.MainEquivalence.KeepsLetter.isKeptColour`: maps that keep one colour.
* `SatakeTheory.MainEquivalence.KeepsLetter.exists_cut`: operations are cut.
-/

universe w

open CategoryTheory LanglandsStatement LanglandsStatement.HeckeActionOperad
open LanglandsTheory.HeckeSteps (IsKeptColour)
open SatakeTheory.ModuleFibre (colourAction)

noncomputable section

namespace SatakeTheory.MainEquivalence.KeepsLetter

/-- The other colours are forgotten. -/
theorem index_eq_none {C : FactorisationOperad.{w}} {n : ℕ} {s : C ⟶ (heckeObject n).points}
    {i x : Fin C.index.card} (h : KeepsLetter s i) (hx : x ≠ i) : s.index x = none :=
  Option.eq_none_iff_forall_ne_some.2 fun (j : Fin 1) hj =>
    hx ((h.index_eq_some x).1 (hj.trans (congrArg some (Subsingleton.elim j 0))))

variable {Y : PlainOperator.{w}} {n : ℕ} {i : Fin Y.points.index.card}

/-- The colour is kept beside a module, also if other colours act. -/
theorem isKeptColour {m : ℕ} {p : Y ⟶ (⟨(heckeObject n).points, m⟩ : PlainOperator.{w})}
    (h : KeepsLetter (PlainOperator.colours.map p) i) : IsKeptColour p (0 : Fin 1) :=
  have hi := (h.index_eq_some i).2 rfl
  ⟨i, h.index_eq_some, h.isHecke, hi, h.bijective hi, fun _ _ _ => trivial⟩

/-- **An operation is cut** after one of the colours that act. -/
theorem exists_cut {s : Y.points ⟶ (heckeObject n).points} (hs : KeepsLetter s i)
    {Z : HeckeActionOperad.{w}} (p : Y.operator ⟶ Z) (hi : (p.act i).isSome) :
    ∃ (Y' : PlainOperator.{w}) (b : Y ⟶ Y') (d : Y'.operator ⟶ Z)
      (q : Y ⟶ (⟨(heckeObject n).points, Y'.size⟩ : PlainOperator.{w}))
      (e : Fin (n + 1) → Fin Y'.size), (HeckeActionOperad.Hom.act b i).isSome ∧
        PlainOperator.toHecke.map b ≫ d = p ∧ PlainOperator.colours.map q = s ∧
          b ≫ Y'.toModule = q ≫ (colourAction n e : (⟨(heckeObject n).points, Y'.size⟩ :
            PlainOperator.{w}) ⟶ PlainOperator.moduleObject Y'.size) := by
  let S : Set (Fin Y.points.index.card) := {x | IsActingHecke p.act x ∧ (x = i ∨ p.before x i)}
  have h : IsUpTo p S i := fun _ => Iff.rfl
  obtain ⟨e, he⟩ := h.exists_comp_colourAction hi hs fun x hx => hs.index_eq_none hx.2
  refine ⟨_, actingOn p S (eraseColours S) _, laterHom p S fun x hx => hx.1.1, _, e, ?_,
    actingOn_laterHom p S _ fun x hx y hy hy' => h.before hx hy hy', rfl, he⟩
  rwa [act_actingOn_of_mem p _ _ ((h i).2 ⟨⟨hi, hs.isHecke⟩, Or.inl rfl⟩)]

end SatakeTheory.MainEquivalence.KeepsLetter

end
