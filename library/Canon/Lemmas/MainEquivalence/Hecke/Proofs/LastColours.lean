import Canon.Lemmas.MainEquivalence.Hecke.Proofs.CutColours
import Canon.Lemmas.SatakeTheory.ModuleFibre.Pairs.Actions

/-!
# The last colour that acts

If one colour is kept and then acts, it is the last colour that does so.  Then the operation is
known from the part up to this colour, and the operation determines how the colour acts and which
colours act before it.

## Main results

* `SatakeTheory.MainEquivalence.IsUpTo.laterHom_eq_toModule`: what comes after the last colour forgets
  the other colours.
* `SatakeTheory.MainEquivalence.KeepsLetter.eq_of_comp_colourAction`: the last colour is known from
  the operation.
-/

universe w

open CategoryTheory LanglandsStatement LanglandsStatement.HeckeActionOperad
open SatakeTheory.ModuleFibre (colourAction relabelModule)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {Y : PlainOperator.{w}} {Z : HeckeActionOperad.{w}} {n m : ℕ}
  {i : Fin Y.points.index.card} {S : Set (Fin Y.points.index.card)}
  {g g' : Y ⟶ (⟨(heckeObject n).points, m⟩ : PlainOperator.{w})}
  {v : (⟨(heckeObject n).points, m⟩ : PlainOperator.{w}).operator ⟶ Z}

/-- Nothing acts after the last colour. -/
theorem IsUpTo.mem_of_isSome (hY : ∀ x, (Y.points.colour x).isHecke = true)
    (hg : KeepsLetter (PlainOperator.colours.map g) i) (hv : (v.act (0 : Fin 1)).isSome)
    (h : IsUpTo (PlainOperator.toHecke.map g ≫ v) S i) {x : Fin Y.points.index.card}
    (hx : ((PlainOperator.toHecke.map g ≫ v).act x).isSome) : x ∈ S := by
  let g' : Y.operator ⟶ (⟨(heckeObject n).points, m⟩ : PlainOperator.{w}).operator := g
  have hi : g'.points.index i = some (0 : Fin 1) := (hg.index_eq_some i).2 rfl
  refine (h x).2 ⟨⟨hx, hY x⟩, ?_⟩
  obtain hx' | ⟨b, hb, -⟩ := (isSome_compAct g' v x).1 hx
  · exact Or.inr ⟨⟨hx, hY x⟩, ⟨(isSome_compAct g' v i).2 (Or.inr ⟨_, hi, hv⟩), hY i⟩,
      Or.inr (Or.inl ⟨hx', not_isSome_act g' hi⟩)⟩
  · exact Or.inl ((hg.index_eq_some x).1 (hb.trans (congrArg some
      (Subsingleton.elim (α := Fin 1) b _))))

/-- So what comes after it forgets the other colours. -/
theorem IsUpTo.laterHom_eq_toModule (hY : ∀ x, (Y.points.colour x).isHecke = true)
    (hg : KeepsLetter (PlainOperator.colours.map g) i) {e : Fin (n + 1) → Fin m}
    (h : IsUpTo (PlainOperator.toHecke.map g ≫ colourAction n e) S i) (hS) :
    laterHom (PlainOperator.toHecke.map g ≫ colourAction n e) S hS =
      PlainOperator.toHecke.map (⟨laterColours S, m⟩ : PlainOperator.{w}).toModule := by
  have key (x) : (laterHom (PlainOperator.toHecke.map g ≫ colourAction n e) S hS).act x = none := by
    by_cases hx : x ∈ S
    · exact if_pos hx
    · exact (if_neg hx).trans (Option.not_isSome_iff_eq_none.1 fun hx' =>
        hx (h.mem_of_isSome hY hg rfl hx'))
  exact LanglandsTheory.hom_moduleObject_ext rfl key rfl fun x _ hx =>
    nomatch (congrArg Option.isSome (key x)).symm.trans hx

/-- **The last colour is known from the operation**, and so are those before it. -/
theorem KeepsLetter.eq_of_comp_colourAction (hY : ∀ x, (Y.points.colour x).isHecke = true)
    (hg : KeepsLetter (PlainOperator.colours.map g) i)
    (hg' : PlainOperator.colours.map g' = PlainOperator.colours.map g) {e e' : Fin (n + 1) → Fin m}
    (h : PlainOperator.toHecke.map g ≫ colourAction n e =
      PlainOperator.toHecke.map g' ≫ colourAction n e') : g = g' ∧ e = e' := by
  let p := PlainOperator.toHecke.map g ≫ colourAction n e
  let S : Set (Fin Y.points.index.card) := {x | IsActingHecke p.act x ∧ (x = i ∨ p.before x i)}
  have hr {f : Y ⟶ (⟨(heckeObject n).points, m⟩ : PlainOperator.{w})} :
      f ≫ (relabelModule (heckeObject.{w} n).points id :
        (⟨(heckeObject n).points, m⟩ : PlainOperator.{w}) ⟶ ⟨(heckeObject n).points, m⟩) = f :=
    (congrArg (f ≫ ·) (ModuleFibre.relabelModule_id _ _)).trans (Category.comp_id f)
  have hS : IsUpTo (PlainOperator.toHecke.map g ≫ colourAction n e) S i := fun _ => Iff.rfl
  have ht : ∀ x ∈ S \ {i}, FactorisationOperad.Hom.index (PlainOperator.colours.map g) x = none :=
    fun x hx => hg.index_eq_none hx.2
  have r := hS.actingOn_eq hY rfl hg rfl ht
  have r' := (h ▸ hS : IsUpTo (PlainOperator.toHecke.map g' ≫ colourAction n e') S i).actingOn_eq hY
    hg' hg rfl ht
  have e₀ : g = g' := hr.symm.trans (r.symm.trans ((congrArg (fun p : Y.operator ⟶ _ =>
    actingOn p (S \ {i}) _ ht) h).trans (r'.trans hr)))
  subst e₀
  refine ⟨rfl, funext fun j => ?_⟩
  have hi := (hg.index_eq_some i).2 rfl
  obtain ⟨x, rfl⟩ := (hg.bijective hi).2 j
  let f : Y.operator ⟶ (⟨(heckeObject n).points, m⟩ : PlainOperator.{w}).operator := g
  exact congrFun (Option.some_injective _ ((compAct_of_index f (colourAction n e) hi).symm.trans
    ((congrArg (fun p : Y.operator ⟶ _ => p.act i) h).trans
      (compAct_of_index f (colourAction n e') hi)))) x

end SatakeTheory.MainEquivalence

end
