import Canon.Lemmas.SatakeTheory.Existence.Exchange.Tuples

/-!
# Operations on colours with one label

The colours with one label are of base kind or of Hecke kind.  An operation between tuples of such
colours that orders its Hecke inputs by position is a partial map of positions.

## Main definitions and results

* `SatakeTheory.kinds ε`: a tuple of colours with one label, of given kinds.
* `SatakeTheory.kindsMap`: an operation between them.
* `SatakeTheory.kindsMap_comp`: composites of operations that keep the order.
-/

universe w

open CategoryTheory InfinityCat LanglandsStatement FactorisationOperad

namespace SatakeTheory

variable {m n p : ℕ} {ε : Fin m → Bool} {δ : Fin n → Bool} {ζ : Fin p → Bool}

/-- A tuple of colours with one label, each of Hecke kind or of base kind. -/
abbrev kinds (ε : Fin m → Bool) : FactorisationOperad.{w} where
  index := FinPtd.of m
  colour i := FactorisationColour.whole 0 (ε i)

/-- A partial map of positions is an operation when over a base colour lie only base colours and
over a Hecke colour there is one. -/
structure IsKindsMap (ε : Fin m → Bool) (δ : Fin n → Bool) (u : Fin m → Option (Fin n)) : Prop where
  isBase : ∀ a b, u a = some b → δ b = false → ε a = false
  exists_hecke : ∀ b, δ b = true → ∃ a, u a = some b ∧ ε a = true

/-- The operation of a partial map of positions: the Hecke colours over one output are ordered by
their positions. -/
def kindsMap (u : Fin m → Option (Fin n)) (hu : IsKindsMap ε δ u) :
    kinds.{w} ε ⟶ kinds δ where
  index := u
  label _ _ _ _ := (0 : Fin 1)
  reflects _ _ _ _ _ _ := trivial
  isHecke_eq_false := hu.isBase
  exists_eq_label b hb _ := by
    obtain ⟨a, ha, ha'⟩ := hu.exists_hecke b hb
    exact ⟨a, ha, (0 : Fin 1), ha', Subsingleton.elim (α := Fin 1) _ _⟩
  before b _ a a' := (ε a = true ∧ u a = some b) ∧ (ε a' = true ∧ u a' = some b) ∧ a.val < a'.val
  before_congr _ _ _ _ := rfl
  meets_of_before _ _ _ _ h := ⟨⟨h.1.1, h.1.2, (0 : Fin 1), trivial⟩, h.2.1.1, h.2.1.2, (0 : Fin 1),
    trivial⟩
  acyclic a h := by
    suffices ∀ x y : Fin m, Relation.TransGen (fun a a' : Fin m => ∃ (b : Fin n) (_ : Fin 1),
        (ε a = true ∧ u a = some b) ∧ (ε a' = true ∧ u a' = some b) ∧ a.val < a'.val) x y →
          x.val < y.val from lt_irrefl _ (this a a h)
    intro x y h
    induction h with
    | single h => exact h.choose_spec.choose_spec.2.2
    | tail _ h ih => exact ih.trans h.choose_spec.choose_spec.2.2
  before_trans _ _ _ _ _ h h' := ⟨h.1, h'.2.1, h.2.2.trans h'.2.2⟩
  before_total _ _ a a' h h' hne := (lt_or_gt_of_ne fun e => hne (Fin.ext e)).imp
    (fun e => ⟨⟨h.1, h.2.choose⟩, ⟨h'.1, h'.2.choose⟩, e⟩)
    fun e => ⟨⟨h'.1, h'.2.choose⟩, ⟨h.1, h.2.choose⟩, e⟩

/-- The Hecke colours are ordered by position. -/
theorem isOrderedBy_kindsMap (u : Fin m → Option (Fin n)) (hu : IsKindsMap ε δ u) :
    IsOrderedBy (kindsMap.{w} u hu) (fun a : Fin m => a.val) := fun _ _ _ _ =>
  ⟨fun h => ⟨⟨h.1.1, h.1.2, (0 : Fin 1), trivial⟩, ⟨h.2.1.1, h.2.1.2, (0 : Fin 1), trivial⟩, h.2.2⟩,
    fun h => ⟨⟨h.1.1, h.1.2.choose⟩, ⟨h.2.1.1, h.2.1.2.choose⟩, h.2.2⟩⟩

/-- **Operations that keep the order of the Hecke colours** compose as the maps of positions. -/
theorem kindsMap_comp {u : Fin m → Option (Fin n)} (hu : IsKindsMap ε δ u)
    {v : Fin n → Option (Fin p)} (hv : IsKindsMap δ ζ v) {w' : Fin m → Option (Fin p)}
    (hw : IsKindsMap ε ζ w') (h : ∀ a, w' a = (u a).bind v)
    (hm : ∀ a a' b b', ε a = true → ε a' = true → u a = some b → u a' = some b' → a < a' →
      b ≤ b') : kindsMap.{w} u hu ≫ kindsMap v hv = kindsMap w' hw := by
  refine hom_ext_of_meets (fun a => (h a).symm)
    (fun _ _ _ _ _ => Subsingleton.elim (α := Fin 1) _ _)
    (r := fun _ a a' => (ε a = true ∧ ε a' = true) ∧ ∃ b b', u a = some b ∧ u a' = some b' ∧
      (b.val < b'.val ∨ b = b' ∧ a.val < a'.val))
    (s := fun _ a a' => (ε a = true ∧ ε a' = true) ∧ a.val < a'.val)
    (fun c j a a' => ?_) (fun c j a a' => ?_) fun a a' c hc hc' => ?_
  · rw [(isOrderedBy_kindsMap u hu).before_comp_iff (isOrderedBy_kindsMap v hv)]
    exact ⟨fun h => ⟨h.1, h.2.1, ⟨h.1.1, h.2.1.1⟩, h.2.2⟩, fun h => ⟨h.1, h.2.1, h.2.2.2⟩⟩
  · rw [isOrderedBy_kindsMap w' hw]
    exact ⟨fun h => ⟨h.1, h.2.1, ⟨h.1.1, h.2.1.1⟩, h.2.2⟩, fun h => ⟨h.1, h.2.1, h.2.2.2⟩⟩
  · refine and_congr_right fun hε => ?_
    constructor
    · rintro ⟨b, b', hb, hb', h | ⟨-, h⟩⟩
      · refine lt_of_not_ge fun h' => ?_
        rcases h'.eq_or_lt with e | e
        · obtain rfl : a' = a := Fin.ext e
          obtain rfl := Option.some_injective _ (hb.symm.trans hb')
          exact lt_irrefl _ h
        · exact (hm a' a b' b hε.2 hε.1 hb' hb e).not_gt h
      · exact h
    · intro e
      obtain ⟨b, hb, -⟩ := exists_of_comp_eq_some hc
      obtain ⟨b', hb', -⟩ := exists_of_comp_eq_some hc'
      exact ⟨b, b', hb, hb', (hm a a' b b' hε.1 hε.2 hb hb' e).lt_or_eq.imp_right fun h => ⟨h, e⟩⟩

end SatakeTheory
