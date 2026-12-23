import Canon.Lemmas.SatakeTheory.Existence.JoinedSteps

/-!
# Maps of tuples and their numbers of labels

Every label of Hecke kind of the target of a map of tuples is reached from one of the source.  So
there are at most as many of them, and less if two labels of the source go to one; there are as many
if the map orders no steps and forgets none, and the steps have one label each.

## Main results

* `SatakeTheory.labelCount_le`, `SatakeTheory.labelCount_lt`, `SatakeTheory.labelCount_le_of_isOrderless`
-/

universe w

open CategoryTheory LanglandsStatement FactorisationOperad

namespace SatakeTheory

variable {X Y : FactorisationOperad.{w}} (f : X ⟶ Y)

/-- A label goes to another. -/
def GoesTo (x : HeckeLabel X) (y : HeckeLabel Y) : Prop :=
  ∃ h : f.index x.1.1 = some y.1.1, f.label x.1.1 y.1.1 h x.2 = y.2

variable {f}

/-- A label goes to one label. -/
theorem GoesTo.unique {x : HeckeLabel X} {y y' : HeckeLabel Y} (h : GoesTo f x y)
    (h' : GoesTo f x y') : y = y' := by
  obtain ⟨⟨b, hb⟩, j⟩ := y
  obtain ⟨⟨b', hb'⟩, j'⟩ := y'
  obtain ⟨hi, hj⟩ := h
  obtain ⟨hi', hj'⟩ := h'
  obtain rfl : b = b' := Option.some_injective _ (hi.symm.trans hi')
  exact congrArg _ (hj.symm.trans hj')

variable (f)

include f

/-- Every label is reached. -/
theorem exists_goesTo (y : HeckeLabel Y) : ∃ x, GoesTo f x y := by
  obtain ⟨⟨b, hb⟩, j⟩ := y
  obtain ⟨a, h, i, ha, hi⟩ := f.exists_eq_label b hb j
  exact ⟨⟨⟨a, ha⟩, i⟩, h, hi⟩

/-- The target of a map has at most as many labels of Hecke kind as the source. -/
theorem labelCount_le : labelCount Y ≤ labelCount X := by
  choose φ hφ using exists_goesTo f
  exact Fintype.card_le_of_injective φ fun y y' h => (hφ y).unique (h ▸ hφ y')

variable {f}

/-- It has less if two labels go to one. -/
theorem labelCount_lt {x x' : HeckeLabel X} {y : HeckeLabel Y} (h : GoesTo f x y)
    (h' : GoesTo f x' y) (hne : x ≠ x') : labelCount Y < labelCount X := by
  choose φ hφ using exists_goesTo f
  refine Fintype.card_lt_of_injective_not_surjective φ
    (fun y y' h => (hφ y).unique (h ▸ hφ y')) fun hs => hne ?_
  obtain ⟨z, rfl⟩ := hs x
  obtain ⟨z', rfl⟩ := hs x'
  rw [(hφ z).unique h, (hφ z').unique h']

variable (f)

/-- It has as many if no steps are ordered or forgotten, and each has one label. -/
theorem labelCount_le_of_isOrderless (hX : HasSingleSteps X) (hf : IsOrderless f)
    (hn : ∀ a, (X.colour a).isHecke = true → f.index a ≠ none) : labelCount X ≤ labelCount Y := by
  have h : ∀ x : HeckeLabel X, ∃ y, GoesTo f x y := fun ⟨⟨a, ha⟩, i⟩ => by
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 (hn a ha)
    exact ⟨⟨⟨b, f.hecke_of_meets hb ha⟩, f.label a b hb i⟩, hb, rfl⟩
  choose φ hφ using h
  refine Fintype.card_le_of_injective φ fun x x' h => ?_
  have h' := hφ x'
  rw [← h] at h'
  obtain ⟨hb, hi⟩ := hφ x
  obtain ⟨hb', hi'⟩ := h'
  obtain ⟨⟨a, ha⟩, i⟩ := x
  obtain ⟨⟨a', ha'⟩, i'⟩ := x'
  by_cases hne : a = a'
  · subst hne
    have := (show IsSingleStep X a from ⟨ha, hX a ha⟩).subsingleton
    rw [Subsingleton.elim i i']
  · have hr := (Y.colour (φ ⟨⟨a, ha⟩, i⟩).1.1).cluster.refl
    exact ((f.before_total _ (φ ⟨⟨a, ha⟩, i⟩).2 a a' ⟨ha, hb, i, hi ▸ hr _⟩
      ⟨ha', hb', i', hi' ▸ hr _⟩ hne).elim (hf _ _ _ _) (hf _ _ _ _)).elim

end SatakeTheory
