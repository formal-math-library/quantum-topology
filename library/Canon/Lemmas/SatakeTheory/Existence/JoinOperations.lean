import Canon.Lemmas.LanglandsTheory.UnitAssociative.StepOperations

/-!
# Joining steps with one label into one step with several

Steps with one label each join, in any order, to one step with all their labels.  Its labels can
be taken to be disjoint or brought together: once they are disjoint the order is forgotten, once
they are together the join is convolution in that order.  So the two orders of two steps are
different operations that agree off the diagonal and are opposite convolutions on it.

## Main definitions and results

* `SatakeTheory.selectSteps g`: the steps at the positions of `g` alone.
* `SatakeTheory.joinSteps n o`: the join of `n + 1` steps in the order `o`.
* `SatakeTheory.separateLabels n`, `SatakeTheory.mergeLabels n`: labels made disjoint, or one.
* `SatakeTheory.joinSteps_separateLabels`, `SatakeTheory.joinSteps_mergeLabels`.
-/

universe w

open CategoryTheory InfinityCat LanglandsStatement FactorisationOperad
open LanglandsTheory.UnitAssociative (steps stepsMap all surjective_all)

noncomputable section

namespace SatakeTheory

variable {p q n : ℕ}

/-- The steps at the positions of an injection alone, renumbered. -/
def selectSteps (g : Fin q ↪ Fin p) : steps.{w} p ⟶ steps q where
  index := (fun a => if h : ∃ b, g b = a then some h.choose else none : Fin p → Option (Fin q))
  label _ _ _ i := i
  reflects _ _ _ _ _ _ := trivial
  isHecke_eq_false _ _ _ h := nomatch h
  exists_eq_label b _ j := ⟨g b, (dif_pos ⟨b, rfl⟩).trans (congrArg some
    (g.injective (⟨b, rfl⟩ : ∃ b', g b' = g b).choose_spec)), j, rfl, rfl⟩
  before _ _ _ _ := False
  before_congr _ _ _ _ := rfl
  meets_of_before _ _ _ _ h := h.elim
  acyclic _ h := (Relation.TransGen.head'_iff.1 h).elim fun _ hs => hs.1.elim fun _ ⟨_, h⟩ => h
  before_trans _ _ _ _ _ h := h.elim
  before_total b _ a a' h h' hne := by
    obtain ⟨-, ha, -⟩ := h
    obtain ⟨-, ha', -⟩ := h'
    refine absurd ?_ hne
    have key : ∀ x : Fin p, (if h : ∃ b, g b = x then some h.choose else none) = some b →
        g b = x := by
      intro x hx
      split_ifs at hx with h
      rw [← Option.some_injective _ hx]
      exact h.choose_spec
    exact (key a ha).symm.trans (key a' ha')

/-- The join of steps, one for each label of the output, in a given order. -/
def joinSteps (n : ℕ) (o : Equiv.Perm (Fin (n + 1))) :
    steps.{w} (n + 1) ⟶ single (FactorisationColour.whole n true) where
  index := (fun _ => some 0 : Fin (n + 1) → Option (Fin 1))
  label (a : Fin (n + 1)) _ _ _ := a
  reflects _ _ _ _ _ _ := trivial
  isHecke_eq_false _ _ _ h := nomatch h
  exists_eq_label b _ j := ⟨j, congrArg some (Subsingleton.elim (α := Fin 1) 0 b), 0, rfl, rfl⟩
  before _ _ (a a' : Fin (n + 1)) := o a < o a'
  before_congr _ _ _ _ := rfl
  meets_of_before b _ a a' _ := ⟨⟨rfl, congrArg some (Subsingleton.elim (α := Fin 1) 0 b), 0,
    trivial⟩, rfl, congrArg some (Subsingleton.elim (α := Fin 1) 0 b), 0, trivial⟩
  acyclic (a : Fin (n + 1)) h := by
    suffices ∀ x y : Fin (n + 1), Relation.TransGen
        (fun a a' : Fin (n + 1) => ∃ (_ : Fin 1) (_ : Fin (n + 1)), o a < o a') x y → o x < o y from
      lt_irrefl _ (this a a h)
    intro x y h
    induction h with
    | single h => obtain ⟨_, _, h⟩ := h; exact h
    | tail _ h ih => obtain ⟨_, _, h⟩ := h; exact ih.trans h
  before_trans _ _ _ _ _ := lt_trans
  before_total _ _ (a a' : Fin (n + 1)) _ _ hne := lt_or_gt_of_ne fun h => hne (o.injective h)

/-- The labels of a step taken to be disjoint. -/
def separateLabels (n : ℕ) : single.{w} (FactorisationColour.whole n true) ⟶
    single ⟨n, ⊥, true⟩ where
  index := 𝟙 _
  label _ _ _ i := i
  reflects _ _ _ _ _ _ := trivial
  isHecke_eq_false _ _ _ h := nomatch h
  exists_eq_label b _ j := ⟨b, rfl, j, rfl, rfl⟩
  before _ _ _ _ := False
  before_congr _ _ _ _ := rfl
  meets_of_before _ _ _ _ h := h.elim
  acyclic _ h := (Relation.TransGen.head'_iff.1 h).elim fun _ hs => hs.1.elim fun _ ⟨_, h⟩ => h
  before_trans _ _ _ _ _ h := h.elim
  before_total _ _ (a a' : Fin 1) _ _ hne := absurd (Subsingleton.elim a a') hne

/-- The labels of a step brought together. -/
def mergeLabels (n : ℕ) : single.{w} (FactorisationColour.whole n true) ⟶ steps 1 where
  index := 𝟙 _
  label _ _ _ _ := 0
  reflects _ _ _ _ _ _ := trivial
  isHecke_eq_false _ _ _ h := nomatch h
  exists_eq_label b _ _ := ⟨b, rfl, 0, rfl, Subsingleton.elim (α := Fin 1) _ _⟩
  before _ _ _ _ := False
  before_congr _ _ _ _ := rfl
  meets_of_before _ _ _ _ h := h.elim
  acyclic _ h := (Relation.TransGen.head'_iff.1 h).elim fun _ hs => hs.1.elim fun _ ⟨_, h⟩ => h
  before_trans _ _ _ _ _ h := h.elim
  before_total _ _ (a a' : Fin 1) _ _ hne := absurd (Subsingleton.elim a a') hne

/-- **Off the diagonals the order of a join is forgotten.** -/
theorem joinSteps_separateLabels (o o' : Equiv.Perm (Fin (n + 1))) :
    joinSteps.{w} n o ≫ separateLabels n = joinSteps n o' ≫ separateLabels n := by
  have key : ∀ o : Equiv.Perm (Fin (n + 1)), ∀ b j a a',
      ¬ compBefore (joinSteps.{w} n o) (separateLabels n) b j a a' := by
    rintro o b j a a' ⟨ha, ha', h⟩
    obtain ⟨-, _, _, _, i, hi⟩ := (meets_comp_iff _ _).1 ha
    obtain ⟨-, _, _, _, i', hi'⟩ := (meets_comp_iff _ _).1 ha'
    have e : (a : Fin (n + 1)) = a' := hi.trans hi'.symm
    obtain ⟨_, _, _, _, _, _, h⟩ | h := h
    · exact lt_irrefl _ (e ▸ h : o a' < o a')
    · exact h.choose_spec.choose_spec.2.2
  refine Hom.ext_of rfl (fun a c h h' i => ?_) fun c j a a' =>
    iff_of_false (key o c j a a') (key o' c j a a')
  exact (compLabel_eq (joinSteps n o) (separateLabels n) (a := a) (b := (0 : Fin 1)) rfl h' i).trans
    (compLabel_eq (joinSteps n o') (separateLabels n) (a := a) (b := (0 : Fin 1)) rfl h' i).symm

/-- **On the small diagonal a join is convolution in its order.** -/
theorem joinSteps_mergeLabels :
    joinSteps.{w} n (Equiv.refl _) ≫ mergeLabels n =
      stepsMap (all (n + 1)) (surjective_all n) := by
  refine Hom.ext_of rfl (fun a c h h' i => Subsingleton.elim (α := Fin 1) _ _) fun c j a a' => ?_
  change Fin (n + 1) at a a'
  change Fin 1 at c
  constructor
  · rintro ⟨-, -, ⟨_, _, _, _, _, _, h⟩ | h⟩
    · exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _, h⟩
    · exact h.choose_spec.choose_spec.2.2.elim
  · rintro ⟨-, -, h⟩
    have hm : ∀ x : Fin (n + 1), Meets ((joinSteps.{w} n (Equiv.refl _)).index ≫
        (mergeLabels n).index) (compLabel (joinSteps.{w} n (Equiv.refl _)) (mergeLabels n)) c j x :=
      fun x => (meets_comp_iff _ _).2 ⟨rfl, c, congrArg some (Subsingleton.elim _ _), rfl, 0,
        trivial⟩
    exact ⟨hm a, hm a', Or.inl ⟨c, rfl, 0, congrArg some (Subsingleton.elim _ _),
      congrArg some (Subsingleton.elim _ _), trivial, h⟩⟩

end SatakeTheory
