import Canon.Other.Proofs.FiniteType.Skeleton
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Set.Finite.List

/-!
# Chord diagrams on a skeleton

A chord diagram is written by a chord word: along each component of the skeleton one records,
in the order of the orientation, the names of the chords that end there. The diagram is the word
up to renaming the chords and up to rotating the words on the circles.

## Main definitions

* `Canon.FiniteType.ChordWord`: a word with every name occurring twice.
* `Canon.FiniteType.ChordDiagram`: chord diagrams with a given number of chords.
* `Canon.FiniteType.ChordDiagram.HasIsolatedChord`: the diagrams killed by the one-term relation.
* `Canon.FiniteType.FourTermData`: the data of one four-term relation.
-/

namespace Canon.FiniteType

/-- A chord word on the skeleton `X` with chords named by `α`: for every component the list of
the chord ends met along its orientation (from some starting point, on a circle), such that
every chord has exactly two ends in all.

-/
@[ext]
structure ChordWord (X : Skeleton) (α : Type*) [DecidableEq α] where
  /-- The chord ends along each component, in the order of the orientation. -/
  word : X.Component → List α
  /-- Every chord has two ends. -/
  count_eq_two : ∀ a, ∑ c, (word c).count a = 2

variable {X : Skeleton} {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ] {n : ℕ}

namespace ChordWord

/-- Renaming the chords of a chord word along a bijection. -/
def relabel (w : ChordWord X α) (e : α ≃ β) : ChordWord X β where
  word c := (w.word c).map e
  count_eq_two b := by
    simpa [← List.count_map_of_injective _ _ e.injective] using w.count_eq_two (e.symm b)

@[simp] theorem relabel_word (w : ChordWord X α) (e : α ≃ β) (c : X.Component) :
    (w.relabel e).word c = (w.word c).map e := rfl

/-- Two chord words draw the same diagram: a renaming of the chords carries one to the other, up
to rotation on each circle. -/
def Equivalent (w : ChordWord X α) (w' : ChordWord X β) : Prop :=
  ∃ e : α ≃ β, ∀ c, X.SameOrder c ((w.word c).map e) (w'.word c)

theorem Equivalent.refl (w : ChordWord X α) : w.Equivalent w :=
  ⟨Equiv.refl α, fun c => .of_eq (by simp)⟩

theorem Equivalent.symm {w : ChordWord X α} {w' : ChordWord X β} (h : w.Equivalent w') :
    w'.Equivalent w := by
  obtain ⟨e, h⟩ := h
  exact ⟨e.symm, fun c => by simpa using (h c).symm.map e.symm⟩

theorem Equivalent.trans {w : ChordWord X α} {w' : ChordWord X β} {w'' : ChordWord X γ}
    (h : w.Equivalent w') (h' : w'.Equivalent w'') : w.Equivalent w'' := by
  obtain ⟨e, h⟩ := h
  obtain ⟨e', h'⟩ := h'
  exact ⟨e.trans e', fun c => by simpa using ((h c).map e').trans (h' c)⟩

theorem equivalent_relabel (w : ChordWord X α) (e : α ≃ β) : w.Equivalent (w.relabel e) :=
  ⟨e, fun _ => .refl _⟩

instance [Fintype α] [Fintype β] (w : ChordWord X α) (w' : ChordWord X β) :
    Decidable (w.Equivalent w') :=
  inferInstanceAs (Decidable (∃ e : α ≃ β, ∀ c, X.SameOrder c ((w.word c).map e) (w'.word c)))

/-- The equivalence relation between chord words with chords named by `Fin n`. -/
instance setoid (X : Skeleton) (n : ℕ) : Setoid (ChordWord X (Fin n)) where
  r := Equivalent
  iseqv := ⟨Equivalent.refl, Equivalent.symm, Equivalent.trans⟩

instance : DecidableRel ((· ≈ ·) : ChordWord X (Fin n) → ChordWord X (Fin n) → Prop) :=
  fun _ _ => inferInstanceAs (Decidable (ChordWord.Equivalent _ _))

theorem length_word_le [Fintype α] (w : ChordWord X α) (c : X.Component) :
    (w.word c).length ≤ 2 * Fintype.card α := by
  calc (w.word c).length = ∑ a, (w.word c).count a := by
        simpa using (Multiset.sum_count_eq_card (s := Finset.univ)
          (m := (w.word c : Multiset α)) (by simp)).symm
    _ ≤ ∑ a, 2 := Finset.sum_le_sum fun a _ => (w.count_eq_two a).symm ▸
        Finset.single_le_sum (f := fun d => (w.word d).count a) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ c)
    _ = 2 * Fintype.card α := by simp [mul_comm]

instance [Fintype α] : Finite (ChordWord X α) :=
  haveI : Finite {l : List α // l.length ≤ 2 * Fintype.card α} :=
    (List.finite_length_le α (2 * Fintype.card α)).to_subtype
  Finite.of_injective
    (fun w c => (⟨w.word c, w.length_word_le c⟩ : {l : List α // l.length ≤ 2 * Fintype.card α}))
    fun _ _ h => ChordWord.ext (funext fun c => congrArg Subtype.val (congrFun h c))

/-- The chord `a` is isolated: its two ends lie on one component and some arc between them
meets every other chord in both ends or in none. -/
def IsIsolated (w : ChordWord X α) (a : α) : Prop :=
  ∃ c u v s, X.SameOrder c (w.word c) (u ++ [a] ++ v ++ [a] ++ s) ∧ ∀ b ∈ v, v.count b = 2

theorem IsIsolated.map {w : ChordWord X α} {w' : ChordWord X β} {a : α} (e : α ≃ β)
    (h : ∀ c, X.SameOrder c ((w.word c).map e) (w'.word c)) (ha : w.IsIsolated a) :
    w'.IsIsolated (e a) := by
  obtain ⟨c, u, v, s, hc, hv⟩ := ha
  refine ⟨c, u.map e, v.map e, s.map e, ((h c).symm.trans (hc.map e)).trans (.of_eq (by simp)), ?_⟩
  intro y hy
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy
  rw [List.count_map_of_injective _ _ e.injective]
  exact hv b hb

theorem Equivalent.exists_isIsolated_iff {w : ChordWord X α} {w' : ChordWord X β}
    (h : w.Equivalent w') : (∃ a, w.IsIsolated a) ↔ ∃ b, w'.IsIsolated b := by
  obtain ⟨e, h⟩ := h
  exact ⟨fun ⟨a, ha⟩ => ⟨e a, ha.map e h⟩,
    fun ⟨b, hb⟩ => ⟨e.symm b, hb.map e.symm fun c => by simpa using (h c).symm.map e.symm⟩⟩

end ChordWord

/-- The chord diagrams with `n` chords on the skeleton `X`: `n` disjoint pairs of distinct
points, up to orientation-preserving diffeomorphisms of every component. So the names of the
chords do not matter, the order of their ends along each component does (a cyclic order on a
circle).


-/
def ChordDiagram (X : Skeleton) (n : ℕ) : Type :=
  Quotient (ChordWord.setoid X n)

instance : DecidableEq (ChordDiagram X n) :=
  inferInstanceAs (DecidableEq (Quotient (ChordWord.setoid X n)))

instance : Finite (ChordDiagram X n) :=
  inferInstanceAs (Finite (Quotient (ChordWord.setoid X n)))

noncomputable instance : Fintype (ChordDiagram X n) := Fintype.ofFinite _

namespace ChordDiagram

/-- The chord diagram drawn by a chord word with chords named by `Fin n`. -/
def mk (w : ChordWord X (Fin n)) : ChordDiagram X n := Quotient.mk _ w

theorem mk_eq_mk {w w' : ChordWord X (Fin n)} : mk w = mk w' ↔ w.Equivalent w' := Quotient.eq

theorem mk_surjective : Function.Surjective (mk : ChordWord X (Fin n) → ChordDiagram X n) :=
  Quotient.mk_surjective

/-- The diagram has an isolated chord: one with both ends on one component, with an arc between
them that every other chord meets in both ends or in none. On a single circle these are the
chords that cross no other chord.


-/
def HasIsolatedChord (D : ChordDiagram X n) : Prop :=
  Quotient.liftOn D (fun w => ∃ a, w.IsIsolated a) fun _ _ h => propext h.exists_isIsolated_iff

theorem hasIsolatedChord_mk {w : ChordWord X (Fin n)} :
    (mk w).HasIsolatedChord ↔ ∃ a, w.IsIsolated a := Iff.rfl

end ChordDiagram

namespace ChordWord

/-- The chord diagram drawn by a chord word with `n` chords of any names. -/
noncomputable def diagram [Fintype α] (w : ChordWord X α) (h : Fintype.card α = n) :
    ChordDiagram X n :=
  .mk (w.relabel (Fintype.equivFinOfCardEq h))

theorem diagram_eq_iff [Fintype α] [Fintype β] {w : ChordWord X α} {w' : ChordWord X β}
    (h : Fintype.card α = n) (h' : Fintype.card β = n) :
    w.diagram h = w'.diagram h' ↔ w.Equivalent w' :=
  ChordDiagram.mk_eq_mk.trans
    ⟨fun q => ((w.equivalent_relabel _).trans q).trans (w'.equivalent_relabel _).symm,
      fun q => ((w.equivalent_relabel _).symm.trans q).trans (w'.equivalent_relabel _)⟩

theorem diagram_eq_mk [Fintype α] (w : ChordWord X α) (h : Fintype.card α = n) (e : α ≃ Fin n) :
    w.diagram h = .mk (w.relabel e) :=
  ChordDiagram.mk_eq_mk.2 ((w.equivalent_relabel _).symm.trans (w.equivalent_relabel e))

end ChordWord

/-- The data of one four-term relation among diagrams with `n` chords: a diagram of one chord
less with one of its chords, the fixed one, singled out, and a place for one end of a further
moving chord. Thus in `word` the moving chord occurs once and every other chord twice.

-/
structure FourTermData (X : Skeleton) (n : ℕ) where
  /-- The chord ends along each component, without the travelling end of the moving chord. -/
  word : X.Component → List (Fin n)
  /-- The chord around whose ends the moving chord travels. -/
  fixedChord : Fin n
  /-- The chord with the travelling end. -/
  movingChord : Fin n
  /-- The fixed and the moving chord differ. -/
  fixedChord_ne_movingChord : fixedChord ≠ movingChord
  /-- The moving chord has one end so far, every other chord two. -/
  count_eq : ∀ b, ∑ c, (word c).count b = if b = movingChord then 1 else 2

namespace FourTermData

/-- The two ends of the fixed chord, as a component and a place in its word. -/
def fixedEnds (T : FourTermData X n) : Finset (Σ c, Fin (T.word c).length) :=
  Finset.univ.filter fun p => (T.word p.1).get p.2 = T.fixedChord

/-- The word got by putting the travelling end at index `i` of the component `c`. -/
def insertWord (T : FourTermData X n) (c : X.Component) (i : ℕ) (hi : i ≤ (T.word c).length) :
    ChordWord X (Fin n) where
  word := Function.update T.word c ((T.word c).insertIdx i T.movingChord)
  count_eq_two b := by
    have key : ∀ d, (Function.update T.word c ((T.word c).insertIdx i T.movingChord) d).count b =
        (T.word d).count b + if d = c then (if T.movingChord == b then 1 else 0) else 0 := by
      intro d
      by_cases hd : d = c
      · subst hd
        simp [(List.perm_insertIdx _ _ hi).count_eq, List.count_cons]
      · simp [hd]
    simp only [key, Finset.sum_add_distrib, T.count_eq, Finset.sum_ite_eq', Finset.mem_univ,
      if_true, beq_iff_eq, @eq_comm _ T.movingChord]
    split <;> rfl

/-- The diagram with the travelling end just before the end `p` of the fixed chord. -/
def insertBefore (T : FourTermData X n) (p : Σ c, Fin (T.word c).length) : ChordDiagram X n :=
  .mk (T.insertWord p.1 p.2 p.2.isLt.le)

/-- The diagram with the travelling end just after the end `p` of the fixed chord. -/
def insertAfter (T : FourTermData X n) (p : Σ c, Fin (T.word c).length) : ChordDiagram X n :=
  .mk (T.insertWord p.1 (p.2 + 1) p.2.isLt)

end FourTermData

end Canon.FiniteType
