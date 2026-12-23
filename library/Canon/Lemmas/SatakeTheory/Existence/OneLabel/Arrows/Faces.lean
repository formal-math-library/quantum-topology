import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Arrows.PlacedNodes

/-!
# Faces of sequences of places

An increasing sequence of places takes the steps between its members to steps between places.
Reading the nodes of all steps between its members and then those over an operation between these
is the same as reading over the operation between the places.

## Main definitions and results

* `SatakeTheory.PlacedSteps.along`: the steps between members of a sequence.
* `SatakeTheory.PlacedSteps.joinReading`: the reading over the join of all steps of a sequence.
* `SatakeTheory.PlacedSteps.joinReading_comp`: readings compose.
-/

noncomputable section

universe w

open CategoryTheory InfinityCat LanglandsStatement FactorisationOperad FactorisationOperation
open LanglandsTheory.UnitAssociative (steps stepsMap)

namespace SatakeTheory

/-- A reading after a reading. -/
def StepReading.comp {n m p q : ℕ} (R : StepReading.{w} n (convolveSteps.{w} m) 0)
    {f : steps.{w} p ⟶ steps q} {r : Fin q} (R' : StepReading m f r) : StepReading n f r where
  inputs x := R.inputs (R'.node x)
  mem_of_lt _ := R.mem_of_lt _
  mem_punctured _ _ h := R.mem_punctured _ _ (R'.node_mono h)

/-- Readings with the same inputs are equal. -/
theorem StepReading.ext {n p q : ℕ} {f : steps.{w} p ⟶ steps q} {r : Fin q}
    {R R' : StepReading n f r} (h : R.inputs = R'.inputs) : R = R' := by
  cases R
  cases h
  rfl

namespace PlacedSteps

variable {n m : ℕ} (c : Fin (m + 1) ↪o Fin (n + 1))

/-- The steps between members of a sequence of places. -/
def along : PlacedSteps.{w} m ⥤ PlacedSteps.{w} n where
  obj d := ⟨d.size, d.place.trans c⟩
  map f := ⟨f.1, {
    index_iff a b := (f.2.index_iff a b).trans (and_congr c.le_iff_le c.le_iff_le).symm
    before_iff := f.2.before_iff
    mem_range i := let ⟨j, hj⟩ := f.2.mem_range i; ⟨j, congrArg c hj⟩ }⟩

theorem along_toOperad : along.{w} c ⋙ toOperad n = toOperad m := rfl

/-- The operation between placed steps of one between members of a sequence of places. -/
abbrev alongOperation : PlacedOperation.{w} m ⥤ PlacedOperation.{w} n :=
  Operation.along (along c) (toOperad n ⋙ FactorisationOperad.toFinPtd)

end PlacedSteps

namespace PlacedSteps

variable {n m : ℕ} (c : Fin (m + 2) ↪o Fin (n + 2))

/-- The join of all steps of a sequence. -/
def joinPlaced : PlacedOperation.{w} (n + 1) where
  src := ⟨m + 1, c⟩
  tgt := ⟨1, OrderEmbedding.ofStrictMono ![c 0, c (Fin.last _)]
    (Fin.strictMono_iff_lt_succ.2 fun i => by
      obtain rfl := Subsingleton.elim i 0
      exact c.lt_iff_lt.2 (Fin.last_pos))⟩
  hom := ⟨convolveSteps m, {
    index_iff a b := by
      obtain rfl : b = 0 := Subsingleton.elim (α := Fin 1) _ _
      exact iff_of_true rfl ⟨c.monotone (Fin.zero_le _), c.monotone (Fin.le_last _)⟩
    before_iff b _ a a' := by
      obtain rfl : b = 0 := Subsingleton.elim (α := Fin 1) _ _
      exact ⟨fun h => ⟨rfl, rfl, h.2.2⟩, fun h => ⟨rfl, rfl, h.2.2⟩⟩
    mem_range (i : Fin 2) := by
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · exact ⟨0, rfl⟩
      · exact ⟨Fin.last _, rfl⟩ }⟩
  root := (0 : Fin 1)

/-- The reading over the join of all steps of a sequence. -/
abbrev joinReading : StepReading.{w} n (convolveSteps.{w} m) 0 := reading (joinPlaced c)

/-- A place comes before a member of the sequence exactly when it comes before the first one or
before the end of a step that comes before the member. -/
theorem lt_iff_exists_step (b : Fin (n + 2)) (i : Fin (m + 2)) :
    b < c i ↔ b < c 0 ∨ ∃ a : Fin (m + 1), a.castSucc < i ∧ b < c a.succ := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain rfl | ⟨a, rfl⟩ := i.eq_zero_or_eq_succ
    · exact Or.inl h
    · exact Or.inr ⟨a, a.castSucc_lt_succ, h⟩
  · rintro (h | ⟨a, ha, h⟩)
    · exact h.trans_le (c.monotone (Fin.zero_le i))
    · exact h.trans_le (c.monotone (Fin.castSucc_lt_iff_succ_le.1 ha))

/-- **Readings compose.** -/
theorem joinReading_comp (o : PlacedOperation.{w} (m + 1)) :
    (joinReading c).comp (reading o) = reading ((alongOperation c).obj o) := by
  refine StepReading.ext (funext fun x => Set.ext fun b => ?_)
  change (b.castSucc < c 0 ∨ ∃ a : Fin (m + 1), (a.castSucc < o.tgt.place (Fin.castSucc o.root) ∨
    ∃ a' ∈ x.inputs, a.castSucc < o.src.place (Fin.succ a')) ∧ b.castSucc < c a.succ) ↔
      b.castSucc < c (o.tgt.place (Fin.castSucc o.root)) ∨
        ∃ a' ∈ x.inputs, b.castSucc < c (o.src.place (Fin.succ a'))
  simp only [lt_iff_exists_step c _ (o.tgt.place _), lt_iff_exists_step c _ (o.src.place _)]
  constructor
  · rintro (h | ⟨a, h | ⟨a', ha', h⟩, hb⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr ⟨a, h, hb⟩)
    · exact Or.inr ⟨a', ha', Or.inr ⟨a, h, hb⟩⟩
  · rintro ((h | ⟨a, h, hb⟩) | ⟨a', ha', h | ⟨a, h, hb⟩⟩)
    · exact Or.inl h
    · exact Or.inr ⟨a, Or.inl h, hb⟩
    · exact Or.inl h
    · exact Or.inr ⟨a, Or.inr ⟨a', ha', h⟩, hb⟩

end PlacedSteps

end SatakeTheory

end
