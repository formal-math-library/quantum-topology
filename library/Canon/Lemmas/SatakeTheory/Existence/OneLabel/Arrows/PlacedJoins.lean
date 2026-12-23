import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Arrows.Faces
import Canon.Lemmas.SatakeTheory.Existence.StepTuples

/-!
# Operators between placed steps

The selection of the first or of the last steps and the joins of steps respect places.

## Main definitions

* `SatakeTheory.PlacedSteps.toFirst`, `SatakeTheory.PlacedSteps.toLast`: all steps but one.
* `SatakeTheory.PlacedSteps.toWhole`: the join of all steps.
* `SatakeTheory.PlacedSteps.toJoinFirst`, `SatakeTheory.PlacedSteps.toJoinLast`: two of three steps
  joined.
-/

noncomputable section

universe w

open CategoryTheory LanglandsStatement
open LanglandsTheory.UnitAssociative (steps stepsMap joinFirst joinLast surjective_joinFirst
  surjective_joinLast)

namespace SatakeTheory.PlacedSteps

variable {n m : ℕ}

/-- The selection of some steps respects places. -/
theorem isPlaced_selectSteps {c d : PlacedSteps.{w} n} {g : Fin d.size ↪ Fin c.size}
    (h : ∀ b, d.place b.castSucc = c.place (g b).castSucc ∧ d.place b.succ = c.place (g b).succ)
    (hd : ∀ i, d.place i ∈ Set.range c.place) : IsPlaced c d (selectSteps g) := by
  refine ⟨fun a b => (index_selectSteps g).trans ?_, fun _ _ _ _ => ?_, hd⟩
  · rw [(h b).1, (h b).2, c.place.le_iff_le, c.place.le_iff_le, Fin.castSucc_le_castSucc_iff,
      Fin.succ_le_succ_iff]
    exact ⟨fun e => ⟨e.le, e.ge⟩, fun e => le_antisymm e.1 e.2⟩
  · exact iff_of_false id fun ⟨h₁, h₂, hlt⟩ => hlt.ne
      (((index_selectSteps.{w} g).1 h₁).symm.trans ((index_selectSteps.{w} g).1 h₂))

/-- The join of steps along a map of positions that respects places. -/
theorem isPlaced_stepsMap {c d : PlacedSteps.{w} n} {f : Fin c.size →o Fin d.size}
    (hf : Function.Surjective f) (h : ∀ a b, f a = b ↔
      d.place b.castSucc ≤ c.place a.castSucc ∧ c.place a.succ ≤ d.place b.succ)
    (hd : ∀ i, d.place i ∈ Set.range c.place) : IsPlaced c d (stepsMap f hf) where
  index_iff a b := Option.some_inj.trans (h a b)
  before_iff _ _ _ _ :=
    and_congr Option.some_inj.symm (and_congr_left' Option.some_inj.symm)
  mem_range := hd

section

variable {e : Fin (m + 2) ↪o Fin (n + 1)}

/-- All steps but the last one. -/
def toFirst {d : Fin (m + 1) ↪o Fin (n + 1)} (h : ∀ i, d i = e i.castSucc) :
    (⟨m + 1, e⟩ : PlacedSteps.{w} n) ⟶ ⟨m, d⟩ :=
  ⟨firstSteps m, isPlaced_selectSteps (fun _ => ⟨h _, h _⟩) fun i => ⟨_, (h i).symm⟩⟩

/-- All steps but the first one. -/
def toLast {d : Fin (m + 1) ↪o Fin (n + 1)} (h : ∀ i, d i = e i.succ) :
    (⟨m + 1, e⟩ : PlacedSteps.{w} n) ⟶ ⟨m, d⟩ :=
  ⟨lastSteps m, isPlaced_selectSteps (fun _ => ⟨h _, h _⟩) fun i => ⟨_, (h i).symm⟩⟩

/-- The join of all steps. -/
def toWhole {d : Fin 2 ↪o Fin (n + 1)} (h₀ : d 0 = e 0) (h₁ : d 1 = e (Fin.last _)) :
    (⟨m + 1, e⟩ : PlacedSteps.{w} n) ⟶ ⟨1, d⟩ :=
  ⟨convolveSteps m, isPlaced_stepsMap _ (fun _ b => by
    obtain rfl : b = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact iff_of_true rfl ⟨h₀.trans_le (e.monotone (Fin.zero_le _)),
      (e.monotone (Fin.le_last _)).trans_eq h₁.symm⟩)
    (Fin.forall_fin_two.2 ⟨⟨0, h₀.symm⟩, ⟨_, h₁.symm⟩⟩)⟩

end

section

variable {e : Fin 4 ↪o Fin (n + 1)} {d : Fin 3 ↪o Fin (n + 1)}

/-- The first two of three steps joined. -/
def toJoinFirst (h₀ : d 0 = e 0) (h₁ : d 1 = e 2) (h₂ : d 2 = e 3) :
    (⟨3, e⟩ : PlacedSteps.{w} n) ⟶ ⟨2, d⟩ :=
  ⟨stepsMap joinFirst surjective_joinFirst, isPlaced_stepsMap _ (fun a b => by
    fin_cases a <;> fin_cases b <;> simp [joinFirst, Fin.castSucc, Fin.succ, h₀, h₁, h₂])
    fun i => by
      fin_cases i
      exacts [⟨0, h₀.symm⟩, ⟨2, h₁.symm⟩, ⟨3, h₂.symm⟩]⟩

/-- The last two of three steps joined. -/
def toJoinLast (h₀ : d 0 = e 0) (h₁ : d 1 = e 1) (h₂ : d 2 = e 3) :
    (⟨3, e⟩ : PlacedSteps.{w} n) ⟶ ⟨2, d⟩ :=
  ⟨stepsMap joinLast surjective_joinLast, isPlaced_stepsMap _ (fun a b => by
    fin_cases a <;> fin_cases b <;> simp [joinLast, Fin.castSucc, Fin.succ, h₀, h₁, h₂])
    fun i => by
      fin_cases i
      exacts [⟨0, h₀.symm⟩, ⟨1, h₁.symm⟩, ⟨3, h₂.symm⟩]⟩

end

end SatakeTheory.PlacedSteps

end
