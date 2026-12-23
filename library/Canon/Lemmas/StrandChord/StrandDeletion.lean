/-
Cabling maps that delete or double a strand of chord diagrams on vertical strands.
-/
import Canon.Lemmas.StrandChord.Completed
import Canon.Lemmas.StrandChord.Lines

/-!
# Deleting and doubling a strand by cabling maps

The cabling map along `fun a => some (i.succAbove a)` deletes the strand `i` of chord diagrams on
`n + 1` strands, and the cabling map along `fun a => some (i.predAbove a)` doubles the strand
`i`.  This file has their rules, stated for `ChordAlgebra.pull`:

* `ChordAlgebra.pull_succAbove_of_of_count_ne_zero`: a diagram with an end point on the strand
  `i` goes to `0`;
* `ChordAlgebra.pull_succAbove_pull_insertNth`: an inserted strand without end points is deleted
  again;
* `ChordAlgebra.pull_succAbove_castSucc_pull_predAbove` and
  `ChordAlgebra.pull_succAbove_succ_pull_predAbove`: deleting either copy of a doubled strand
  gives back the element;
* `ChordAlgebra.pull_succAbove_pull_succAbove`: two deletions in either order;
* `ChordAlgebra.pull_predAbove_castSucc_pull_predAbove`: doubling a strand twice, through
  either copy;
* `ChordAlgebra.bijective_algebraMap_of_isEmpty`: on no strands the algebra is the ring of
  coefficients;
* `ChordAlgebra.pull_eq_zero_of_mem_degreePart_of_isEmpty`: a cabling map to no strands kills
  the parts of positive degree.
-/

namespace StrandChord

namespace ChordAlgebra

open Diagram

variable (R : Type*) [CommRing R]

/-- Deleting the strand `i` sends the class of a diagram with an end point on the strand `i` to
`0`. -/
theorem pull_succAbove_of_of_count_ne_zero {n : ℕ} (i : Fin (n + 1)) {D : Diagram (Fin (n + 1))}
    (hD : D.count i ≠ 0) :
    pull R (fun a : Fin n => some (i.succAbove a)) (of R (Fin (n + 1)) D) = 0 := by
  rw [pull_of, lifts_eq_zero_of_count_ne_zero (j := i)
    (fun a h => Fin.succAbove_ne i a (Option.some.inj h)) hD]
  rfl

/-- Deleting a strand that was inserted without end points gives back the element. -/
theorem pull_succAbove_pull_insertNth {n : ℕ} (i : Fin (n + 1)) (x : ChordAlgebra R (Fin n)) :
    pull R (fun a : Fin n => some (i.succAbove a))
      (pull R (Fin.insertNth i none fun a => some a) x) = x := by
  rw [pull_pull]
  have h : (fun c : Fin n => (some (i.succAbove c)).bind (Fin.insertNth i none fun a => some a)) =
      some := by
    funext c
    exact Fin.insertNth_apply_succAbove (α := fun _ => Option (Fin n)) i none (fun a => some a) c
  rw [h, pull_some]
  rfl

/-- Deleting the first copy of a doubled strand gives back the element. -/
theorem pull_succAbove_castSucc_pull_predAbove {n : ℕ} (i : Fin n) (x : ChordAlgebra R (Fin n)) :
    pull R (fun a : Fin n => some (i.castSucc.succAbove a))
      (pull R (fun a : Fin (n + 1) => some (i.predAbove a)) x) = x := by
  rw [pull_pull]
  have h : (fun c : Fin n => (some (i.castSucc.succAbove c)).bind fun a => some (i.predAbove a)) =
      some := by
    funext c
    exact congrArg some (Fin.predAbove_succAbove i c)
  rw [h, pull_some]
  rfl

/-- Deleting the second copy of a doubled strand gives back the element. -/
theorem pull_succAbove_succ_pull_predAbove {n : ℕ} (i : Fin n) (x : ChordAlgebra R (Fin n)) :
    pull R (fun a : Fin n => some (i.succ.succAbove a))
      (pull R (fun a : Fin (n + 1) => some (i.predAbove a)) x) = x := by
  rw [pull_pull]
  have h : (fun c : Fin n => (some (i.succ.succAbove c)).bind fun a => some (i.predAbove a)) =
      some := by
    funext c
    refine congrArg some ?_
    rcases le_or_gt c i with hc | hc
    · rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_succ_iff.mpr hc),
        Fin.predAbove_castSucc_of_le _ _ hc]
    · rw [Fin.succAbove_of_le_castSucc _ _ (Fin.succ_le_castSucc_iff.mpr hc),
        Fin.predAbove_succ_of_le _ _ hc.le]
  rw [h, pull_some]
  rfl

/-- Two strands are deleted in either order: for `i ≤ j`, deleting the strand `j + 1` and then
the strand `i` is deleting the strand `i` and then the strand `j`. -/
theorem pull_succAbove_pull_succAbove {n : ℕ} {i j : Fin (n + 1)} (hij : i ≤ j)
    (x : ChordAlgebra R (Fin (n + 2))) :
    pull R (fun a : Fin n => some (i.succAbove a))
        (pull R (fun a : Fin (n + 1) => some (j.succ.succAbove a)) x) =
      pull R (fun a : Fin n => some (j.succAbove a))
        (pull R (fun a : Fin (n + 1) => some (i.castSucc.succAbove a)) x) := by
  rw [pull_pull, pull_pull]
  have h : (fun c : Fin n => (some (i.succAbove c)).bind fun a => some (j.succ.succAbove a)) =
      fun c : Fin n => (some (j.succAbove c)).bind fun a => some (i.castSucc.succAbove a) := by
    funext c
    refine congrArg some (Fin.ext ?_)
    have hij' : (i : ℕ) ≤ j := hij
    simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ] at * <;> omega
  rw [h]

/-- Doubling a strand and then doubling its first copy is doubling it and then doubling its
second copy. -/
theorem pull_predAbove_castSucc_pull_predAbove {n : ℕ} (i : Fin n) (x : ChordAlgebra R (Fin n)) :
    pull R (fun a : Fin (n + 2) => some (i.castSucc.predAbove a))
        (pull R (fun a : Fin (n + 1) => some (i.predAbove a)) x) =
      pull R (fun a : Fin (n + 2) => some (i.succ.predAbove a))
        (pull R (fun a : Fin (n + 1) => some (i.predAbove a)) x) := by
  rw [pull_pull, pull_pull]
  have h : (fun c : Fin (n + 2) =>
        (some (i.castSucc.predAbove c)).bind fun a => some (i.predAbove a)) =
      fun c : Fin (n + 2) => (some (i.succ.predAbove c)).bind fun a => some (i.predAbove a) := by
    funext c
    refine congrArg some (Fin.ext ?_)
    have key : ∀ {m : ℕ} (p : Fin m) (c : Fin (m + 1)),
        ((p.predAbove c : Fin m) : ℕ) = if (p : ℕ) < c then (c : ℕ) - 1 else c := by
      intro m p c
      by_cases h : p.castSucc < c
      · rw [Fin.predAbove_of_castSucc_lt p c h, Fin.val_pred,
          if_pos (by simpa [Fin.lt_def] using h)]
      · rw [Fin.predAbove_of_le_castSucc p c (not_lt.mp h), Fin.coe_castPred,
          if_neg (by simpa [Fin.lt_def] using h)]
    rw [key, key, key, key]
    simp only [Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> omega
  rw [h]

/-- On no strands the algebra of chord diagrams is the ring of coefficients. -/
theorem bijective_algebraMap_of_isEmpty (ι : Type*) [DecidableEq ι] [IsEmpty ι] :
    Function.Bijective (algebraMap R (ChordAlgebra R ι)) :=
  ⟨algebraMap_injective R ι, fun x => by
    obtain ⟨r, rfl⟩ := exists_eq_algebraMap_of_isEmpty R x
    exact ⟨r, rfl⟩⟩

/-- A cabling map to chord diagrams on no strands kills the parts of positive degree. -/
theorem pull_eq_zero_of_mem_degreePart_of_isEmpty {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    [Fintype κ] [IsEmpty κ] (f : κ → Option ι) {d : ℕ} (hd : d ≠ 0) {x : ChordAlgebra R ι}
    (hx : x ∈ degreePart R ι d) : pull R f x = 0 := by
  unfold degreePart at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨D, hD, rfl⟩ := hy
    have hD' : D.chords.Nonempty := by
      rw [← Finset.card_pos]
      exact Nat.pos_of_ne_zero (by rw [show D.chords.card = d from hD]; exact hd)
    obtain ⟨c, hc⟩ := hD'
    induction c using Sym2.ind with
    | _ u v =>
      have hu : (u.1, u.2) ∈ Raw.points D.chords :=
        Raw.mem_points.mpr ⟨_, hc, Sym2.mem_mk_left u v⟩
      have hcount : D.count u.1 ≠ 0 := by
        have := (D.mem_points_iff u.1 u.2).mp hu
        omega
      rw [pull_of, lifts_eq_zero_of_count_ne_zero (j := u.1) (fun a => isEmptyElim a) hcount]
      rfl
  | zero => rw [map_zero]
  | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
  | smul c a _ ha => rw [map_smul, ha, smul_zero]

end ChordAlgebra

end StrandChord
