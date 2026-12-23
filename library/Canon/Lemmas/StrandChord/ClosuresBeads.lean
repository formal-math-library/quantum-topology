/-
Closures of formal sums as series, and beads on all strands.
-/
import Canon.Lemmas.ChordDiagram.Deframing
import Canon.Lemmas.StrandChord.ClosuresBead
import Canon.Lemmas.StrandChord.ClosuresRational

/-!
# Beads on all strands under the closure to circles

The closures of the terms of a formal sum of chord diagrams on strands form a series of chord
diagrams on circles.  A copy of one bead on every strand of a list turns this series into its
connected sum, along each circle, with the closure of the bead to the power of the number of the
strands of the circle in the list.

## Main results

* `StrandChord.ChordAlgebra.exists_series_closures`: the series of the closures.
* `StrandChord.closures_component_mul_prod_beadOn`: beads on the strands of a list.
-/

open Finset

namespace ChordDiagram.Space.Completed

variable {R : Type*} [CommRing R] {k : ℕ}

/-- Connected sums with one series along the circles of the items of a list are connected sums,
along every circle, with its power to the number of the items on the circle. -/
theorem foldr_connectedSum_eq_pow {α : Type*} (f : α → Fin k) (a : Space.Completed R 1)
    (l : List α) (x : Space.Completed R k) :
    l.foldr (fun s y => Space.Completed.connectedSum (f s) a y) x =
      (List.finRange k).foldr (fun i y => Space.Completed.connectedSum i
        (a ^ l.countP (fun s => decide (f s = i))) y) x := by
  induction l with
  | nil =>
    simp only [List.foldr_nil, List.countP_nil, pow_zero]
    induction List.finRange k with
    | nil => rfl
    | cons i l ih => rw [List.foldr_cons, ← ih, connectedSum_one]
  | cons s l ih =>
    have e : ∀ i, a ^ (s :: l).countP (fun s => decide (f s = i)) =
        (if i = f s then a else 1) * a ^ l.countP (fun s => decide (f s = i)) := by
      intro i
      rw [List.countP_cons]
      rcases eq_or_ne i (f s) with rfl | h
      · simp [pow_succ']
      · simp [h, Ne.symm h]
    simp only [List.foldr_cons, e]
    rw [foldr_connectedSum_mul, ← ih, foldr_connectedSum_ite]

end ChordDiagram.Space.Completed

namespace StrandChord

open ChordDiagram

variable (R : Type*) [CommRing R] {ι : Type*} [DecidableEq ι] {k : ℕ}

namespace ChordAlgebra

/-- The closures of the terms of a formal sum form a series of chord diagrams on the circles. -/
theorem exists_series_closures (comp : ι → Fin k) (o : Fin k → List ι)
    (X : CompletedChordAlgebra R ι) :
    ∃ G : Space.Completed R k, ∀ d, (G d : Space R k) =
      closures R comp o (GradedCompletion.component (degreePart R ι) d X) := by
  have hmem : ∀ d, closures R comp o (GradedCompletion.component (degreePart R ι) d X) ∈
      Space.degree R k d := by
    intro d
    refine Submodule.span_induction ?_ ?_ ?_ ?_ (GradedCompletion.component_mem d X)
    · rintro _ ⟨D, hD, rfl⟩
      exact hD ▸ closures_of_mem_degree R comp o D
    · rw [map_zero]
      exact zero_mem _
    · intro a b _ _ ha hb
      rw [map_add]
      exact add_mem ha hb
    · intro r a _ ha
      rw [map_smul]
      exact Submodule.smul_mem _ r ha
  exact ⟨fun d => ⟨_, hmem d⟩, fun d => rfl⟩

end ChordAlgebra

/-- **Beads on the strands of a list.** The series of the closures of the terms of `X` times one
bead `b` on every strand of `l` is the connected sum, along the circle of each of these strands,
of the series of the closures of the terms of `X` with the closure of `b`. -/
theorem closures_component_mul_prod_beadOn [Fintype ι] {comp : ι → Fin k} {o : Fin k → List ι}
    (ho : ∀ s i, s ∈ o i ↔ comp s = i) (hnd : ∀ i, (o i).Nodup)
    (b : CompletedChordAlgebra R (Fin 1)) (l : List ι) (X : CompletedChordAlgebra R ι)
    (G : Space.Completed R k)
    (hG : ∀ d, (G d : Space R k) = ChordAlgebra.closures R comp o
      (GradedCompletion.component (ChordAlgebra.degreePart R ι) d X)) (d : ℕ) :
    ChordAlgebra.closures R comp o (GradedCompletion.component (ChordAlgebra.degreePart R ι) d
        (X * (l.map fun s => CompletedChordAlgebra.pull R (beadOn s) b).prod)) =
      (l.foldr (fun s y => Space.Completed.connectedSum (comp s) (circleClosure R b) y) G d :
        Space R k) := by
  induction l generalizing X G with
  | nil => rw [List.map_nil, List.prod_nil, mul_one, List.foldr_nil, hG]
  | cons s l ih =>
    rw [List.map_cons, List.prod_cons, ← mul_assoc,
      ih (X * CompletedChordAlgebra.pull R (beadOn s) b)
        (Space.Completed.connectedSum (comp s) (circleClosure R b) G)
        (fun d => (closures_component_mul_pull_beadOn R ho hnd s X b G hG d).symm),
      List.foldr_cons]
    have hcomm : ∀ l : List ι, l.foldr
          (fun s y => Space.Completed.connectedSum (comp s) (circleClosure R b) y)
          (Space.Completed.connectedSum (comp s) (circleClosure R b) G) =
        Space.Completed.connectedSum (comp s) (circleClosure R b) (l.foldr
          (fun s y => Space.Completed.connectedSum (comp s) (circleClosure R b) y) G) := by
      intro l
      induction l with
      | nil => rfl
      | cons t l ih =>
        rw [List.foldr_cons, List.foldr_cons, ih, Space.Completed.connectedSum_connectedSum_comm]
    rw [hcomm]

end StrandChord
