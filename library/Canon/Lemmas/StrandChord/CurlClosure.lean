/-
The chords of a crossing of the second and the third of four strands, closed to a curled circle.
-/
import Canon.Lemmas.ChordDiagram.CrossWeight
import Canon.Lemmas.FurtherTheory.TurnedChords
import Canon.Lemmas.StrandChord.ClosuresCap

/-!
# Closing the chords of a crossing to a curled circle

The second and the third of four strands cross, the first and the last one point up, and a circle
runs through the second, the first, the third and the last strand, in this order.  A series of
chords that has the term `Ω₂₃² / 8 + t [Ω₁₂, Ω₂₃]` of degree two is closed along the circle to
`1 / 8 - t` times the diagram of two chords that cross and `t` times the diagram of two chords that
do not.

## Main results

* `ComplementaryLemmas.CurlClosure.closures_curl`: this closure.
* `ComplementaryLemmas.CurlClosure.eq_of_combination_eq`: the coefficient of the diagram of two chords that
  cross is determined by the class of the combination.
-/

namespace ComplementaryLemmas

namespace CurlClosure

open StrandChord StrandChord.Diagram ChordDiagram

/-- The closure of the chords of the crossing along the circle. -/
theorem closures_curl (t : ℂ) :
    ChordAlgebra.closures ℂ (fun _ : Fin 4 => (0 : Fin 1)) (fun _ => [1, 0, 2, 3])
        (ChordAlgebra.glue ℂ (fun c => (c, 0)) (fun c => decide (c ∈ ({0, 3} : Finset (Fin 4))))
          ((8⁻¹ : ℂ) • (ChordAlgebra.of ℂ (Fin 4) (chord 1 2) *
              ChordAlgebra.of ℂ (Fin 4) (chord 1 2)) +
            t • (ChordAlgebra.of ℂ (Fin 4) (chord 0 1) * ChordAlgebra.of ℂ (Fin 4) (chord 1 2) -
              ChordAlgebra.of ℂ (Fin 4) (chord 1 2) * ChordAlgebra.of ℂ (Fin 4) (chord 0 1)))) =
      (8⁻¹ - t) • Space.of ℂ (OnCircles.mk ![[0, 1, 0, 1]] (by decide)) +
        t • Space.of ℂ (OnCircles.mk ![[0, 1, 1, 0]] (by decide)) := by
  have pair := fun {a b c d : Fin 4} (hab : a ≠ b) (hcd : c ≠ d) {w : Fin 1 → List ℕ}
      (hw : IsCode w) => FurtherTheory.TurnedChords.closures_turn_pair (R := ℂ)
    (comp := fun _ : Fin 4 => (0 : Fin 1)) (o := fun _ => [1, 0, 2, 3]) (by decide) (by decide)
    (fun c => decide (c ∈ ({0, 3} : Finset (Fin 4)))) hab hcd hw
  have e1 := (pair (a := 1) (b := 2) (c := 1) (d := 2) (by decide) (by decide)
    (w := ![[0, 1, 0, 1]]) (by decide) (by decide)).trans (one_smul ℤ _)
  have e2 := (pair (a := 0) (b := 1) (c := 1) (d := 2) (by decide) (by decide)
    (w := ![[0, 1, 0, 1]]) (by decide) (by decide)).trans (neg_one_smul ℤ _)
  have e3 := (pair (a := 1) (b := 2) (c := 0) (d := 1) (by decide) (by decide)
    (w := ![[0, 1, 1, 0]]) (by decide) (by decide)).trans (neg_one_smul ℤ _)
  rw [map_add, map_add, map_smul, map_smul, map_smul, map_smul, map_sub, map_sub, e1, e2, e3]
  module

/-- The same closure when the four strands `e 0, …, e 3` are some of the strands of a circle, which
runs through them in the order `e 1`, `e 0`, `e 2`, `e 3`. -/
theorem closures_glue_curl {ι : Type*} [DecidableEq ι] {comp : ι → Fin 1} {o : Fin 1 → List ι}
    (ho : ∀ s, s ∈ o (comp s)) {e : Fin 4 → ι} (he : Function.Injective e)
    (h : ∀ a b, ([1, 0, 2, 3] : List (Fin 4)).idxOf a < ([1, 0, 2, 3] : List (Fin 4)).idxOf b →
      (o 0).idxOf (e a) < (o 0).idxOf (e b)) (t : ℂ) :
    ChordAlgebra.closures ℂ comp o (ChordAlgebra.glue ℂ (fun a => (e a, 0)) (fun _ => false)
        (ChordAlgebra.glue ℂ (fun c => (c, 0)) (fun c => decide (c ∈ ({0, 3} : Finset (Fin 4))))
          ((8⁻¹ : ℂ) • (ChordAlgebra.of ℂ (Fin 4) (chord 1 2) *
              ChordAlgebra.of ℂ (Fin 4) (chord 1 2)) +
            t • (ChordAlgebra.of ℂ (Fin 4) (chord 0 1) * ChordAlgebra.of ℂ (Fin 4) (chord 1 2) -
              ChordAlgebra.of ℂ (Fin 4) (chord 1 2) * ChordAlgebra.of ℂ (Fin 4) (chord 0 1))))) =
      (8⁻¹ - t) • Space.of ℂ (OnCircles.mk ![[0, 1, 0, 1]] (by decide)) +
        t • Space.of ℂ (OnCircles.mk ![[0, 1, 1, 0]] (by decide)) := by
  have he0 : Function.Injective fun a => (e a, 0) := fun a b h => he (Prod.mk.inj h).1
  rw [ChordAlgebra.glue_glue ℂ (fun _ _ h => (Prod.mk.inj h).1) he0 _ _ he0
      (t := fun c => decide (c ∈ ({0, 3} : Finset (Fin 4)))) (fun _ => rfl)
      (fun _ _ _ h => absurd h (lt_irrefl _)) (fun _ => (Bool.xor_false _).symm),
    ChordAlgebra.closures_glue ℂ (comp := fun _ => (0 : Fin 1)) (o := fun _ => [1, 0, 2, 3])
      (by decide) ho he0 _ (fun _ => Subsingleton.elim _ _) (fun a b _ hab => Or.inl (h a b hab)),
    closures_curl]

/-- The coefficient of the diagram of two chords that cross is determined by the class of a
combination of the two diagrams of two chords. -/
theorem eq_of_combination_eq {a b a' b' : ℂ}
    (h : a • Space.of ℂ (OnCircles.mk ![[0, 1, 0, 1]] (by decide)) +
        b • Space.of ℂ (OnCircles.mk ![[0, 1, 1, 0]] (by decide)) =
      a' • Space.of ℂ (OnCircles.mk ![[0, 1, 0, 1]] (by decide)) +
        b' • Space.of ℂ (OnCircles.mk ![[0, 1, 1, 0]] (by decide))) : a = a' := by
  let f : Space ℂ 1 →ₗ[ℂ] ℂ := (fourTerm ℂ 1).liftQ
    (Finsupp.lapply (OnCircles.mk ![[0, 1, 0, 1]] (by decide))) fun _ hx =>
      LinearMap.mem_ker.mpr (apply_cross_eq_zero_of_mem_fourTerm ℂ hx)
  have f1 : f (Space.of ℂ (OnCircles.mk ![[0, 1, 0, 1]] (by decide))) = 1 := Finsupp.single_eq_same
  have f2 : f (Space.of ℂ (OnCircles.mk ![[0, 1, 1, 0]] (by decide))) = 0 :=
    Finsupp.single_eq_of_ne fun e =>
      absurd ((mk_eq_cross_iff (v := ![[0, 1, 1, 0]]) (by decide)).mp e.symm) (by decide)
  have h1 := congrArg f h
  simpa [f1, f2] using h1

end CurlClosure

end ComplementaryLemmas
