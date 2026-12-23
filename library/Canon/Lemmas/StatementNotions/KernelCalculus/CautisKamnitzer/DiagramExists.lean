/-
Every link is drawn by a tangle diagram without ends.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.DiagramExists.ClosedWord
import Canon.Lemmas.Braid.ClosedBraid.Stabilisation
import Canon.Lemmas.Braid.ClosureBridge
import Canon.Lemmas.Diagram.OrientedMoves
import Canon.Lemmas.Knot.Braided
import Canon.Lemmas.StatementNotions.KernelCalculus.Diagram.CodeLink
import Mathlib.Tactic.Have

/-!
# Every link has a diagram

By Alexander's theorem a link is the closure of a braid.  A stabilisation avoids a single
strand, and a word of the braid can be lengthened by cancelling pairs until a letter crosses at
every position.  The closure diagram of that word is then drawn by a tangle diagram.

## Main results

* `KernelCalculus.CautisKamnitzer.exists_isDiagramOf`: every link has a tangle diagram.
-/

open scoped Manifold

namespace KernelCalculus.CautisKamnitzer

open _root_.CautisKamnitzer

open KernelCalculus

open _root_.KernelCalculus.Diagram _root_.Diagram

variable {n m : ℕ}

/-- A word of a braid on other than one strand can be lengthened, without changing the element of
the free group, until a letter crosses at every position. -/
theorem exists_word_covering (hn : n ≠ 1) (w : List (Fin (n - 1) × Bool)) :
    ∃ v : List (Fin (n - 1) × Bool), FreeGroup.mk v = FreeGroup.mk w ∧
      ∀ p < n, ∃ a ∈ v, p = a.1.val ∨ p = a.1.val + 1 := by
  refine ⟨w ++ (List.finRange (n - 1)).flatMap fun i => [(i, true), (i, false)], ?_,
    fun p hp => ?_⟩
  · have key : ∀ l : List (Fin (n - 1)),
        FreeGroup.mk (l.flatMap fun i => [(i, true), (i, false)]) = 1 := by
      intro l
      induction l with
      | nil => rfl
      | cons i l ih =>
        rw [List.flatMap_cons, ← FreeGroup.mul_mk, ih, mul_one]
        exact Quot.sound (FreeGroup.Red.Step.not (L₁ := []) (L₂ := []))
    rw [← FreeGroup.mul_mk, key, mul_one]
  · refine ⟨(⟨min p (n - 2), by omega⟩, true), List.mem_append_right _ ?_, by simp; omega⟩
    exact List.mem_flatMap.2 ⟨_, List.mem_finRange _, List.mem_cons_self⟩

/-- A closure of a braid on other than one strand has a tangle diagram. -/
theorem exists_isDiagramOf_of_isClosure (hn : n ≠ 1) {β : Braid.BraidGroup n}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (h : Braid.IsClosure β L) : ∃ D : TangleDiagram [] [], D.IsDiagramOf L := by
  obtain ⟨w, L₀, -, hL₀, hiso⟩ := h
  obtain ⟨v, hv, hall⟩ := exists_word_covering hn w
  obtain ⟨L₁, hL₁, hiso₁⟩ :=
    hL₀.exists_isotopic_of_mk_eq (congrArg (Braid.BraidGroup.mk n) hv.symm)
  obtain ⟨o, ho, hcarry⟩ := ClosedWord.exists_isoCarrying (w := v) hall
  exact ⟨ClosedWord.diagram v, o, ho,
    (hL₁.isDiagramOf.of_isotopic (hiso₁.symm.trans hiso)).of_isoCarrying hcarry.symm⟩

/-- **Every link has a diagram**: every oriented link in `ℝ³`, with any number of components, is
drawn by a tangle diagram without ends. -/
theorem exists_isDiagramOf
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m) :
    ∃ D : TangleDiagram [] [], D.IsDiagramOf L := by
  obtain ⟨L₁, h01, hbr⟩ := L.exists_isotopic_braided
  obtain ⟨N, β, hβ⟩ := Braid.IsBraided.exists_isClosure (K := L₁) hbr
  have h := hβ.of_isotopic h01.symm
  rcases eq_or_ne N 1 with rfl | hN
  · exact exists_isDiagramOf_of_isClosure (by norm_num) (h.stabilise 0 rfl true)
  · exact exists_isDiagramOf_of_isClosure hN h

end KernelCalculus.CautisKamnitzer
