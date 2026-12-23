/-
Weights equal to 2π on every edge do not make a shape fully balanced.
-/
import Canon.QuantumTeichmuller.KnotTriangulations
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# A triangulation with boundary all whose edges have weight `2π`

Three positive tetrahedra are glued along five pairs of sides.  Each of the three edges reaches
the boundary, which consists of two sides, and for the angles below, multiples of `π / 6`, each
has weight `2π`.  So the condition that all edges be internal cannot be dropped from the
definition of a fully balanced shape, which implies that the triangulation is closed.

* `Shape.IsFullyBalanced.isClosed`: a fully balanced triangulation is closed.
* `exists_weight_two_pi_not_isFullyBalanced`: the example.
-/

noncomputable section

open TuraevViro

namespace QuantumTeichmuller.OrderedTriangulation

/-- A fully balanced triangulation is closed. -/
theorem Shape.IsFullyBalanced.isClosed {X : OrderedTriangulation} {α : X.Shape}
    (h : α.IsFullyBalanced) : X.IsClosed := fun ⟨t, i⟩ hs =>
  (h (X.edge t ⟨{i.succAbove 0, i.succAbove 1},
    Finset.card_pair (Fin.succAbove_right_injective.ne (by decide))⟩)).1 t i _ hs
      (by simp [Fin.ne_succAbove i]) rfl

/-- The pairs of glued sides of the example; the sides `(0, 0)` and `(1, 1)` are free. -/
def chainGluing (s : Fin 3 × Fin 4) : Fin 3 × Fin 4 :=
    if s = (0, 1) then (2, 0) else if s = (0, 2) then (1, 3) else if s = (0, 3) then (2, 2)
    else if s = (1, 0) then (2, 3) else if s = (1, 2) then (2, 1) else if s = (1, 3) then (0, 2)
    else if s = (2, 0) then (0, 1) else if s = (2, 1) then (1, 2) else if s = (2, 2) then (0, 3)
    else if s = (2, 3) then (1, 0) else s

/-- Three positive tetrahedra glued along five pairs of sides, two sides left in the boundary. -/
@[reducible] def threeChains : OrderedTriangulation where
  Tet := Fin 3
  sign _ := 1
  partner := chainGluing
  partner_involutive := by unfold Function.Involutive; decide
  sign_partner := by decide

/-- The edges of the tetrahedra that form the three edges, each list ordered by gluings. -/
def chain : Fin 3 → List (Fin 3 × TetEdge) :=
  ![[(0, ⟨{1, 2}, rfl⟩), (2, ⟨{1, 3}, rfl⟩), (0, ⟨{0, 3}, rfl⟩), (1, ⟨{0, 2}, rfl⟩)],
    [(0, ⟨{1, 3}, rfl⟩), (1, ⟨{1, 2}, rfl⟩), (2, ⟨{0, 1}, rfl⟩), (0, ⟨{0, 1}, rfl⟩),
      (1, ⟨{0, 1}, rfl⟩), (2, ⟨{0, 2}, rfl⟩), (1, ⟨{1, 3}, rfl⟩), (2, ⟨{2, 3}, rfl⟩),
      (0, ⟨{2, 3}, rfl⟩)],
    [(1, ⟨{0, 3}, rfl⟩), (2, ⟨{0, 3}, rfl⟩), (0, ⟨{0, 2}, rfl⟩), (2, ⟨{1, 2}, rfl⟩),
      (1, ⟨{2, 3}, rfl⟩)]]

/-- The list containing an edge of a tetrahedron. -/
def chainOf (x : Fin 3 × TetEdge) : Fin 3 :=
  if x ∈ chain 0 then 0 else if x ∈ chain 1 then 1 else 2

/-- The edge before `x` in its list, `x` itself for the first one. -/
def chainPred (x : Fin 3 × TetEdge) : Fin 3 × TetEdge :=
  (chain (chainOf x)).getD ((chain (chainOf x)).idxOf x - 1) x

/-- The first edge of a list. -/
def chainHead (d : Fin 3) : Fin 3 × TetEdge :=
  (chain d).headD (0, ⟨{0, 1}, rfl⟩)

/-- The lists are the edges of the triangulation. -/
theorem threeChains_edge_eq_iff (x : Fin 3 × TetEdge) (d : Fin 3) :
    threeChains.edge x.1 x.2 = threeChains.edge (chainHead d).1 (chainHead d).2 ↔
      chainOf x = d := by
  have hinv : ∀ (x : Fin 3 × TetEdge) (i : Fin 4) (j k : Fin 3),
      chainGluing (x.1, i) ≠ (x.1, i) → x.2.1 = {i.succAbove j, i.succAbove k} →
      ∀ y : Fin 3 × TetEdge, y.1 = (chainGluing (x.1, i)).1 →
        y.2.1 = {(chainGluing (x.1, i)).2.succAbove j,
          (chainGluing (x.1, i)).2.succAbove k} → chainOf x = chainOf y := by
    set_option synthInstance.maxSize 256 in decide +kernel
  have hstep : ∀ x : Fin 3 × TetEdge, chainPred x = x ∨ ∃ (i : Fin 4) (j k : Fin 3),
      chainGluing ((chainPred x).1, i) ≠ ((chainPred x).1, i) ∧
        x.1 = (chainGluing ((chainPred x).1, i)).1 ∧
        (chainPred x).2.1 = {i.succAbove j, i.succAbove k} ∧
        x.2.1 = {(chainGluing ((chainPred x).1, i)).2.succAbove j,
          (chainGluing ((chainPred x).1, i)).2.succAbove k} := by
    decide +kernel
  have hroot : ∀ x : Fin 3 × TetEdge, chainPred^[8] x = chainHead (chainOf x) := by
    decide +kernel
  have hhead : ∀ d, chainOf (chainHead d) = d := by decide +kernel
  have hpred : ∀ (n : ℕ) (x : Fin 3 × TetEdge),
      Quot.mk threeChains.EdgeStep (chainPred^[n] x) = Quot.mk threeChains.EdgeStep x := by
    intro n
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih =>
      intro x
      rw [Function.iterate_succ_apply, ih]
      rcases hstep x with h | h
      · rw [h]
      · exact Quot.sound h
  refine ⟨fun h => ?_, fun h => ?_⟩
  · exact (congrArg (Quot.lift chainOf fun a b ⟨i, j, k, hp, h₁, h₂, h₃⟩ =>
      hinv a i j k hp h₂ b h₁ h₃) h).trans (hhead d)
  · subst h
    exact (hpred 8 x).symm.trans (congrArg (Quot.mk _) (hroot x))

/-- Every edge may have weight `2π` on a triangulation with boundary. -/
theorem exists_weight_two_pi_not_isFullyBalanced :
    ∃ (X : OrderedTriangulation) (α : X.Shape),
      (∀ d, α.weight d = 2 * Real.pi) ∧ ¬ α.IsFullyBalanced := by
  classical
  let n : Fin 3 → Fin 3 → ℕ := ![![1, 1, 4], ![1, 3, 2], ![1, 1, 4]]
  let α : threeChains.Shape :=
    { angle := fun t j => n t j * (Real.pi / 6)
      angle_pos := fun t j => by
        have : 0 < n t j := by revert t j; decide
        positivity
      sum_angle := fun t => by
        have : ∑ j, n t j = 6 := by revert t; decide
        rw [← Finset.sum_mul, ← Nat.cast_sum, this]
        push_cast
        ring }
  refine ⟨threeChains, α, fun d => ?_, fun h => h.isClosed (0, 0) (by decide)⟩
  obtain ⟨d, rfl⟩ : ∃ k, threeChains.edge (chainHead k).1 (chainHead k).2 = d := by
    obtain ⟨⟨t, s⟩, rfl⟩ := Quot.exists_rep d
    exact ⟨chainOf (t, s), ((threeChains_edge_eq_iff (t, s) _).2 rfl).symm⟩
  have hsum : ∀ k : Fin 3, (∑ x : Fin 3 × TetEdge,
      if chainOf x = k then n x.1 x.2.parameterIndex else 0) = 12 := by
    decide +kernel
  calc α.weight _ = ∑ x : Fin 3 × TetEdge,
        ((if chainOf x = d then n x.1 x.2.parameterIndex else 0 : ℕ) : ℝ) * (Real.pi / 6) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [threeChains_edge_eq_iff x d]
        split <;> simp [α]
    _ = 2 * Real.pi := by
        rw [← Finset.sum_mul, ← Nat.cast_sum, hsum d]
        push_cast
        ring

end QuantumTeichmuller.OrderedTriangulation

end
