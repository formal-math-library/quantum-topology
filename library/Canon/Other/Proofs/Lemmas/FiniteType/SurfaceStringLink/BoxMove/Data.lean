import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.SlabTangle

/-!
# The finite data of a box move

A box move is described, up to congruence modulo heavier moves, by finite data: the tree word,
the obstacles, the component at each slot and the order in which the components pass the ends
of the slots.

## Main definitions

* `Canon.SlabTangle.MoveData`: the data, of which there are finitely many of each size;
* `Canon.SlabTangle.IsDataMove`: a box move with given data.
-/

noncomputable section

open scoped Manifold ContDiff
open Set

namespace Canon.SlabTangle

variable {n h : ℕ}

/-- The component `k` of a tangle together with the fixed lines, all parametrised: an arc of the
tangle or a fixed line by its height. -/
def component (γ : SlabTangle n h) : Fin n ⊕ Fin h → ℝ → EuclideanSpace ℝ (Fin 3) :=
  Sum.elim γ.toFun fun j z => !₂[((n + j : ℕ) : ℝ) + 1, 0, z]

/-- The data of a box move on `N + 2` slots: the word of a tree or of its inverse, the component
at each slot and the order of the ends of the slots along the components, `false` for a lower
end. -/
structure MoveData (n h N : ℕ) where
  /-- The word of a tree or of its inverse. -/
  word : BraidWord (N + 2)
  isTreeWord : BraidWord.IsTreeWord N word ∨ BraidWord.IsTreeWord N (BraidWord.invWord word)
  /-- The component at each slot. -/
  colour : Fin (N + 2) → Fin n ⊕ Fin h
  exists_inl : ∃ p i, colour p = Sum.inl i
  /-- Whether the end `a` comes no later than the end `b` on a common component. -/
  le : Fin (N + 2) × Bool → Fin (N + 2) × Bool → Bool

/-- The obstacles: the slots on fixed lines. -/
def MoveData.obstacles {N : ℕ} (d : MoveData n h N) : Finset (Fin (N + 2)) :=
  Finset.univ.filter fun p => (d.colour p).isRight

/-- The weight: the number of nodes and of slots off the obstacles. -/
def MoveData.weight {N : ℕ} (d : MoveData n h N) : ℕ := N + (N + 2 - d.obstacles.card)

/-- A box move with the data `d`. -/
def IsDataMove {N : ℕ} (d : MoveData n h N) (γ γ' : SlabTangle n h) : Prop :=
  ∃ (X : Fin (N + 2) → Set (EuclideanSpace ℝ (Fin 3)))
    (e : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (s : Fin (N + 2) × Bool → ℝ),
    IsInsertion d.obstacles (BraidGroup.ofWord d.word) X ∧ IsInserted e d.obstacles X γ γ' ∧
    (∀ a, s a ∈ Icc (0 : ℝ) 1 ∧ γ.component (d.colour a.1) (s a) =
      e (BraidWord.strand ([] : BraidWord (N + 2)) a.1 (if a.2 then 2 else -1))) ∧
    ∀ a b, d.le a b = true ↔ d.colour a.1 = d.colour b.1 ∧ s a ≤ s b

theorem MoveData.obstacles_ne_univ {N : ℕ} (d : MoveData n h N) : d.obstacles ≠ Finset.univ := by
  obtain ⟨p, i, hp⟩ := d.exists_inl
  intro hu
  have := hu ▸ Finset.mem_univ p
  simp [obstacles, hp] at this

/-- A move with data is a box move of its weight. -/
theorem IsDataMove.isBoxMove {N : ℕ} {d : MoveData n h N} {γ γ' : SlabTangle n h}
    (hm : IsDataMove d γ γ') : IsBoxMove d.weight γ γ' :=
  let ⟨X, e, _, hX, he, _⟩ := hm
  ⟨N, d.word, d.obstacles, X, e, d.isTreeWord, d.obstacles_ne_univ, le_rfl, hX, he⟩

end Canon.SlabTangle
