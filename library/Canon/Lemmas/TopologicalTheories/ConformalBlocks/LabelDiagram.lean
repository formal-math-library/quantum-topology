/-
The labels of level K of sl(N) are the diagrams with fewer than N rows and at most K columns.
-/
import Canon.TopologicalTheories.ConformalBlocks.Labels
import Canon.Lemmas.VerlindeSL.RotatedComplementDual
import Canon.Homfly.SUNSkein

/-!
# The diagram of a label

## Main results

* `FarTopology.ConformalBlocks.LevelLabel.bijective_toAdmissible`: the labels are, by their
  diagrams, the diagrams with fewer than `N` rows and at most `K` columns.
* `FarTopology.ConformalBlocks.LevelLabel.diagram_dual_eq_sunDual`: the involution of the labels is
  `μ ↦ μ†` on diagrams.
-/

open QuantumGroup ModularFunctor

namespace FarTopology.ConformalBlocks.LevelLabel

variable {N : ℕ} {hN : 2 ≤ N} {K : ℕ}

/-- The rows from the `N - 1`st on are empty. -/
theorem rowLength_eq_zero (a : LevelLabel hN K) {i : ℕ} (hi : N - 1 ≤ i) : a.rowLength i = 0 :=
  Finset.sum_eq_zero fun _ _ => if_neg (by omega)

/-- The rows of the diagram have the lengths `rowLength`. -/
theorem diagram_rowLen (a : LevelLabel hN K) (i : ℕ) : a.diagram.rowLen i = a.rowLength i := by
  rw [diagram, YoungDiagram.rowLen_ofRowFun]
  split_ifs with h
  · rfl
  · exact (a.rowLength_eq_zero (by omega)).symm

/-- The coordinate `i` is the excess of the row `i` over the next one. -/
theorem rowLength_eq_weight_add (a : LevelLabel hN K) (i : Fin (N - 1)) :
    a.rowLength i = (a.weight.1 i).toNat + a.rowLength ((i : ℕ) + 1) := by
  have h : ∀ j : Fin (N - 1), (if (i : ℕ) ≤ j then (a.weight.1 j).toNat else 0) =
      (if j = i then (a.weight.1 j).toNat else 0) +
        if (i : ℕ) + 1 ≤ j then (a.weight.1 j).toNat else 0 := fun j => by
    simp only [Fin.ext_iff]
    split_ifs <;> omega
  simp only [rowLength, h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- The diagram has fewer than `N` rows and at most `K` columns. -/
theorem diagram_admissible (a : LevelLabel hN K) :
    a.diagram ∈ YoungDiagram.admissible N K := by
  refine ⟨?_, ?_⟩
  · have h : (a.rowLength 0 : ℤ) = ∑ i, a.weight.1 i := by
      simp only [rowLength, Nat.zero_le, if_true, Nat.cast_sum]
      exact Finset.sum_congr rfl fun j _ => Int.toNat_of_nonneg (a.nonneg_and_sum_le.1 j)
    rw [diagram_rowLen]
    exact_mod_cast h.le.trans a.nonneg_and_sum_le.2
  · have := YoungDiagram.colLen_ofRowFun_le (N - 1) a.rowLength a.rowLength_anti
    rw [diagram]
    omega

/-- The diagram determines the label. -/
theorem diagram_injective : Function.Injective (diagram (hN := hN) (K := K)) := fun a b h =>
  Subtype.ext <| funext fun i => by
    have ha := a.rowLength_eq_weight_add i
    have hb := b.rowLength_eq_weight_add i
    rw [← diagram_rowLen, ← diagram_rowLen, h, diagram_rowLen, diagram_rowLen] at ha
    have h1 := a.nonneg_and_sum_le.1 i
    have h2 := b.nonneg_and_sum_le.1 i
    change a.weight.1 i = b.weight.1 i
    omega

/-- **The labels of level `K` are the diagrams with fewer than `N` rows and at most `K`
columns.** -/
theorem bijective_toAdmissible :
    Function.Bijective fun a : LevelLabel hN K =>
      (⟨a.diagram, a.diagram_admissible⟩ : YoungDiagram.admissible N K) := by
  have hinj : Function.Injective fun a : LevelLabel hN K =>
      (⟨a.diagram, a.diagram_admissible⟩ : YoungDiagram.admissible N K) :=
    fun a b h => diagram_injective (congrArg Subtype.val h)
  have hcard : Nat.card (YoungDiagram.admissible N K) = Nat.card (LevelLabel hN K) :=
    YoungDiagram.natCard_admissible hN
  have : Nonempty (LevelLabel hN K) := ⟨LabelSet.one⟩
  have : Finite (YoungDiagram.admissible N K) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact Nat.card_pos.ne')
  exact hinj.bijective_of_nat_card_le hcard.le

/-- The diagram of `λ†` is that of `λ` taken from the rectangle with `N` rows, turned by a half
turn. -/
theorem diagram_dual_eq_sunDual (a : LevelLabel hN K) :
    (LabelSet.dual a).diagram = YoungDiagram.sunDual N a.diagram := by
  refine YoungDiagram.eq_of_forall_rowLen fun i => ?_
  rw [show YoungDiagram.sunDual N a.diagram = a.diagram.rotatedComplement N from
      YoungDiagram.ext rfl, YoungDiagram.rowLen_rotatedComplement, diagram_rowLen, diagram_rowLen,
    diagram_rowLen]
  split_ifs with h
  · have hsum : (LabelSet.dual a).rowLength i + a.rowLength (N - 1 - i) = a.rowLength 0 := by
      simp only [rowLength]
      rw [← Equiv.sum_comp Fin.revPerm fun k : Fin (N - 1) =>
        if i ≤ (k : ℕ) then ((LabelSet.dual a).weight.1 k).toNat else 0, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [show (LabelSet.dual a).weight.1 (Fin.revPerm k) = a.weight.1 k from
        congrArg a.weight.1 (Fin.rev_rev k)]
      simp only [Fin.revPerm_apply, Fin.val_rev, Nat.zero_le, if_true]
      split_ifs <;> omega
    omega
  · exact rowLength_eq_zero _ (by omega)

/-- The trivial label has the empty diagram. -/
theorem diagram_one_eq_bot : (LabelSet.one : LevelLabel hN K).diagram = ⊥ := by
  refine YoungDiagram.eq_of_forall_rowLen fun i => ?_
  rw [diagram_rowLen]
  refine (Finset.sum_eq_zero fun j _ => by split_ifs <;> rfl).trans ?_
  by_contra h
  exact YoungDiagram.notMem_bot _ (YoungDiagram.mem_iff_lt_rowLen.2
    (Nat.pos_of_ne_zero (Ne.symm h)))

end FarTopology.ConformalBlocks.LevelLabel
