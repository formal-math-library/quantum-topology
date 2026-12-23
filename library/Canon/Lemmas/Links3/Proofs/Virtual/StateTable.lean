/-
The table of the states of a code and the three-variable bracket.
-/
import Canon.Lemmas.Links3.Proofs.Virtual.SmoothingSum
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CurlCableBrackets

/-!
# The table of the states of a code

`Canon.stateTable` lists, for each state of a code without free circles, the number of its
`B`-smoothings and that of its circles. These are the data in the three-variable bracket of a
virtual link diagram with this code: its terms are the entries of the table.

## Main results

* `Published3.Links.bracketABd_eq_sum`: the bracket as a sum over the states of the code.
* `Published3.Links.bracketABd_eq_stateTable`: the bracket read off from the table.
-/

namespace Published3.Links

open AddMonoidAlgebra

/-- The bracket `[D](A, B, d)` of a virtual link diagram is the sum over the states of the code of
its classical crossings. -/
theorem bracketABd_eq_sum {V : Virtual.LinkDiagram} {D : Canon.UnorientedDiagram}
    (h : IsClassicalCode V D) :
    V.bracketABd = ∑ B : Finset (Fin D.numCrossings),
      single ((D.numCrossings - B.card, B.card), (D.stateCircles B : ℤ) - 1) 1 := by
  have hpow (i j k : ℕ) : (single ((1, 0), 0) 1 ^ i * single ((0, 1), 0) 1 ^ j *
      single ((0, 0), 1) 1 ^ k : AddMonoidAlgebra ℤ ((ℕ × ℕ) × ℤ)) =
        single ((i, j), (k : ℤ)) 1 := by
    simp [single_pow, single_mul_single]
  have hd (i j k : ℕ) : (single ((i, j), (k : ℤ) - 1) 1 : AddMonoidAlgebra ℤ ((ℕ × ℕ) × ℤ)) =
      single ((i, j), (k : ℤ)) 1 * single ((0, 0), -1) 1 := by
    simp [single_mul_single, sub_eq_add_neg]
  have key := smoothingSum_eq_bracketABd h (R := AddMonoidAlgebra ℤ ((ℕ × ℕ) × ℤ))
    (single ((1, 0), 0) 1) (single ((0, 1), 0) 1) (single ((0, 0), 1) 1)
  simp only [Canon.UnorientedDiagram.smoothingSum, hpow, Virtual.LinkDiagram.bracketABd,
    coeff_sum] at key
  rw [← Finsupp.sum_finsetSum_index (by simp) (by intros; push_cast; ring)] at key
  simp only [coeff_single, Finsupp.sum_single_index, Int.cast_zero, zero_mul, Int.cast_one, one_mul,
    sub_add_cancel, Int.toNat_natCast] at key
  simp only [hd, ← Finset.sum_mul, key, Virtual.LinkDiagram.bracketABd]

/-- The table lists the numbers of `B`-smoothings and of circles of the states. -/
theorem stateTable_eq {n : ℕ} {t : Fin n × Fin 4 → Fin n × Fin 4} (ht : t.Involutive)
    (ht' : ∀ x, t x ≠ x) :
    Canon.stateTable t = Finset.univ.val.map fun B => (B.card,
      Canon.UnorientedDiagram.stateCircles ⟨n, 0, ht.toPerm, ht, ht'⟩ B) := by
  let D : Canon.UnorientedDiagram := ⟨n, 0, ht.toPerm, ht, ht'⟩
  refine Multiset.map_congr rfl fun B _ => congrArg (Prod.mk _) ?_
  show _ = Canon.numClassesUnder D.edge (D.smoothPartner B) + 0
  rw [Canon.numClassesUnder_eq_card_leadsPath D.edge_edge (D.smoothPartner_involutive B)
    Canon.slotIndex Canon.slotIndex_injective, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin, Nat.mul_comm]
  rfl

/-- **The bracket read off from the table of the states**, for every virtual link diagram whose
classical crossings have the given edges. -/
theorem bracketABd_eq_stateTable {V : Virtual.LinkDiagram} {n : ℕ}
    {t : Fin n × Fin 4 → Fin n × Fin 4} {ht : t.Involutive} {ht' : ∀ x, t x ≠ x}
    (h : IsClassicalCode V ⟨n, 0, ht.toPerm, ht, ht'⟩) :
    V.bracketABd = ((Canon.stateTable t).map fun p =>
      single ((n - p.1, p.1), (p.2 : ℤ) - 1) 1).sum := by
  rw [bracketABd_eq_sum h, stateTable_eq ht ht', Multiset.map_map]
  rfl

end Published3.Links
