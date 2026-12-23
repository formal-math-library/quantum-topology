import Canon.Other.Proofs.Lemmas.QuantumGroup.RepresentationRingSL.VectorProduct
import Canon.RootSystem.SlPartition

/-!
# The dominant weight of a shape with a bounded number of rows

`Canon.BoundedShape n k` is the set of the Young diagrams with `k` boxes and at most `n` rows,
written as sequences of `n` row lengths.  The dominant weight of such a sequence is the official
weight of its diagram.

## Main results

* `Published3.Links.ShapeWeight.exists_equiv`: the bijection with the Young diagrams, under which
  the weights agree.
* `Published3.Links.ShapeWeight.dominantWeight_eq`: the weight, for every diagram with the given
  row lengths.
-/

namespace Published3.Links.ShapeWeight

open Canon YoungDiagram

variable {n k : ℕ}

/-- **The weights agree** for a shape and a Young diagram whose first `n` rows have the lengths of
the shape. -/
theorem dominantWeight_eq (μ : BoundedShape n k) (Y : YoungDiagram)
    (h : ∀ i : Fin n, Y.rowLen i = μ.1 i) :
    (BoundedShape.dominantWeight μ).1 = YoungDiagram.slWeight Y n :=
  funext fun j => congrArg₂ (fun a b : ℕ => (a : ℤ) - b)
    (h ⟨j, by omega⟩).symm (h ⟨j + 1, by omega⟩).symm

/-- A Young diagram with at most `n` rows has as many boxes as its first `n` rows together. -/
theorem sum_rowLen {Y : YoungDiagram} (h : Y.colLen 0 ≤ n) :
    ∑ i : Fin n, Y.rowLen i = Y.card := by
  rw [Fin.sum_univ_eq_sum_range fun i => Y.rowLen i]
  refine (Finset.sum_congr rfl fun i _ => Y.rowLen_eq_card).trans
    (Finset.card_eq_sum_card_fiberwise (s := Y.cells) fun c hc => ?_).symm
  exact Finset.mem_coe.2 (Finset.mem_range.2 ((mem_iff_lt_colLen.1
    (Y.up_left_mem le_rfl (Nat.zero_le _) (show (c.1, c.2) ∈ Y from hc))).trans_le h))

/-- The Young diagram of a shape. -/
def diagram (μ : BoundedShape n k) : YoungDiagram :=
  ofRowLens (List.ofFn μ.1) μ.antitone.sortedGE_ofFn

/-- The rows of the diagram of a shape have the lengths of the shape. -/
theorem rowLen_diagram (μ : BoundedShape n k) (i : Fin n) : (diagram μ).rowLen i = μ.1 i := by
  have h := rowLen_ofRowLens (hw := μ.antitone.sortedGE_ofFn)
    (i.cast (List.length_ofFn (f := μ.1)).symm)
  exact h.trans (List.getElem_ofFn _)

/-- The diagram of a shape has at most `n` rows. -/
theorem colLen_diagram (μ : BoundedShape n k) : (diagram μ).colLen 0 ≤ n := by
  refine not_lt.1 fun h => ?_
  obtain ⟨h', -⟩ := mem_ofRowLens.1 (mem_iff_lt_colLen.2 h)
  exact absurd h' (by simp)

/-- **The shapes with at most `n` rows and `k` boxes are the Young diagrams** with at most `n` rows
and `k` boxes, and the dominant weight of a shape is the official weight of its diagram. -/
theorem exists_equiv (n k : ℕ) :
    ∃ e : BoundedShape n k ≃ {Y : YoungDiagram // Y.card = k ∧ Y.colLen 0 ≤ n},
      ∀ μ, (∀ i : Fin n, (e μ).1.rowLen i = μ.1 i) ∧
        (BoundedShape.dominantWeight μ).1 = YoungDiagram.slWeight (e μ).1 n := by
  have hc (μ : BoundedShape n k) : (diagram μ).card = k :=
    (sum_rowLen (colLen_diagram μ)).symm.trans
      ((Finset.sum_congr rfl fun i _ => rowLen_diagram μ i).trans μ.sum_eq)
  refine ⟨⟨fun μ => ⟨diagram μ, hc μ, colLen_diagram μ⟩, fun Y => ⟨fun i => Y.1.rowLen i,
    fun i j hij => Y.1.rowLen_anti _ _ hij, (sum_rowLen Y.2.2).trans Y.2.1⟩, fun μ =>
      Subtype.ext (funext (rowLen_diagram μ)), fun Y => Subtype.ext (SetLike.ext fun c => ?_)⟩,
    fun μ => ⟨rowLen_diagram μ, dominantWeight_eq μ _ (rowLen_diagram μ)⟩⟩
  rw [mem_iff_lt_rowLen (i := c.1) (j := c.2), mem_iff_lt_rowLen (i := c.1) (j := c.2)]
  by_cases hi : c.1 < n
  · exact iff_of_eq (congrArg (c.2 < ·) (rowLen_diagram _ ⟨c.1, hi⟩))
  · have key (Z : YoungDiagram) (hZ : Z.colLen 0 ≤ n) : ¬ c.2 < Z.rowLen c.1 := fun h =>
      hi ((mem_iff_lt_colLen.1 (Z.up_left_mem le_rfl (Nat.zero_le _)
        (mem_iff_lt_rowLen.2 h))).trans_le hZ)
    exact iff_of_false (key _ (colLen_diagram _)) (key _ Y.2.2)

end Published3.Links.ShapeWeight
