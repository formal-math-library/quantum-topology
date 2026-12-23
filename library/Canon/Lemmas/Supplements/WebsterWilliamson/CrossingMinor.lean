import Canon.Lemmas.Supplements.WebsterWilliamson.BigCell
import Canon.StatementNotions.WebsterWilliamson.DiagramCell
import Canon.StatementNotions.WebsterWilliamson.DiagramStack

/-!
# The minors of the crossings of a labelled diagram

The matrix of a crossing lies in the big Bruhat cell if and only if one of its minors is a unit. The
groups of the edges multiply this minor by units.

## Main definitions and results

* `WebsterWilliamson.LabelledDiagram.minor`: the minor of a crossing.
* `WebsterWilliamson.LabelledDiagram.associated_minor`: the edges multiply it by units.
* `WebsterWilliamson.LabelledDiagram.mem_bigCell_iff`: the equation of the big Bruhat cell.
-/

open Matrix

noncomputable section

namespace WebsterWilliamson

section Blocks

variable {A : Type*} [CommRing A] {i j i' j' m : ℕ}

theorem submatrix_blocks (h : i + j = m) (p : GL (Fin i) A × GL (Fin j) A) :
    (blocks h p).1.submatrix (finSumFinEquiv.trans (finCongr h))
        (finSumFinEquiv.trans (finCongr h)) = fromBlocks p.1.1 0 0 p.2.1 :=
  (reindex _ _).symm_apply_apply _

/-- Block diagonal matrices on both sides change the lower left minor of a matrix by units. -/
theorem associated_det_submatrix (h : j' + i' = i + j) (hj : j' = j)
    (p : GL (Fin i) A × GL (Fin j) A) (q : GL (Fin j') A × GL (Fin i') A) (x : GL (Fin (i + j)) A) :
    Associated ((blocks rfl p * x * (blocks h q)⁻¹).1.submatrix (Fin.natAdd i)
      (Fin.castLE (Nat.le_add_left j i))).det
        (x.1.submatrix (Fin.natAdd i) (Fin.castLE (Nat.le_add_left j i))).det := by
  subst hj
  obtain rfl : i' = i := by omega
  have key (q : GL (Fin j') A × GL (Fin i') A) : (blocks rfl p * x * blocks h q).1.submatrix
      (Fin.natAdd i') (Fin.castLE (Nat.le_add_left j' i')) =
        p.2.1 * x.1.submatrix (Fin.natAdd i') (Fin.castLE (Nat.le_add_left j' i')) * q.1.1 := by
    let e := (finSumFinEquiv (m := i') (n := j')).trans (finCongr rfl)
    let e' := (finSumFinEquiv (m := j') (n := i')).trans (finCongr h)
    have h' : (blocks rfl p * x * blocks h q).1.submatrix e e' =
        fromBlocks p.1.1 0 0 p.2.1 * x.1.submatrix e e' * fromBlocks q.1.1 0 0 q.2.1 := by
      rw [← submatrix_blocks rfl, ← submatrix_blocks h, submatrix_mul_equiv, submatrix_mul_equiv]
      rfl
    replace h' := congr(($h').toBlocks₂₁)
    rw [← fromBlocks_toBlocks (x.1.submatrix e e'), fromBlocks_multiply, fromBlocks_multiply,
      toBlocks_fromBlocks₂₁] at h'
    simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero] at h'
    exact h'
  rw [← map_inv, key, det_mul, det_mul]
  exact (associated_mul_unit_left _ _ ((isUnit_iff_isUnit_det _).1 q⁻¹.1.isUnit)).trans
    (associated_unit_mul_left _ _ ((isUnit_iff_isUnit_det _).1 p.2.isUnit))

end Blocks

namespace LabelledDiagram

open QuotientStack

variable {D : LabelledDiagram} {A B : Type} [CommRing A] [CommRing B] (c : D.Crossing)

/-- The minor of the last rows and the first columns of the matrix of a crossing. Their number is
the label of the strand `1` of the crossing. -/
def minor (x : D.VertexSpace A) : A :=
  ((x (.inr c)).1.submatrix (Fin.natAdd _) (Fin.castLE (Nat.le_add_left _ _))).det

variable {k : Type} [CommRing k] [Algebra k A] [Algebra k B]

theorem associated_minor (t : (diagramStack D k).Group A) (x : (diagramStack D k).Points A) :
    Associated (minor c (t • x : (diagramStack D k).Points A)) (minor c x) :=
  associated_det_submatrix (D.rank_starting c) (D.label_starting _) _ _ _

theorem map_minor (f : A →ₐ[k] B) (x : (diagramStack D k).Points A) :
    f (minor c x) = minor c (mapPoint f x) :=
  f.toRingHom.map_det _

instance : Finite D.Crossing :=
  have := D.finite
  .of_injective (fun c ↦ D.ending (.inr (c, 0))) fun _ _ h ↦
    congrArg Prod.fst (Sum.inr_injective (D.ending.injective h))

/-- The matrix of a crossing lies in the big Bruhat cell if and only if its minor is a unit. -/
theorem mem_bigCell_iff (x : D.VertexSpace A) :
    x (.inr c) ∈ bigCell (D.label (D.ending (.inr (c, 0)))) (D.label (D.ending (.inr (c, 1)))) A ↔
      IsUnit (minor c x) :=
  Supplements.WebsterWilliamson.isCompl_flag_map_iff _

end LabelledDiagram

end WebsterWilliamson
