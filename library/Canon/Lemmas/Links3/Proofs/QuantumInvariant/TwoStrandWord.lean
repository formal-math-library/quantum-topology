import Canon.Lemmas.QuantumInvariant.Sl2Braiding
import Canon.Lemmas.YangBaxter.OpenStrand

/-!
# Braid words on two strands

`QuantumInvariant.twoStrandOp` multiplies the matrices of the letters of a braid word on two
strands.  In the basis of pure tensors it is the matrix of the official representation of the braid
group on two strands; there the last letter of a word acts first, so the word is read backwards.

## Main results

* `Published3.Links.TwoStrandWord.braidGroupRepresentation_mk_reverse`
-/

namespace Published3.Links.TwoStrandWord

open QuantumGroup QuantumInvariant
open scoped TensorProduct

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Type*} [Field K]

/-- There are no relations between the generators of the braid group on two strands. -/
theorem braidWordHom_two_relations {V : Type*} [AddCommGroup V] [Module K V]
    (c : V ⊗[K] V ≃ₗ[K] V ⊗[K] V) :
    ∀ r ∈ (CoxeterMatrix.A (2 - 1)).braidRelationsSet, braidWordHom c 2 r = 1 := by
  rintro _ ⟨⟨i, j⟩, rfl⟩
  rw [Function.uncurry_apply_pair, CoxeterMatrix.braidRelation, map_mul, map_inv, mul_inv_eq_one]
  obtain rfl : i = j := Fin.ext (by omega)
  rfl

/-- **The operator of a braid word on two strands** is that of the official representation of the
braid group given by the same invertible matrix, for the word read backwards. -/
theorem braidGroupRepresentation_mk_reverse (c : Matrix (ι × ι) (ι × ι) K) (hc : IsUnit c.det)
    (w : List (Fin (2 - 1) × Bool)) :
    let b := (Pi.basisFun K ι).tensorProduct (Pi.basisFun K ι)
    (braidGroupRepresentation (Matrix.toLinearEquiv b c hc) 2 (braidWordHom_two_relations _)
        (PresentedGroup.mk _ (FreeGroup.mk w.reverse))).toLinearMap =
      TensorPower.tensorSquareEquiv.conj (Matrix.toLin b b (twoStrandOp c w)) := by
  intro b
  show (braidWordHom (Matrix.toLinearEquiv b c hc) 2 (FreeGroup.mk w.reverse)).toLinearMap = _
  induction w with
  | nil =>
    rw [twoStrandOp, Matrix.toLin_one, LinearEquiv.conj_id]
    rfl
  | cons l w ih =>
    rw [List.reverse_cons, ← FreeGroup.mul_mk, map_mul, twoStrandOp, Matrix.toLin_mul b b b,
      LinearEquiv.conj_comp, ← ih]
    refine congrArg (LinearMap.comp (braidWordHom _ 2 (FreeGroup.mk w.reverse)).toLinearMap)
      (a₁ := (braidWordHom _ 2 (FreeGroup.mk [l])).toLinearMap) ?_
    obtain ⟨i, e⟩ := l
    obtain rfl : i = (0 : Fin 1) := Fin.ext (by omega)
    cases e
    · exact OpenStrand.braidWordHom_two_mk_false _
    · exact OpenStrand.braidWordHom_two_mk_true _

end Published3.Links.TwoStrandWord
