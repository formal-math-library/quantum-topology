/-
The operator of a braid word over a commutative ring in the proofs is that of the official
representation of the braid group.
-/
import Canon.Lemmas.Links3.Proofs.QuantumInvariant.SkeinOperator
import Canon.Lemmas.QuantumInvariant.FirstOrderTrace

/-!
# The operator of a braid word over a commutative ring

The proofs multiply matrices over a commutative ring, one for every letter of a braid word, and the
first letter acts first.  After a homomorphism to a field the matrices for a letter and its inverse
give an automorphism of the tensor square.  The operator of the word is then the matrix of the
official representation for this automorphism; there the last letter acts first, so the word is read
backwards.
-/

open QuantumInvariant
open scoped TensorProduct

namespace Published3.Links.SiteWord

open SkeinOperator (pairBasis powBasis)

variable {R : Type*} [CommRing R] {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {M M' : Matrix (ι × ι) (ι × ι) R} {φ : R →+* K}

/-- The automorphism of the tensor square of `ι → K` with the matrix `φ M` and the inverse
`φ M'`. -/
noncomputable def crossing (h : M.map φ * M'.map φ = 1) :
    (ι → K) ⊗[K] (ι → K) ≃ₗ[K] (ι → K) ⊗[K] (ι → K) :=
  LinearEquiv.ofLinearMap (Matrix.toLin (pairBasis K ι) (pairBasis K ι) (M.map φ))
    (Matrix.toLin (pairBasis K ι) (pairBasis K ι) (M'.map φ))
    (by rw [← Matrix.toLin_mul, h, Matrix.toLin_one])
    (by rw [← Matrix.toLin_mul, mul_eq_one_comm.1 h, Matrix.toLin_one])

/-- **The operator of a braid word** over a commutative ring gives, in a field, the matrix of the
braid of the reversed word in the official representation of the braid group. -/
theorem map_wordProd_eq (h : M.map φ * M'.map φ = 1) {n : ℕ}
    (hc : ∀ r ∈ (CoxeterMatrix.A (n - 1)).braidRelationsSet,
      QuantumGroup.braidWordHom (crossing h) n r = 1) (w : List (Fin (n - 1) × Bool)) :
    (wordProd M M' w).map φ = LinearMap.toMatrix (powBasis K ι n) (powBasis K ι n)
      (QuantumGroup.braidGroupRepresentation (crossing h) n hc (w.reverse.map fun a =>
        if a.2 then BraidGroup.sigma a.1 else (BraidGroup.sigma a.1)⁻¹).prod).toLinearMap := by
  induction w with
  | nil =>
    rw [wordProd, Matrix.map_one φ (map_zero φ) (map_one φ)]
    exact (LinearMap.toMatrix_one _).symm
  | cons l w ih =>
    have hl : LinearMap.toMatrix (powBasis K ι n) (powBasis K ι n)
        (QuantumGroup.braidGroupRepresentation (crossing h) n hc
          (if l.2 then BraidGroup.sigma l.1 else (BraidGroup.sigma l.1)⁻¹)).toLinearMap =
        (SiteMatrix.pair (fstSlot l.1) (sndSlot l.1) (if l.2 then M else M')).map φ := by
      obtain ⟨i, e⟩ := l
      rw [map_pair, ← siteOp_eq_pair]
      cases e
      · rw [if_neg Bool.false_ne_true, if_neg Bool.false_ne_true,
          (YangBaxter.braidGroupRepresentation_sigma (crossing h) n hc i).2]
        exact SkeinOperator.toMatrix_adjacentOperator i (M'.map φ)
      · rw [if_pos rfl, if_pos rfl,
          (YangBaxter.braidGroupRepresentation_sigma (crossing h) n hc i).1]
        exact SkeinOperator.toMatrix_adjacentOperator i (M.map φ)
    rw [wordProd, Matrix.map_mul, ih, ← hl, List.reverse_cons, List.map_append, List.prod_append,
      List.map_singleton, List.prod_singleton, map_mul]
    exact (LinearMap.toMatrix_mul _ _ _).symm

end Published3.Links.SiteWord
