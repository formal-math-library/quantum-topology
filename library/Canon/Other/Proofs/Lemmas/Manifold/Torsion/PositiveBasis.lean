import Canon.Other.Proofs.Lemmas.Manifold.Torsion.Represents
import Mathlib.LinearAlgebra.Orientation
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Positive bases of the homology of the real cellular complex

The transition determinants between two bases that are positive for the same homology orientation
have a positive product.
-/

noncomputable section

open Topology Module

namespace Canon.CellularChainComplex

variable {X : Type} [TopologicalSpace X] [T2Space X] [CWComplex (Set.univ : Set X)]
  [RelCWComplex.Finite (Set.univ : Set X)]
  {x : X} {P : MaximalAbelianCover X x} {K : CellularChainComplex P}

omit [T2Space X] [CWComplex (Set.univ : Set X)] [RelCWComplex.Finite (Set.univ : Set X)] in
private theorem det_blockDiagonal'_eq_prod {R o : Type*} [CommRing R] [Fintype o] [LinearOrder o]
    {m : o → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    (M : ∀ i, Matrix (m i) (m i) R) :
    (Matrix.blockDiagonal' M).det = ∏ i, (M i).det := by
  rw [(Matrix.blockTriangular_blockDiagonal' M).det_fintype]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [← Matrix.det_submatrix_equiv_self (Equiv.sigmaSubtype k).symm]
  exact congrArg Matrix.det (Matrix.ext fun i j => Matrix.blockDiagonal'_apply_eq M k i j)

/-- The transition determinants between two positive bases of the homology have a positive
product: the transition matrix on the total homology is block diagonal. -/
theorem prod_det_pos {ω : HomologyOrientation X} {hb hb2 : K.realComplex.HomologyBasis}
    (h : K.IsPositiveBasis ω hb) (h2 : K.IsPositiveBasis ω hb2) :
    0 < ∏ i ∈ Finset.range (K.realComplex.length + 1), (hb i).det (hb2 i) := by
  obtain ⟨hN, b, hb_or, hbrep⟩ := h
  obtain ⟨hN', b2, hb2_or, hb2rep⟩ := h2
  choose z c hz hzc hbz using hbrep
  choose z2 c2 hz2 hzc2 hb2z using hb2rep
  let M := fun i : Fin (K.realComplex.length + 1) => (hb i).toMatrix (hb2 i)
  let e := finSigmaFinEquiv.trans (finCongr hN)
  have hc2 : ∀ i j, c2 i j = ∑ k, M i k j • c i k := fun i j => by
    have hsum : ∀ s : Finset (Fin (K.realComplex.betti i)), K.Represents i
        ((∑ k ∈ s, M i k j • z i k : K.realComplex.cycles i) : K.realComplex.Chains i)
        (∑ k ∈ s, M i k j • c i k) := fun s => by
      induction s using Finset.cons_induction with
      | empty => exact Represents.zero K (i : ℕ)
      | cons a s ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons, Submodule.coe_add, Submodule.coe_smul]
        exact ((hzc i a).smul _).add ih
    refine Represents.eq_of_homologyMk_eq ?_ (hzc2 i j) (hsum Finset.univ)
    simp only [map_sum, map_smul, hz, hz2]
    exact ((hb i).sum_toMatrix_smul_self (hb2 i) j).symm
  have hb2e : ∀ i j, b2 (e ⟨i, j⟩) = ∑ k, M i k j • b (e ⟨i, k⟩) := fun i j => by
    refine (hb2z i j).trans ?_
    rw [hc2, map_sum]
    exact Finset.sum_congr rfl fun k _ => (DirectSum.of_smul ℝ _ _ _).trans
      (congrArg (M i k j • ·) (hbz i k).symm)
  have hmat : (b.toMatrix b2).submatrix e e = Matrix.blockDiagonal' M := by
    ext ⟨i, k⟩ ⟨l, j⟩
    rw [Matrix.submatrix_apply, Basis.toMatrix_apply, hb2e, map_sum, Finsupp.finsetSum_apply]
    simp only [map_smul, Finsupp.smul_apply, Basis.repr_self, smul_eq_mul]
    rcases eq_or_ne i l with rfl | hil
    · rw [Matrix.blockDiagonal'_apply_eq, Finset.sum_eq_single_of_mem k (Finset.mem_univ k)]
      · simp
      · intro q _ hq
        rw [Finsupp.single_eq_of_ne]
        · simp
        · simp [hq.symm]
    · rw [Matrix.blockDiagonal'_apply_ne M k j hil]
      refine Finset.sum_eq_zero fun q _ => ?_
      rw [Finsupp.single_eq_of_ne]
      · simp
      · simp [hil]
  have hpos : 0 < b.det b2 :=
    (b.orientation_eq_iff_det_pos b2).mp (hb_or.trans hb2_or.symm)
  rw [Basis.det_apply, ← Matrix.det_submatrix_equiv_self e, hmat,
    det_blockDiagonal'_eq_prod] at hpos
  rw [Finset.prod_range]
  exact hpos

end Canon.CellularChainComplex

end
