/-
The torsion of a triangulated space in bases that keep the coefficients of a simplex together.
-/
import Canon.Triangulation.Torsion
import Canon.Lemmas.Triangulation.TwistedBoundary
import Canon.Lemmas.Torsion.MatrixComplex
import Canon.Lemmas.Torsion.TwoTerm
import Mathlib.GroupTheory.Perm.Sign

/-!
# The order of the simplices and the sign of the torsion

The basis of the twisted chain complex of a triangulated space consists of the vectors
`s̃ ⊗ eᵢ`, for the lifted simplices `s̃` and the standard basis `e₀, …, eₖ₋₁` of `F ^ k`.  Listing
the simplices in another order, while the `k` vectors of each simplex stay together, permutes
the basis of each chain space by the `k`-fold repetition of a permutation of the simplices, whose
sign is the `k`-th power of the sign of that permutation.  For even `k` all these signs are `1`,
so the torsion does not depend on the order of the simplices.

## Main results

* `Torsion.acyclicTorsion_matrixComplex_reorder_of_sign_eq_one`: reordering the standard bases of
  a complex of matrices by even permutations does not change the torsion.
* `TriangulationB.twistedTorsion_simplexOrder_of_even`: for a representation of even rank the
  torsion in a basis that keeps the vectors of each simplex together does not depend on the order
  of the simplices.
-/

namespace Torsion

universe u

variable {F : Type u} [Field F] {ι : ℕ → Type} [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)]
  (M : ∀ n, Matrix (ι n) (ι (n + 1)) F) (hM : ∀ n, M n * M (n + 1) = 0)

/-- Listing the standard bases in another order that differs from the first one by an even
permutation in every degree does not change the torsion of a complex of matrices. -/
theorem acyclicTorsion_matrixComplex_reorder_of_sign_eq_one {N : ℕ → ℕ}
    (e e' : ∀ n, ι n ≃ Fin (N n)) (m : ℕ) (hm : ∀ i, m < i → N i = 0)
    (hs : ∀ i, Equiv.Perm.sign ((e i).symm.trans (e' i)) = 1) :
    acyclicTorsion (matrixComplex M hM) (matrixBasis M hM e') =
      acyclicTorsion (matrixComplex M hM) (matrixBasis M hM e) := by
  rw [acyclicTorsion_chain_basis_change (matrixBasis M hM e) (matrixBasis M hM e') m hm]
  have hdet : ∀ i, (matrixBasis M hM e' i).det (matrixBasis M hM e i) = 1 := by
    intro i
    have hfun : (matrixBasis M hM e i : Fin (N i) → (matrixComplex M hM).X i) =
        matrixBasis M hM e' i ∘ ((e i).symm.trans (e' i)) := by
      funext j
      rw [Function.comp_apply, matrixBasis_apply, matrixBasis_apply, Equiv.trans_apply,
        Equiv.symm_apply_apply]
    rw [hfun, AlternatingMap.map_perm, Module.Basis.det_self, hs i, one_smul]
  rw [Finset.prod_eq_one fun i _ => by rw [hdet i, one_zpow], one_mul]

end Torsion

namespace TriangulationB

universe u

variable {X : Type*} [TopologicalSpace X] (T : TriangulationB X) {x₀ : X} {F : Type u} [Field F]
  {k : ℕ} (ρ : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin k) F)
  (γ : ∀ x, Path.Homotopic.Quotient x₀ x)

/-- For a representation of even rank `k`, the torsion computed from a triangulation and lifts,
in the basis that lists the simplices in some order and keeps the `k` vectors of each simplex
together, does not depend on the order of the simplices. -/
theorem twistedTorsion_simplexOrder_of_even (hk : Even k) {M : ℕ → ℕ}
    (o o' : ∀ n, T.Simplex n ≃ Fin (M n)) :
    T.twistedTorsion ρ γ
        (fun n => (Equiv.prodCongr (o' n) (Equiv.refl (Fin k))).trans finProdFinEquiv) =
      T.twistedTorsion ρ γ
        (fun n => (Equiv.prodCongr (o n) (Equiv.refl (Fin k))).trans finProdFinEquiv) := by
  refine Torsion.acyclicTorsion_matrixComplex_reorder_of_sign_eq_one
    (fun n => T.twistedBoundary ρ γ n) (T.twistedBoundary_mul_twistedBoundary ρ γ)
    (fun n => (Equiv.prodCongr (o n) (Equiv.refl (Fin k))).trans finProdFinEquiv)
    (fun n => (Equiv.prodCongr (o' n) (Equiv.refl (Fin k))).trans finProdFinEquiv)
    T.numVertices
    (T.eq_zero_of_numVertices_lt
      fun n => (Equiv.prodCongr (o n) (Equiv.refl (Fin k))).trans finProdFinEquiv)
    fun i => ?_
  have h1 : ((Equiv.prodCongr (o i) (Equiv.refl (Fin k))).trans finProdFinEquiv).symm.trans
      ((Equiv.prodCongr (o' i) (Equiv.refl (Fin k))).trans finProdFinEquiv) =
      (finProdFinEquiv.symm.trans
        (Equiv.prodCongrLeft fun _ : Fin k => (o i).symm.trans (o' i))).trans
          finProdFinEquiv := by
    ext x
    simp [Equiv.prodCongrLeft]
  rw [h1, Equiv.Perm.sign_symm_trans_trans, Equiv.Perm.sign_prodCongrLeft, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  obtain ⟨j, rfl⟩ := hk
  rw [← two_mul, pow_mul, Int.units_sq, one_pow]

end TriangulationB
