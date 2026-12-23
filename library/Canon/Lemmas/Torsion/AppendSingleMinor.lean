/-
Maximal minors as determinants of matrices completed by standard basis vectors.
-/
import Canon.Lemmas.Torsion.AppendSingle
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Maximal minors and completed matrices

A maximal minor of a matrix with `n` rows and `p ≤ n` columns is, up to sign, the determinant of
the square matrix obtained by appending the standard basis vectors of the rows that the minor
omits.

* `Torsion.exists_det_submatrix_eq_mul_det_appendSingleMatrix`: the minor of `A` on the rows
  `s` equals `± det [A | E_t]` for an enumeration `t` of the remaining rows.
-/

namespace Torsion

open Matrix

/-- The minor of a matrix `A` with `n = p + q` rows and `p` columns on the rows selected by an
injective `s` is, up to a sign, the determinant of the square matrix `[A | E_t]` whose last `q`
columns are the standard basis vectors indexed by some `t`. -/
theorem exists_det_submatrix_eq_mul_det_appendSingleMatrix {R : Type*} [CommRing R] {n p q : ℕ}
    (h : p + q = n) (A : Matrix (Fin n) (Fin p) R) (s : Fin p → Fin n)
    (hs : Function.Injective s) :
    ∃ (t : Fin q → Fin n) (ε : ℤˣ),
      (A.submatrix s id).det =
        ((ε : ℤ) : R) * (appendSingleMatrix h (fun a i => A i a) t).det := by
  classical
  -- enumerate the rows not selected by `s`
  have hcard : Fintype.card {x : Fin n // x ∉ Set.range s} = q := by
    have h1 := Fintype.card_subtype_compl (fun x : Fin n => x ∈ Set.range s)
    have h2 : Fintype.card {x : Fin n // x ∈ Set.range s} = p :=
      (Fintype.card_congr (Equiv.ofInjective s hs)).symm.trans (Fintype.card_fin p)
    rw [h1, h2, Fintype.card_fin]
    omega
  let f : Fin q ≃ {x : Fin n // x ∉ Set.range s} := (Fintype.equivFinOfCardEq hcard).symm
  let t : Fin q → Fin n := fun b => (f b : Fin n)
  have ht : Function.Injective t := Subtype.val_injective.comp f.injective
  have hst : ∀ a b, s a ≠ t b := fun a b hab => (f b).2 ⟨a, hab⟩
  have hbij : Function.Bijective (Sum.elim s t) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, by simp [h]⟩
    rintro (a | a) (b | b) hab
    · exact congrArg Sum.inl (hs hab)
    · exact absurd hab (hst a b)
    · exact absurd hab.symm (hst b a)
    · exact congrArg Sum.inr (ht hab)
  let e : Fin p ⊕ Fin q ≃ Fin n := Equiv.ofBijective _ hbij
  let g : Fin p ⊕ Fin q ≃ Fin n := finSumFinEquiv.trans (finCongr h)
  refine ⟨t, Equiv.Perm.sign (g.symm.trans e), ?_⟩
  set M := appendSingleMatrix h (fun a i => A i a) t with hM
  -- after permuting the rows, `[A | E_t]` is block triangular
  have h1 : M.submatrix e g = fromBlocks (A.submatrix s id) 0 (A.submatrix t id) 1 := by
    ext (i | i) (j | j)
    · simp [hM, e, g, appendSingleMatrix]
    · simp [hM, e, g, appendSingleMatrix, hst]
    · simp [hM, e, g, appendSingleMatrix]
    · simp [hM, e, g, appendSingleMatrix, ht.eq_iff, Matrix.one_apply]
  have h2 : M.submatrix e g = ((M.submatrix (g.symm.trans e) id).submatrix g g) := by
    ext i j
    simp
  have h3 : (M.submatrix e g).det = (A.submatrix s id).det := by
    rw [h1, det_fromBlocks_zero₁₂, det_one, mul_one]
  rw [← h3, h2, det_submatrix_equiv_self, det_permute]

end Torsion
