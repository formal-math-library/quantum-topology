/-
The torsion of a sequence of matrices, with its signs under control.
-/
import Canon.Lemmas.Torsion.MappingCone
import Canon.Lemmas.Torsion.SignChange

/-!
# The torsion of a sequence of matrices

`SpineCalculus.Torsion.matTorsion M` is the torsion of the complex of coordinate spaces given
by matrices `M n`, in the standard bases listed in some fixed order, and `0` when the matrices
do not form an acyclic complex.  As the fixed order only depends on the index types, the
signs in the identities below depend only on the index types and not on the matrices: they
cancel exactly when the torsions for two systems of coefficients are compared.

* `exists_acyclicTorsion_eq_mul_matTorsion`: the torsion in any order of the standard bases.
* `exists_matTorsion_submatrix`: renaming the indices multiplies the torsion by a sign that
  only depends on the renaming.
* `matTorsion_conj`: intertwining invertible matrices change the torsion by the alternating
  product of their determinants.
-/

open Matrix

namespace SpineCalculus.Torsion

/-! ### Signs in a field -/

section Sign

variable {F : Type*} [Field F]

/-- A sign is not zero in a field. -/
theorem intUnit_cast_ne_zero (s : ℤˣ) : ((s : ℤ) : F) ≠ 0 := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> simp

/-- A sign times itself is one in a field. -/
theorem intUnit_cast_mul_self (s : ℤˣ) : ((s : ℤ) : F) * ((s : ℤ) : F) = 1 := by
  rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]

/-- The product of two signs in a field. -/
theorem intUnit_cast_mul (s t : ℤˣ) :
    (((s * t : ℤˣ) : ℤ) : F) = ((s : ℤ) : F) * ((t : ℤ) : F) := by
  rw [Units.val_mul, Int.cast_mul]

/-- An equation with a sign can be solved for the other side. -/
theorem eq_intUnit_cast_mul {s : ℤˣ} {x y : F} (h : x = ((s : ℤ) : F) * y) :
    y = ((s : ℤ) : F) * x := by
  rw [h, ← mul_assoc, intUnit_cast_mul_self, one_mul]

end Sign

/-! ### The torsion -/

variable {F : Type} [Field F] {ι : ℕ → Type} [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)]

open Classical in
/-- The torsion of the complex of coordinate spaces of the matrices `M n` in the standard bases,
listed in a fixed order; `0` when they do not form an acyclic complex. -/
noncomputable def matTorsion (M : ∀ n, Matrix (ι n) (ι (n + 1)) F) : F :=
  if h : ∀ n, M n * M (n + 1) = 0 then
    _root_.Torsion.acyclicTorsion (_root_.Torsion.matrixComplex M h)
      (_root_.Torsion.matrixBasis M h fun n => Fintype.equivFin (ι n))
  else 0

omit [∀ n, DecidableEq (ι n)] in
/-- The torsion of a complex of matrices is its acyclic torsion in the fixed order. -/
theorem matTorsion_eq {M : ∀ n, Matrix (ι n) (ι (n + 1)) F}
    (h : ∀ n, M n * M (n + 1) = 0) :
    matTorsion M = _root_.Torsion.acyclicTorsion (_root_.Torsion.matrixComplex M h)
      (_root_.Torsion.matrixBasis M h fun n => Fintype.equivFin (ι n)) := by
  unfold matTorsion
  rw [dif_pos h]

omit [∀ n, DecidableEq (ι n)] in
/-- The torsion of matrices that do not form a complex is zero. -/
theorem matTorsion_of_not_complex {M : ∀ n, Matrix (ι n) (ι (n + 1)) F}
    (h : ¬∀ n, M n * M (n + 1) = 0) : matTorsion M = 0 := by
  unfold matTorsion
  rw [dif_neg h]

omit [∀ n, DecidableEq (ι n)] in
/-- Matrices with non-zero torsion form a complex. -/
theorem mul_eq_zero_of_matTorsion_ne_zero {M : ∀ n, Matrix (ι n) (ι (n + 1)) F}
    (h : matTorsion M ≠ 0) (n : ℕ) : M n * M (n + 1) = 0 := by
  by_contra hn
  exact h (matTorsion_of_not_complex fun h' => hn (h' n))

omit [∀ n, DecidableEq (ι n)] in
/-- Index types that are empty above degree `m` have no elements there. -/
theorem card_eq_zero_of_isEmpty {m : ℕ} (hm : ∀ i, m < i → IsEmpty (ι i)) (i : ℕ)
    (hi : m < i) : Fintype.card (ι i) = 0 :=
  Fintype.card_eq_zero_iff.2 (hm i hi)

omit [∀ n, DecidableEq (ι n)] in
/-- The torsion of a bounded complex of matrices is non-zero exactly when it is acyclic. -/
theorem matTorsion_ne_zero_iff {M : ∀ n, Matrix (ι n) (ι (n + 1)) F}
    (h : ∀ n, M n * M (n + 1) = 0) {m : ℕ} (hm : ∀ i, m < i → IsEmpty (ι i)) :
    matTorsion M ≠ 0 ↔ (_root_.Torsion.matrixComplex M h).Acyclic := by
  rw [matTorsion_eq h, ne_eq,
    _root_.Torsion.acyclicTorsion_eq_zero_iff _ m (card_eq_zero_of_isEmpty hm), not_not]

/-- The torsion in another order of the standard bases differs by a sign that depends only on
the order. -/
theorem exists_acyclicTorsion_eq_mul_matTorsion {N : ℕ → ℕ} (e : ∀ n, ι n ≃ Fin (N n))
    {m : ℕ} (hm : ∀ i, m < i → IsEmpty (ι i)) :
    ∃ s : ℤˣ, ∀ (M : ∀ n, Matrix (ι n) (ι (n + 1)) F) (h : ∀ n, M n * M (n + 1) = 0),
      _root_.Torsion.acyclicTorsion (_root_.Torsion.matrixComplex M h)
          (_root_.Torsion.matrixBasis M h e) = ((s : ℤ) : F) * matTorsion M := by
  obtain rfl : N = fun n => Fintype.card (ι n) := funext fun n => by
    rw [Fintype.card_congr (e n), Fintype.card_fin]
  refine ⟨∏ i ∈ Finset.range (m + 1),
    Equiv.Perm.sign ((Fintype.equivFin (ι i)).symm.trans (e i)), fun M h => ?_⟩
  rw [matTorsion_eq h]
  refine _root_.Torsion.acyclicTorsion_eq_mul_of_det_eq_sign _ _ m
    (card_eq_zero_of_isEmpty hm) _ fun i => ?_
  have hfun : (_root_.Torsion.matrixBasis M h (fun n => Fintype.equivFin (ι n)) i :
      Fin (Fintype.card (ι i)) → (_root_.Torsion.matrixComplex M h).X i) =
      _root_.Torsion.matrixBasis M h e i ∘ ((Fintype.equivFin (ι i)).symm.trans (e i)) := by
    funext j
    rw [Function.comp_apply, _root_.Torsion.matrixBasis_apply, _root_.Torsion.matrixBasis_apply,
      Equiv.trans_apply, Equiv.symm_apply_apply]
  rw [hfun, AlternatingMap.map_perm, Module.Basis.det_self, Units.smul_def, zsmul_eq_mul,
    mul_one]

/-! ### Renaming of the indices -/

section Submatrix

variable {ι' : ℕ → Type} [∀ n, Fintype (ι' n)] [∀ n, DecidableEq (ι' n)]

omit [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)] [∀ n, DecidableEq (ι' n)] in
/-- The product of renamed matrices is the renamed product. -/
theorem submatrix_mul_submatrix (e : ∀ n, ι' n ≃ ι n) [∀ n, Fintype (ι n)]
    (M : ∀ n, Matrix (ι n) (ι (n + 1)) F) (n : ℕ) :
    (M n).submatrix (e n) (e (n + 1)) * (M (n + 1)).submatrix (e (n + 1)) (e (n + 1 + 1)) =
      (M n * M (n + 1)).submatrix (e n) (e (n + 1 + 1)) :=
  Matrix.submatrix_mul_equiv _ _ _ _ _

/-- Renaming the indices of a complex of matrices multiplies the torsion by a sign that only
depends on the renaming. -/
theorem exists_matTorsion_submatrix (e : ∀ n, ι' n ≃ ι n) {m : ℕ}
    (hm : ∀ i, m < i → IsEmpty (ι i)) :
    ∃ s : ℤˣ, ∀ M : ∀ n, Matrix (ι n) (ι (n + 1)) F,
      matTorsion (fun n => (M n).submatrix (e n) (e (n + 1))) =
        ((s : ℤ) : F) * matTorsion M := by
  obtain ⟨s, hs⟩ := exists_acyclicTorsion_eq_mul_matTorsion (F := F)
    (fun n => (e n).symm.trans (Fintype.equivFin (ι' n))) hm
  refine ⟨s, fun M => ?_⟩
  by_cases h : ∀ n, M n * M (n + 1) = 0
  · have h' : ∀ n, (M n).submatrix (e n) (e (n + 1)) *
        (M (n + 1)).submatrix (e (n + 1)) (e (n + 1 + 1)) = 0 := fun n => by
      rw [submatrix_mul_submatrix, h n, submatrix_zero, Pi.zero_apply, Pi.zero_apply]
    rw [matTorsion_eq h', ← hs M h]
    let f : ∀ n, (ι' n → F) ≃ₗ[F] (ι n → F) := fun n =>
      LinearEquiv.funCongrLeft F F (e n).symm
    refine (_root_.Torsion.acyclicTorsion_eq_of_linearEquiv
      (C := _root_.Torsion.matrixComplex M h) _ f (fun n x => ?_) m fun i hi => ?_).trans ?_
    · refine (congrArg (f n) (_root_.Torsion.matrixComplex_d_apply _ h' n x)).trans
        (Eq.trans ?_ (_root_.Torsion.matrixComplex_d_apply M h n (f (n + 1) x)).symm)
      funext i
      show ((M n).submatrix (e n) (e (n + 1))).mulVec x ((e n).symm i) =
        (M n).mulVec (x ∘ (e (n + 1)).symm) i
      refine (congrFun (submatrix_mulVec_equiv (M n) _ (e n) (e (n + 1))) ((e n).symm i)).trans ?_
      rw [Function.comp_apply, Equiv.apply_symm_apply]
    · exact Fintype.card_eq_zero_iff.2 ((e i).isEmpty_congr.2 (hm i hi))
    · congr 1
      funext n
      refine Module.Basis.eq_of_apply_eq fun j => ?_
      show f n ((Pi.basisFun F (ι' n)).reindex (Fintype.equivFin (ι' n)) j) =
        (Pi.basisFun F (ι n)).reindex ((e n).symm.trans (Fintype.equivFin (ι' n))) j
      rw [Module.Basis.reindex_apply, Module.Basis.reindex_apply, Pi.basisFun_apply,
        Pi.basisFun_apply]
      funext i
      show (Pi.single ((Fintype.equivFin (ι' n)).symm j) (1 : F) : ι' n → F) ((e n).symm i) =
        (Pi.single (e n ((Fintype.equivFin (ι' n)).symm j)) (1 : F) : ι n → F) i
      rw [Pi.single_apply, Pi.single_apply]
      exact if_congr (Equiv.symm_apply_eq _) rfl rfl
  · rw [matTorsion_of_not_complex h, mul_zero, matTorsion_of_not_complex]
    intro h'
    refine h fun n => ?_
    have := h' n
    rw [submatrix_mul_submatrix] at this
    ext i j
    simpa using congrFun (congrFun this ((e n).symm i)) ((e (n + 1 + 1)).symm j)

end Submatrix

/-! ### Conjugation -/

section Conj

variable {M M' : ∀ n, Matrix (ι n) (ι (n + 1)) F} {D : ∀ n, Matrix (ι n) (ι n) F}

/-- Intertwined sequences of matrices are complexes at the same time. -/
theorem mul_eq_zero_iff_of_conj (hD : ∀ n, IsUnit (D n).det)
    (hcomm : ∀ n, D n * M' n = M n * D (n + 1)) (n : ℕ) :
    M' n * M' (n + 1) = 0 ↔ M n * M (n + 1) = 0 := by
  have h : D n * (M' n * M' (n + 1)) = M n * M (n + 1) * D (n + 1 + 1) := by
    rw [← Matrix.mul_assoc, hcomm, Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc]
  constructor
  · intro h'
    rw [h', Matrix.mul_zero] at h
    rw [← Matrix.mul_nonsing_inv_cancel_right _ (M n * M (n + 1)) (hD (n + 1 + 1)), ← h,
      Matrix.zero_mul]
  · intro h'
    rw [h', Matrix.zero_mul] at h
    rw [← Matrix.nonsing_inv_mul_cancel_left _ (M' n * M' (n + 1)) (hD n), h, Matrix.mul_zero]

/-- **Conjugation.**  If invertible matrices `D n` intertwine `M'` with `M`, the torsion of `M'`
is that of `M` times the alternating product of the determinants of the `D n`. -/
theorem matTorsion_conj (hD : ∀ n, IsUnit (D n).det)
    (hcomm : ∀ n, D n * M' n = M n * D (n + 1)) {m : ℕ}
    (hm : ∀ i, m < i → IsEmpty (ι i)) :
    matTorsion M' =
      (∏ i ∈ Finset.range (m + 1), (D i).det ^ ((-1 : ℤ) ^ i)) * matTorsion M := by
  by_cases h : ∀ n, M n * M (n + 1) = 0
  · have h' : ∀ n, M' n * M' (n + 1) = 0 := fun n =>
      (mul_eq_zero_iff_of_conj hD hcomm n).2 (h n)
    rw [matTorsion_eq h, matTorsion_eq h']
    exact _root_.Torsion.acyclicTorsion_matrixComplex_conj M h M' h' D hD hcomm _ m
      (card_eq_zero_of_isEmpty hm)
  · rw [matTorsion_of_not_complex h, mul_zero, matTorsion_of_not_complex]
    exact fun h' => h fun n => (mul_eq_zero_iff_of_conj hD hcomm n).1 (h' n)

/-- Intertwining matrices of determinant one do not change the torsion. -/
theorem matTorsion_conj_of_det_eq_one (hD : ∀ n, (D n).det = 1)
    (hcomm : ∀ n, D n * M' n = M n * D (n + 1)) {m : ℕ}
    (hm : ∀ i, m < i → IsEmpty (ι i)) : matTorsion M' = matTorsion M := by
  rw [matTorsion_conj (fun n => by rw [hD]; exact isUnit_one) hcomm hm,
    Finset.prod_eq_one fun i _ => by rw [hD, _root_.one_zpow], one_mul]

end Conj

end SpineCalculus.Torsion
