/-
The generator `E` of quantum `sl₂` on a tensor power, as a matrix and as an operator.
-/
import Canon.Crystal.Witnesses.RankOneModule
import Canon.Lemmas.QHolonomic.RatFuncScalars
import Canon.Lemmas.QuantumGroup.Sl2RMatrix.TensorPower
import Canon.Lemmas.QuantumGroup.TorusTensor
import Mathlib.LinearAlgebra.PiTensorProduct.Basis

/-!
# The generator `E` of quantum `sl₂` on a tensor power

Let `C` be a Cartan datum of rank one, `W` a weight lattice for it, `lam` a dominant weight and
`n = ⟨h, lam⟩`.  The vectors `F^(a) u_lam`, `0 ≤ a ≤ n`, are a basis of the module `V(lam)`.  In
the basis of their pure tensors the official operator `QuantumGroup.IntegrableModule.piTensorE` of
the generator `E` on `V(lam)^{⊗ m}` has the matrix `QuantumGroup.Sl2RMatrix.eAll q_i n m`, with
`q_i = q ^ d_i`.  The matrix `eAll v n m` for a unit `v` of any other commutative ring arises from
this one when `q_i` is replaced by `v`.

## Main definitions

* `Published3.Links.SlTwoTensorPower.stringBasis W lam hlam`: the basis `F^(a) u_lam` of `V(lam)`.

## Main results

* `Published3.Links.SlTwoTensorPower.toMatrix_piTensorE`: the matrix of the official operator.
* `Published3.Links.SlTwoTensorPower.exists_map_eq_eAll`: the matrix for any unit.
-/

noncomputable section

open QuantumGroup QuantumGroup.IntegrableModule
open scoped LaurentPolynomial

namespace Published3.Links.SlTwoTensorPower

variable {I : Type*} [Unique I] {C : CartanDatum I} {P : Type*} [AddCommGroup P]
  (W : WeightLattice C P) (lam : P) (hlam : W.IsDominant lam)

/-- The number `q_i = q ^ d_i` of a Cartan datum of rank one, as a unit of `ℚ(q)`. -/
abbrev parameter (C : CartanDatum I) : (RatFunc ℚ)ˣ :=
  Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d default

/-- The basis of the module `V(lam)` of a Cartan datum of rank one that consists of the vectors
`F^(a) u_lam`, `0 ≤ a ≤ ⟨h, lam⟩`. -/
def stringBasis :
    Module.Basis (Fin (labels W lam default + 1)) (RatFunc ℚ) (IntegrableModule W lam hlam) :=
  Module.Basis.mk (RootForm.RankOne.linearIndependent_dividedPower_smul_vector C (labels W lam))
    (RootForm.RankOne.span_dividedPower_smul_vector C (labels W lam)).ge

/-- The basis vectors are the divided powers `F^(a) u_lam` of the highest weight vector. -/
theorem stringBasis_apply (a : Fin (labels W lam default + 1)) :
    stringBasis W lam hlam a =
      dividedPowerB (parameter C) (LusztigAlgebraB.theta C default) (a : ℕ) • vector W lam hlam :=
  Module.Basis.mk_apply _ _ a

/-- The generator `K` multiplies the basis vector `F^(a) u_lam` by `q_i ^ (n - 2 a)`. -/
theorem K_smul_stringBasis (a : Fin (labels W lam default + 1)) :
    Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum
      (W.torusDatum.root default) • stringBasis W lam hlam a =
      Sl2Weyl.K (parameter C) (labels W lam default) a a • stringBasis W lam hlam a := by
  have h := RootForm.opK_eq_val_zpow_of_mem_weightSpace C (labels W lam) default
    (RootForm.dividedPower_theta_smul_mem_weightSpace C (labels W lam) default a
      (vector_mem_weightSpace C (labels W lam)))
  rw [zero_add, Finsupp.sum_single_index (by simp), C.cartan_diag, mul_comm] at h
  rw [uq_K_root_smul_eq_opK, stringBasis_apply, Sl2Weyl.K, Matrix.diagonal_apply_eq]
  exact h

/-- The generator `E` takes the basis vector `F^(a) u_lam` to the combination of the basis vectors
whose coefficients are the column `a` of the matrix `Sl2Weyl.E`. -/
theorem E_smul_stringBasis (a : Fin (labels W lam default + 1)) :
    Uq.E (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum default •
      stringBasis W lam hlam a =
      ∑ b, Sl2Weyl.E (parameter C) (labels W lam default) b a • stringBasis W lam hlam b := by
  have hE := opE_vector C (labels W lam) default
  rw [uq_E_smul_eq_opE, stringBasis_apply]
  obtain ⟨_ | a, ha⟩ := a
  · rw [Finset.sum_eq_zero fun b _ => by rw [Sl2Weyl.E_apply, if_neg (by simp), zero_smul]]
    dsimp only
    rw [dividedPower_zero, one_smul]
    exact hE
  · have h : a < labels W lam default + 1 := by omega
    rw [Finset.sum_eq_single ⟨a, h⟩, Sl2Weyl.E_apply, if_pos rfl, stringBasis_apply]
    · have hK := RootForm.opK_eq_val_zpow_of_mem_weightSpace C (labels W lam) default
        (vector_mem_weightSpace C (labels W lam))
      rw [Finsupp.sum_zero_index, sub_zero] at hK
      have h1 := RootForm.opE_dividedPower_succ_smul C (labels W lam) default hK hE a
      rw [← Nat.cast_sub (by omega)] at h1
      exact h1
    · intro b _ hb
      rw [Sl2Weyl.E_apply, if_neg, zero_smul]
      intro hba
      exact hb (Fin.ext (by simpa using hba))
    · exact fun h => absurd (Finset.mem_univ _) h

/-- The generator `K` has the matrix `Sl2Weyl.K` in the basis `F^(a) u_lam`. -/
theorem toMatrix_K :
    LinearMap.toMatrix (stringBasis W lam hlam) (stringBasis W lam hlam)
      (Algebra.lsmul (RatFunc ℚ) (RatFunc ℚ) (IntegrableModule W lam hlam)
        (Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum
          (W.torusDatum.root default))) =
      Sl2Weyl.K (parameter C) (labels W lam default) := by
  ext b a
  rw [LinearMap.toMatrix_apply]
  refine (DFunLike.congr_fun (congrArg _ (K_smul_stringBasis W lam hlam a)) b).trans ?_
  rw [map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
    Finsupp.single_apply]
  split_ifs with h
  · rw [h]
  · rw [Sl2Weyl.K, Matrix.diagonal_apply_ne _ (Ne.symm h)]

/-- The generator `E` has the matrix `Sl2Weyl.E` in the basis `F^(a) u_lam`. -/
theorem toMatrix_E :
    LinearMap.toMatrix (stringBasis W lam hlam) (stringBasis W lam hlam)
      (Algebra.lsmul (RatFunc ℚ) (RatFunc ℚ) (IntegrableModule W lam hlam)
        (Uq.E (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum
          default)) =
      Sl2Weyl.E (parameter C) (labels W lam default) := by
  ext b a
  rw [LinearMap.toMatrix_apply]
  refine (DFunLike.congr_fun (congrArg _ (E_smul_stringBasis W lam hlam a)) b).trans ?_
  rw [Module.Basis.repr_sum_self]

/-- The entries of the matrix of a tensor product of operators, in the basis of pure tensors of
basis vectors, are the products of the entries of the matrices of the factors. -/
theorem toMatrix_map {R ι κ M : Type*} [CommRing R] [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] [AddCommGroup M] [Module R M] (b : Module.Basis κ R M)
    (f : ι → Module.End R M) (p q : ι → κ) :
    LinearMap.toMatrix (Basis.piTensorProduct fun _ : ι => b) (Basis.piTensorProduct fun _ => b)
      (PiTensorProduct.map f) p q = ∏ i, LinearMap.toMatrix b b (f i) (p i) (q i) := by
  simp only [LinearMap.toMatrix_apply, Basis.piTensorProduct_apply, PiTensorProduct.map_tprod,
    Basis.piTensorProduct_repr_tprod_apply]

/-- **The generator `E` of quantum `sl₂` on a tensor power**: in the basis of the pure tensors of
the vectors `F^(a) u_lam`, the official operator `QuantumGroup.IntegrableModule.piTensorE` on
`V(lam)^{⊗ m}` has the matrix `QuantumGroup.Sl2RMatrix.eAll` at `q_i` and `⟨h, lam⟩`. -/
theorem toMatrix_piTensorE (m : ℕ) :
    LinearMap.toMatrix (Basis.piTensorProduct fun _ : Fin m => stringBasis W lam hlam)
      (Basis.piTensorProduct fun _ => stringBasis W lam hlam)
      (piTensorE W (fun _ => lam) (fun _ => hlam) default) =
      Sl2RMatrix.eAll (parameter C) (labels W lam default) m := by
  rw [piTensorE_eq_sum_lsmul, map_sum, Sl2RMatrix.eAll]
  refine Finset.sum_congr rfl fun j _ => ?_
  ext p q
  rw [toMatrix_map, Sl2RMatrix.kSet, Matrix.diagonal_mul, SiteMatrix.single_apply]
  have hf (i : Fin m) : LinearMap.toMatrix (stringBasis W lam hlam) (stringBasis W lam hlam)
      (Algebra.lsmul (RatFunc ℚ) (RatFunc ℚ) (IntegrableModule W lam hlam)
        (if i < j then
            Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum
              (W.torusDatum.root default)
          else if i = j then
            Uq.E (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum
              default
          else 1)) =
      if i < j then Sl2Weyl.K (parameter C) (labels W lam default)
      else if i = j then Sl2Weyl.E (parameter C) (labels W lam default) else 1 := by
    split_ifs
    · exact toMatrix_K W lam hlam
    · exact toMatrix_E W lam hlam
    · rw [map_one, LinearMap.toMatrix_one]
  simp only [hf]
  split_ifs with h
  · have hx (i : Fin m) : (if i < j then Sl2Weyl.K (parameter C) (labels W lam default)
        else if i = j then Sl2Weyl.E (parameter C) (labels W lam default) else 1) (p i) (q i) =
        (if i < j then (((parameter C ^ ((labels W lam default : ℤ) - 2 * ((p i : ℕ) : ℤ)) :
          (RatFunc ℚ)ˣ)) : RatFunc ℚ) else 1) *
        if i = j then Sl2Weyl.E (parameter C) (labels W lam default) (p i) (q i) else 1 := by
      split_ifs with h1 h2
      · exact absurd h2 h1.ne
      · rw [← h i h1.ne, mul_one, Sl2Weyl.K, Matrix.diagonal_apply_eq]
      · rw [one_mul]
      · rw [h i ‹_›, one_mul, Matrix.one_apply_eq]
    have hz : parameter C ^ (∑ l ∈ Finset.Iio j, ((labels W lam default : ℤ) -
        2 * ((p l : ℕ) : ℤ))) = ∏ l ∈ Finset.Iio j, parameter C ^ ((labels W lam default : ℤ) -
        2 * ((p l : ℕ) : ℤ)) :=
      map_sum (zmultiplesHom (Additive (RatFunc ℚ)ˣ) (.ofMul (parameter C))) _ _
    rw [Finset.prod_congr rfl fun i _ => hx i, Finset.prod_mul_distrib,
      Finset.prod_ite_eq' Finset.univ j, if_pos (Finset.mem_univ j), ← Finset.prod_filter,
      Finset.filter_gt_eq_Iio, hz, Units.coe_prod]
  · push Not at h
    obtain ⟨l, hl, hpq⟩ := h
    rw [mul_zero]
    refine Finset.prod_eq_zero (Finset.mem_univ l) ?_
    rw [if_neg hl]
    split_ifs
    · exact Matrix.diagonal_apply_ne _ hpq
    · exact Matrix.one_apply_ne hpq

/-- The matrix `eAll` at the variable `T` of the Laurent polynomials with integer coefficients
becomes `eAll v n m` when a unit `v` of a commutative ring is substituted for `T`. -/
theorem map_eAll_T (n m : ℕ) {k : Type*} [CommRing k] (v : kˣ) :
    (Sl2RMatrix.eAll (LaurentPolynomial.isUnit_T (R := ℤ) 1).unit n m).map
      (LaurentPolynomial.eval₂ (Int.castRingHom k) v) = Sl2RMatrix.eAll v n m := by
  rw [Sl2RMatrix.map_eAll]
  congr 1
  ext
  exact (LaurentPolynomial.eval₂_T _ _ 1).trans (by rw [zpow_one])

/-- **The matrix for any unit**: exactly one matrix of Laurent polynomials with integer
coefficients has the matrix of the official operator of `E` on `V(lam)^{⊗ m}` as its value at
`q_i`, and its value at a unit `v` of a commutative ring is `eAll v n m`, for `n = ⟨h, lam⟩`. -/
theorem exists_map_eq_eAll (m : ℕ) {k : Type*} [CommRing k] (v : kˣ) :
    ∃ M : Matrix (Fin m → Fin (labels W lam default + 1)) (Fin m → Fin (labels W lam default + 1))
      ℤ[T;T⁻¹],
      (∀ N : Matrix _ _ ℤ[T;T⁻¹],
        N.map (LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℚ)) (parameter C)) =
          LinearMap.toMatrix (Basis.piTensorProduct fun _ : Fin m => stringBasis W lam hlam)
            (Basis.piTensorProduct fun _ => stringBasis W lam hlam)
            (piTensorE W (fun _ => lam) (fun _ => hlam) default) ↔ N = M) ∧
      M.map (LaurentPolynomial.eval₂ (Int.castRingHom k) v) =
        Sl2RMatrix.eAll v (labels W lam default) m := by
  refine ⟨_, fun N => ?_, map_eAll_T _ _ v⟩
  rw [toMatrix_piTensorE, ← map_eAll_T _ _ (parameter C)]
  refine ⟨fun h => Matrix.map_injective ?_ h, fun h => by rw [h]⟩
  let _ : Algebra ℤ[T;T⁻¹] (RatFunc ℚ) :=
    (LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℚ)) (parameter C)).toAlgebra
  exact QHolonomic.algebraMap_injective_of_T (N := C.d default) (C.d_pos default).ne' (by
    rw [RingHom.algebraMap_toAlgebra, LaurentPolynomial.eval₂_T, zpow_one, Units.val_pow_eq_pow_val,
      Units.val_mk0])

end Published3.Links.SlTwoTensorPower
