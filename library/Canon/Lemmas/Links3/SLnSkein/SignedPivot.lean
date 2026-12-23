/-
The signed pivot of quantum SL(n) and its kink form.
-/
import Canon.Lemmas.QuantumMatrix.RFormKink

/-!
# The signed pivot of quantum `SL(n)`

The character of `O_q(SL_n)` with the entries `(-1)^(n-1) q^(n-1-2i)` on the diagonal implements the
square of the antipode, as the pivot without signs does. Its kink form is central and takes the
value `(-1)^(n-1) c q^n` on the vector comodule and on its dual, for the r-form scaled by `c`.

* `Published3.SLnVector.signedPivot`: the character.
* `Published3.SLnVector.antipode_antipode_hitL_signedPivot`: it implements the square of the
  antipode.
* `Published3.SLnVector.kinkForm_signedPivot_x`,
  `Published3.SLnVector.kinkForm_signedPivot_antipode_x`: the values of its kink form.
-/

open scoped TensorProduct

open QuantumGroup FDComod VerlindeSL

namespace Published3.SLnVector

variable (q : ℂˣ) (n : ℕ)

/-- The signed weights have the product one. -/
theorem prod_signedWeight :
    (List.ofFn fun i : Fin n => (-1 : ℂ) ^ (n - 1) * pivotWeight q n i).prod = 1 := by
  have h := prod_pivotWeight q n
  rw [List.prod_ofFn] at h ⊢
  rw [Finset.prod_mul_distrib, h, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_one,
    ← pow_mul, mul_comm]
  exact (Nat.even_mul_pred_self n).neg_one_pow

/-- The signed pivot: the character of `O_q(SL_n)` with `(-1)^(n-1) q^(n-1-2i)` on the diagonal. -/
noncomputable def signedPivot : (OqSL ℂ q n).1 →ₐ[ℂ] ℂ :=
  OqSL.lift (fun i j => if i = j then (-1 : ℂ) ^ (n - 1) * pivotWeight q n i else 0)
    (rel_diagonal q _ (fun _ _ => mul_comm _ _) (prod_signedWeight q n))

variable {q n}

/-- The signed pivot on the generators. -/
theorem signedPivot_x (i j : Fin n) : signedPivot q n (OqSL.x i j) =
    if i = j then (-1 : ℂ) ^ (n - 1) * pivotWeight q n i else 0 :=
  OqSL.lift_x _ _ i j

/-- The signed pivot implements the square of the antipode. -/
theorem antipode_antipode_hitL_signedPivot (a : (OqSL ℂ q n).1) :
    HopfAlgebra.antipode ℂ (HopfAlgebra.antipode ℂ (hitL a (signedPivot q n).toLinearMap)) =
      hitR a (signedPivot q n).toLinearMap := by
  let A := (OqSL ℂ q n).1
  let S2 : A →ₐ[ℂ] A := AlgHom.ofLinearMap (antipodeSq q n)
    (by simp [antipodeSq, HopfAlgebra.antipode_one])
    (fun a b => by simp [antipodeSq, HopfAlgebra.antipode_mul_antidistrib])
  let L : A →ₐ[ℂ] A := S2.comp ((Algebra.TensorProduct.rid ℂ ℂ A).toAlgHom.comp
    ((Algebra.TensorProduct.map (AlgHom.id ℂ A) (signedPivot q n)).comp
      (Bialgebra.comulAlgHom ℂ A)))
  let R : A →ₐ[ℂ] A := (Algebra.TensorProduct.lid ℂ A).toAlgHom.comp
    ((Algebra.TensorProduct.map (signedPivot q n) (AlgHom.id ℂ A)).comp (Bialgebra.comulAlgHom ℂ A))
  have h : L = R := by
    apply OqSL.hom_ext
    intro i j
    change antipodeSq q n (Algebra.TensorProduct.rid ℂ ℂ A
        (Algebra.TensorProduct.map (AlgHom.id ℂ A) (signedPivot q n)
          (Coalgebra.comul (OqSL.x i j)))) =
      Algebra.TensorProduct.lid ℂ A
        (Algebra.TensorProduct.map (signedPivot q n) (AlgHom.id ℂ A) (Coalgebra.comul (OqSL.x i j)))
    rw [OqSL.coalgebra_comul_x]
    simp only [map_sum, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      Algebra.TensorProduct.rid_tmul, Algebra.TensorProduct.lid_tmul, map_smul, signedPivot_x,
      ite_smul, zero_smul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [antipodeSq, LinearMap.comp_apply, OqSL.antipode_antipode_x, smul_smul]
    congr 1
    field_simp [pivotWeight_ne_zero (q := q) j]
  exact LinearMap.congr_fun (congrArg AlgHom.toLinearMap h) a

/-- The signed pivot of the antipode of a generator. -/
theorem signedPivot_antipode_x (i j : Fin n) :
    signedPivot q n (HopfAlgebra.antipode ℂ (OqSL.x i j)) =
      (-1 : ℂ) ^ (n - 1) * pivot q n (HopfAlgebra.antipode ℂ (OqSL.x i j)) := by
  have hsq : (-1 : ℂ) ^ (n - 1) * (-1 : ℂ) ^ (n - 1) = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have h := congrArg (signedPivot q n) ((isComatrix_x (q := q)).sum_mul_antipode i j)
  simp only [map_sum, map_mul, signedPivot_x, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true] at h
  rw [pivot_antipode_x]
  split_ifs at h ⊢ with hij
  · rw [map_one, mul_assoc] at h
    have h2 := eq_inv_of_mul_eq_one_right (a := (-1 : ℂ) ^ (n - 1)) h
    rw [← eq_inv_of_mul_eq_one_right hsq] at h2
    rw [← h2, mul_comm (pivotWeight q n i), mul_assoc, mul_inv_cancel₀ (pivotWeight_ne_zero i),
      mul_one]
  · rw [map_zero] at h
    rw [mul_zero]
    exact (mul_eq_zero.1 h).resolve_left
      (mul_ne_zero (left_ne_zero_of_mul_eq_one hsq) (pivotWeight_ne_zero i))

variable {c : ℂ} (hc : c ^ n * (q : ℂ) = 1)

/-- The value of the kink form of the signed pivot on the vector comodule. -/
theorem kinkForm_signedPivot_x (i j : Fin n) :
    (OqSL.rForm hc).kinkForm (signedPivot q n) (OqSL.x i j) =
      if i = j then (-1 : ℂ) ^ (n - 1) * (c * (q : ℂ) ^ n) else 0 := by
  have h := kinkForm_x hc i j
  rw [RForm.kinkForm_comatrix _ _ (isComatrix_x (q := q))] at h ⊢
  rw [← mul_zero ((-1 : ℂ) ^ (n - 1)), ← mul_ite, ← h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [signedPivot_x, pivot_x, ← mul_assoc, mul_ite, mul_zero]

/-- The value of the kink form of the signed pivot on the dual of the vector comodule. -/
theorem kinkForm_signedPivot_antipode_x (i j : Fin n) :
    (OqSL.rForm hc).kinkForm (signedPivot q n) (HopfAlgebra.antipode ℂ (OqSL.x j i)) =
      if i = j then (-1 : ℂ) ^ (n - 1) * (c * (q : ℂ) ^ n) else 0 := by
  have h := kinkForm_antipode_x hc i j
  rw [RForm.kinkForm_comatrix _ _ (isComatrix_x (q := q)).transpose_antipode] at h ⊢
  rw [← mul_zero ((-1 : ℂ) ^ (n - 1)), ← mul_ite, ← h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [signedPivot_antipode_x, ← mul_assoc]

end Published3.SLnVector
