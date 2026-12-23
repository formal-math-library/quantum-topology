/-
The third root vector of a word `i j i` in the h-adic quantum group, for the braid operators
at `e^{t h}`.
-/
import Canon.Lemmas.QuantumGroup.UhRootVector

/-!
# The root vectors of the word `i j i` for the quasi-R-matrix

The quasi-R-matrix `Θ` of the `h`-adic quantum group is written with the root vectors formed
with the braid operators at `v = e^{t h}` and with the elements `K_i`, whereas the root part of
the R-matrix `R̃ R̊` uses the braid operators at `e^{-t h}` with `K_i⁻¹` in the place of `K_i`.
This file proves `T_i T_j (E_i) = E_j` and `T_i T_j (F_i) = F_j` for two indices with
`a_ij = a_ji = -1` in the first convention: the root vectors of the word `[i, j, i]` at its
last position are `E_j` and `F_j`.
-/

namespace QuantumGroup

namespace UhB

open PowerSeries

variable {I : Type*} (k : Type*) [CommRing k] [Algebra ℚ k] (C : CartanDatum I) (t : k⟦X⟧)

/-- For `a_ij = -1`: `q_i⁻¹ E_j [E_i, F_i] - [E_i, F_i] E_j = E_j K_i⁻¹`. -/
theorem inv_smul_E_mul_comm_sub {i j : I} (h : C.cartan i j = -1) :
    (((q k t ^ C.d i)⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧) •
        (E k C t j * (E k C t i * F k C t i - F k C t i * E k C t i)) -
      (E k C t i * F k C t i - F k C t i * E k C t i) * E k C t j =
    E k C t j * (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) := by
  have hbx : H k C t i * E k C t j =
      E k C t j * (H k C t i + algebraMap k⟦X⟧ (UhB k C t) (PowerSeries.C (-1 : k))) := by
    have h1 := H_mul_E_sub k C t i j
    rw [h] at h1
    rw [mul_add, map_neg, map_one, map_neg, map_one, mul_neg, mul_one, ← sub_eq_add_neg,
      eq_sub_iff_add_eq]
    rw [neg_smul, one_smul, sub_eq_iff_eq_add] at h1
    rw [h1]
    abel
  rw [E_mul_F_sub, cartan_eq_cartanEval, cartanEval_mul_of_shift hbx, add_comm (H k C t i),
    cartanEval_add_cartanSeries _ (Algebra.commutes' (PowerSeries.C (-1 : k)) (H k C t i)),
    cartanEval_algebraMap, map_eval_neg_one_cartanSeries, cartanEval_algebraMap_exp,
    ← K_inv_eq_cartanEval]
  have hq : (exp k).subst (PowerSeries.C (-1 : k) * (X * (C.d i • t))) =
      (((q k t ^ C.d i)⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧) := by
    rw [q_pow_inv_val, map_neg, map_one, neg_one_mul]
  rw [hq, map_neg, map_one, neg_one_mul, mul_add, mul_neg, ← mul_assoc (E k C t j),
    ← Algebra.commutes, ← Algebra.smul_def, smul_mul_assoc]
  abel

/-- For `a_ij = -1`: `q_i [E_i, F_i] F_j - F_j [E_i, F_i] = q_i F_j K_i`. -/
theorem smul_comm_mul_F_sub_eq_smul_mul_K {i j : I} (h : C.cartan i j = -1) :
    ((q k t ^ C.d i : (k⟦X⟧)ˣ) : k⟦X⟧) •
        ((E k C t i * F k C t i - F k C t i * E k C t i) * F k C t j) -
      F k C t j * (E k C t i * F k C t i - F k C t i * E k C t i) =
    ((q k t ^ C.d i : (k⟦X⟧)ˣ) : k⟦X⟧) • (F k C t j * (K k C t i : UhB k C t)) := by
  have hbx : H k C t i * F k C t j =
      F k C t j * (H k C t i + algebraMap k⟦X⟧ (UhB k C t) (PowerSeries.C (1 : k))) := by
    have h1 := H_mul_F_sub k C t i j
    rw [h, neg_smul, one_smul, neg_neg, sub_eq_iff_eq_add] at h1
    rw [mul_add, map_one, map_one, mul_one, h1]
    abel
  rw [E_mul_F_sub, cartan_eq_cartanEval, cartanEval_mul_of_shift hbx,
    cartanEval_add_cartanSeries _ (Algebra.commutes' (PowerSeries.C (1 : k)) (H k C t i)).symm,
    cartanEval_algebraMap, cartanEval_algebraMap, map_eval_one_cartanSeries,
    map_exp_subst_neg_cartanArg, ← K_eq_cartanEval]
  have hcomp : (Polynomial.evalRingHom (1 : k)).comp Polynomial.C = RingHom.id k := by
    ext c
    simp
  have hX : (Polynomial.evalRingHom (1 : k)) Polynomial.X = 1 := by simp
  rw [hcomp, PowerSeries.map_id, hX, id_eq, map_one, one_mul, ← q_pow_inv_val, map_one, mul_one,
    mul_add, smul_add, ← mul_assoc (F k C t j), ← Algebra.commutes, ← Algebra.smul_def,
    smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul]
  abel

variable [DecidableEq I]

/-- `T_i T_j (E_i) = E_j` for `a_ij = a_ji = -1`, with the conventions of the quasi-R-matrix of
`U_h(𝔤)` (braid operators at `v = e^{t h}`, with the elements `K_i`): the root vector `E_γ` of
the word `[i, j, i]` at its last position is `E_j`. -/
theorem rootVectorE_triple_theta {i j : I} (hij : j ≠ i) (h : C.cartan i j = -1)
    (h' : C.cartan j i = -1) :
    rootVectorE (q k t) C (E k C t) (F k C t)
      (fun i => ((K k C t i : (UhB k C t)ˣ) : UhB k C t))
      (fun i => (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t)) [i, j, i] (2 : Fin 3) = E k C t j := by
  rw [rootVectorE_triple_of_cartan_eq_neg_one _ _ _ _ _ hij h h']
  have huu : ((q k t ^ C.d i : (k⟦X⟧)ˣ) : k⟦X⟧) * (((q k t ^ C.d i)⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hgg : (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) * (K k C t i : UhB k C t) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hge : (K k C t i : UhB k C t) * E k C t i =
      (((q k t ^ C.d i : (k⟦X⟧)ˣ) : k⟦X⟧) ^ 2) • (E k C t i * (K k C t i : UhB k C t)) := by
    rw [K_mul_E, C.cartan_diag, ← Units.val_pow_eq_pow_val, zpow_ofNat]
  have hge' : (K k C t i : UhB k C t) * E k C t j =
      (((q k t ^ C.d i)⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧) • (E k C t j * (K k C t i : UhB k C t)) := by
    rw [K_mul_E, h, zpow_neg_one]
  exact braid_triple_E _ _ huu _ _ _ _ _ _ hgg hge hge' rfl (E_mul_F_of_ne k C t hij)
    (inv_smul_E_mul_comm_sub k C t h)

/-- `T_i T_j (F_i) = F_j` for `a_ij = a_ji = -1`, with the conventions of the quasi-R-matrix of
`U_h(𝔤)`: the root vector `F_γ` of the word `[i, j, i]` at its last position is `F_j`. -/
theorem rootVectorF_triple_theta {i j : I} (hij : j ≠ i) (h : C.cartan i j = -1)
    (h' : C.cartan j i = -1) :
    rootVectorF (q k t) C (E k C t) (F k C t)
      (fun i => ((K k C t i : (UhB k C t)ˣ) : UhB k C t))
      (fun i => (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t)) [i, j, i] (2 : Fin 3) = F k C t j := by
  rw [rootVectorF_triple_of_cartan_eq_neg_one _ _ _ _ _ hij h h']
  have huu : ((q k t ^ C.d i : (k⟦X⟧)ˣ) : k⟦X⟧) * (((q k t ^ C.d i)⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hgg : (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) * (K k C t i : UhB k C t) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hgf : (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) * F k C t i =
      (((q k t ^ C.d i : (k⟦X⟧)ˣ) : k⟦X⟧) ^ 2) •
        (F k C t i * (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t)) := by
    rw [K_inv_mul_F, C.cartan_diag, ← Units.val_pow_eq_pow_val, zpow_ofNat]
  have hgf' : (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) * F k C t j =
      (((q k t ^ C.d i)⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧) •
        (F k C t j * (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t)) := by
    rw [K_inv_mul_F, h, zpow_neg_one]
  exact braid_triple_F _ _ huu _ _ _ _ _ _ hgg hgf hgf' rfl (E_mul_F_of_ne k C t hij.symm)
    (smul_comm_mul_F_sub_eq_smul_mul_K k C t h)

end UhB

end QuantumGroup
