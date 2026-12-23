/-
The root vectors and the ordered monomials of a word `i j i` in the h-adic quantum group, with
the braid operators at `e^{t h}` and the `K_i`.
-/
import Canon.Lemmas.QuantumGroup.UhRootVector
import Canon.Lemmas.QuantumGroup.UhSl3Rep
import Canon.Lemmas.QuantumGroup.PBW

/-!
# The word `i j i`: root vectors at `q = e^{t h}` and ordered monomials

* `QuantumGroup.pbwDividedE_triple`, `QuantumGroup.pbwDividedF_triple`: the ordered monomials of
  a three-letter word, as products of three divided powers in decreasing order of the position.
* `QuantumGroup.UhB.rootVectorE_triple_K`, `QuantumGroup.UhB.rootVectorF_triple_K`: for
  `a_ij = a_ji = -1` the root vectors of the word `[i, j, i]` at its last position, formed with
  the braid operators at `q = e^{t h}` and the elements `K_i`, are the generators `E_j` and
  `F_j`: `T_i T_j (E_i) = E_j`, `T_i T_j (F_i) = F_j`.
* `QuantumGroup.UhB.vectorRepA2_K`, `QuantumGroup.UhB.vectorRepA2_K_zero_mul_K_one`: in the vector
  representation of type `A₂` the elements `K_0` and `K_1` act by `diag (q, q⁻¹, 1)` and
  `diag (1, q, q⁻¹)`, and their product by `diag (q, 1, q⁻¹)`.
-/

namespace QuantumGroup

section Generic

variable {I : Type*} [DecidableEq I] {k : Type*} [CommRing k] {B : Type*} [Ring B] [Algebra k B]
variable (v : kˣ) (C : CartanDatum I) (e f g ginv : I → B)

/-- The monomial `E^(n)` of a three-letter word: the divided powers of the three root vectors,
in decreasing order of the position. -/
theorem pbwDividedE_triple (i j l : I) (n : Fin 3 → ℕ) :
    pbwDividedE v C e f g ginv [i, j, l] n =
      dividedPowerB (v ^ C.d l) (rootVectorE v C e f g ginv [i, j, l] (2 : Fin 3)) (n 2) *
        (dividedPowerB (v ^ C.d j) (rootVectorE v C e f g ginv [i, j, l] (1 : Fin 3)) (n 1) *
          dividedPowerB (v ^ C.d i) (e i) (n 0)) := by
  simp [pbwDividedE, rootVectorE, List.ofFn_succ]

/-- The monomial `F^(m)` of a three-letter word: the divided powers of the three root vectors,
in decreasing order of the position. -/
theorem pbwDividedF_triple (i j l : I) (m : Fin 3 → ℕ) :
    pbwDividedF v C e f g ginv [i, j, l] m =
      dividedPowerB (v ^ C.d l) (rootVectorF v C e f g ginv [i, j, l] (2 : Fin 3)) (m 2) *
        (dividedPowerB (v ^ C.d j) (rootVectorF v C e f g ginv [i, j, l] (1 : Fin 3)) (m 1) *
          dividedPowerB (v ^ C.d i) (f i) (m 0)) := by
  simp [pbwDividedF, rootVectorF, List.ofFn_succ]

end Generic

namespace UhB

open PowerSeries

variable {I : Type*} [DecidableEq I] (k : Type*) [CommRing k] [Algebra ℚ k] (C : CartanDatum I)
  (t : k⟦X⟧)

/-- `T_i T_j (E_i) = E_j` for `a_ij = a_ji = -1`, with the braid operators at `q = e^{t h}` and
the elements `K_i`: the root vector `E_γ` of the word `[i, j, i]` at its last position, whose
root is the simple root `α_j`, is the generator `E_j`. -/
theorem rootVectorE_triple_K {i j : I} (hij : j ≠ i) (h : C.cartan i j = -1)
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
  have hΦ : (((q k t ^ C.d i)⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧) •
        (E k C t j * (E k C t i * F k C t i - F k C t i * E k C t i)) -
      (E k C t i * F k C t i - F k C t i * E k C t i) * E k C t j =
      E k C t j * (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) := by
    have h1 := smul_E_mul_comm_sub k C t h
    have h2 := congrArg (fun z => E k C t j * z) (smul_E_mul_F_sub k C t i)
    generalize E k C t i * F k C t i - F k C t i * E k C t i = Φ at h1 h2 ⊢
    simp only [mul_smul_comm, sub_smul, mul_sub] at h2
    linear_combination (norm := abel) h1 - h2
  exact braid_triple_E _ _ huu _ _ _ _ _ _ hgg hge hge' rfl (E_mul_F_of_ne k C t hij) hΦ

/-- `T_i T_j (F_i) = F_j` for `a_ij = a_ji = -1`, with the braid operators at `q = e^{t h}` and
the elements `K_i`: the root vector `F_γ` of the word `[i, j, i]` at its last position is the
generator `F_j`. -/
theorem rootVectorF_triple_K {i j : I} (hij : j ≠ i) (h : C.cartan i j = -1)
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
  have hkf : (K k C t i : UhB k C t) * F k C t j =
      ((q k t ^ C.d i : (k⟦X⟧)ˣ) : k⟦X⟧) • (F k C t j * (K k C t i : UhB k C t)) := by
    rw [K_mul_F, h, neg_neg, zpow_one]
  have hΦ : ((q k t ^ C.d i : (k⟦X⟧)ˣ) : k⟦X⟧) •
        ((E k C t i * F k C t i - F k C t i * E k C t i) * F k C t j) -
      F k C t j * (E k C t i * F k C t i - F k C t i * E k C t i) =
      ((q k t ^ C.d i : (k⟦X⟧)ˣ) : k⟦X⟧) • (F k C t j * (K k C t i : UhB k C t)) := by
    have h1 := smul_comm_mul_F_sub k C t h
    have h2 := congrArg (fun z => z * F k C t j) (smul_E_mul_F_sub k C t i)
    generalize E k C t i * F k C t i - F k C t i * E k C t i = Φ at h1 h2 ⊢
    simp only [smul_mul_assoc, sub_smul, sub_mul, hkf, hgf'] at h2
    linear_combination (norm := abel) h1 + h2
  exact braid_triple_F _ _ huu _ _ _ _ _ _ hgg hgf hgf' rfl (E_mul_F_of_ne k C t hij.symm) hΦ

section TypeA2

variable (k : Type*) [CommRing k] [Algebra ℚ k] (t : k⟦X⟧)

/-- In the vector representation of type `A₂` the element `K_i` is the diagonal matrix with
entries `e^{X w t}`, for the weights `w` of `H_i`: `diag (q, q⁻¹, 1)` for `i = 0` and
`diag (1, q, q⁻¹)` for `i = 1`, with `q = e^{X t}`. -/
theorem vectorRepA2_K (i : Fin 2) :
    vectorRepA2 k t (K k (CartanDatum.typeA 2) t i : UhB k (CartanDatum.typeA 2) t) =
      Matrix.diagonal fun a => (exp k).subst (PowerSeries.C (vectorWeight k i a) * (X * t)) := by
  have hd : (CartanDatum.typeA 2).d i = 1 := rfl
  rw [K_eq_cartanEval, map_cartanEval, vectorRepA2_H, vectorH, cartanEval_diagonal, hd, one_smul]
  congr 1
  funext a
  exact map_eval_exp_subst_cartanArg _ _

/-- In the vector representation of type `A₂` the product `K_0 K_1` is the diagonal matrix
`diag (q, 1, q⁻¹)`, with `q = e^{X t}`. -/
theorem vectorRepA2_K_zero_mul_K_one :
    vectorRepA2 k t ((K k (CartanDatum.typeA 2) t 0 : UhB k (CartanDatum.typeA 2) t) *
      (K k (CartanDatum.typeA 2) t 1 : UhB k (CartanDatum.typeA 2) t)) =
      Matrix.diagonal ![((q k t : (k⟦X⟧)ˣ) : k⟦X⟧), 1, (((q k t)⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧)] := by
  have hinv : (exp k).subst (-(X * t)) * (exp k).subst (X * t) = 1 := by
    rw [← q_inv_val, ← q_val, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  rw [map_mul, vectorRepA2_K, vectorRepA2_K, Matrix.diagonal_mul_diagonal, q_val, q_inv_val]
  congr 1
  funext a
  fin_cases a
  · simp [vectorWeight, exp_subst_zero]
  · simpa [vectorWeight] using hinv
  · simp [vectorWeight, exp_subst_zero]

end TypeA2

end UhB

end QuantumGroup
