/-
The third root vector of a word `i j i` in the h-adic quantum group.
-/
import Canon.Lemmas.QuantumGroup.RootVectorValues
import Canon.Lemmas.QuantumGroup.UhRelations
import Canon.Lemmas.QuantumGroup.UhSl2Rep

/-!
# The root vectors of the word `i j i`

For two indices with `a_ij = a_ji = -1` the braid operators satisfy `T_i T_j (E_i) = E_j` and
`T_i T_j (F_i) = F_j`.  This file proves the two identities for the root vectors of the word
`[i, j, i]` at its last position, first in an algebra with elements satisfying the relations
that are used, then in the `h`-adic quantum group with the conventions of its R-matrix.
-/

namespace QuantumGroup

section Generic

variable {k B : Type*} [CommRing k] [Ring B] [Algebra k B]

/-- In an algebra with `K E_i = u² E_i K`, `K E_j = u⁻¹ E_j K`, `E_j F = F E_j` and
`u⁻¹ E_j Φ - Φ E_j = E_j K⁻¹` for the commutator `Φ = [E_i, F]`, the element
`X (-F K) - u⁻¹ (-F K) X` with `X = E_i E_j - u⁻¹ E_j E_i` is `E_j`. -/
theorem braid_triple_E (u uinv : k) (huu : u * uinv = 1) (Ei Ej F G Ginv Φ : B)
    (hgg : Ginv * G = 1) (hge : G * Ei = (u ^ 2) • (Ei * G)) (hge' : G * Ej = uinv • (Ej * G))
    (hef : Ei * F - F * Ei = Φ) (hef' : Ej * F = F * Ej)
    (hΦ : uinv • (Ej * Φ) - Φ * Ej = Ej * Ginv) :
    (Ei * Ej - uinv • (Ej * Ei)) * (-(F * G)) -
      uinv • ((-(F * G)) * (Ei * Ej - uinv • (Ej * Ei))) = Ej := by
  have hu2 : u ^ 2 * uinv = u := by linear_combination u * huu
  have hu2' : uinv * u ^ 2 = u := by linear_combination u * huu
  have h1 : G * (Ei * Ej - uinv • (Ej * Ei)) = u • ((Ei * Ej - uinv • (Ej * Ei)) * G) := by
    have a : G * (Ei * Ej) = u • (Ei * Ej * G) := by
      rw [← mul_assoc, hge, smul_mul_assoc, mul_assoc, hge', mul_smul_comm, smul_smul, ← mul_assoc,
        hu2]
    have b : G * (Ej * Ei) = u • (Ej * Ei * G) := by
      rw [← mul_assoc, hge', smul_mul_assoc, mul_assoc, hge, mul_smul_comm, smul_smul, ← mul_assoc,
        hu2']
    rw [mul_sub, mul_smul_comm, a, b, sub_mul, smul_mul_assoc, smul_sub, smul_comm]
  have hFE : F * Ei = Ei * F - Φ := by rw [← hef]; abel
  have h2 : F * (Ei * Ej - uinv • (Ej * Ei)) =
      (Ei * Ej - uinv • (Ej * Ei)) * F + Ej * Ginv := by
    have a : F * (Ei * Ej) = Ei * Ej * F - Φ * Ej := by
      rw [← mul_assoc, hFE, sub_mul, mul_assoc Ei F, ← hef', mul_assoc]
    have b : F * (Ej * Ei) = Ej * Ei * F - Ej * Φ := by
      rw [← mul_assoc, ← hef', mul_assoc, hFE, mul_sub, mul_assoc]
    rw [mul_sub, mul_smul_comm, a, b, ← hΦ, sub_mul, smul_mul_assoc, smul_sub]
    abel
  calc (Ei * Ej - uinv • (Ej * Ei)) * (-(F * G)) -
        uinv • ((-(F * G)) * (Ei * Ej - uinv • (Ej * Ei)))
      = -((Ei * Ej - uinv • (Ej * Ei)) * F * G) +
          (uinv * u) • (F * (Ei * Ej - uinv • (Ej * Ei)) * G) := by
        rw [neg_mul, mul_assoc F G, h1, mul_smul_comm, smul_neg, smul_smul, mul_neg, mul_assoc,
          mul_assoc F]
        abel
    _ = Ej * (Ginv * G) := by
        rw [mul_comm uinv u, huu, one_smul, h2, add_mul, mul_assoc Ej]
        abel
    _ = Ej := by rw [hgg, mul_one]

/-- The companion of `braid_triple_E` for the `F`s: with `Y = F_j F_i - u F_i F_j` the element
`(-K⁻¹ E_i) Y - u Y (-K⁻¹ E_i)` is `F_j`, given `K⁻¹ F_i = u² F_i K⁻¹`, `K⁻¹ F_j = u⁻¹ F_j K⁻¹`,
`E_i F_j = F_j E_i` and `u Φ F_j - F_j Φ = u F_j K` for the commutator `Φ = [E_i, F_i]`. -/
theorem braid_triple_F (u uinv : k) (huu : u * uinv = 1) (Ei Fi Fj G Ginv Φ : B)
    (hgg : Ginv * G = 1) (hgf : Ginv * Fi = (u ^ 2) • (Fi * Ginv))
    (hgf' : Ginv * Fj = uinv • (Fj * Ginv))
    (hef : Ei * Fi - Fi * Ei = Φ) (hef' : Ei * Fj = Fj * Ei)
    (hΦ : u • (Φ * Fj) - Fj * Φ = u • (Fj * G)) :
    (-(Ginv * Ei)) * (Fj * Fi - u • (Fi * Fj)) -
      u • ((Fj * Fi - u • (Fi * Fj)) * (-(Ginv * Ei))) = Fj := by
  have hu2 : u ^ 2 * uinv = u := by linear_combination u * huu
  have hu2' : uinv * u ^ 2 = u := by linear_combination u * huu
  have h1 : Ginv * (Fj * Fi - u • (Fi * Fj)) = u • ((Fj * Fi - u • (Fi * Fj)) * Ginv) := by
    have a : Ginv * (Fj * Fi) = u • (Fj * Fi * Ginv) := by
      rw [← mul_assoc, hgf', smul_mul_assoc, mul_assoc, hgf, mul_smul_comm, smul_smul, ← mul_assoc,
        hu2']
    have b : Ginv * (Fi * Fj) = u • (Fi * Fj * Ginv) := by
      rw [← mul_assoc, hgf, smul_mul_assoc, mul_assoc, hgf', mul_smul_comm, smul_smul, ← mul_assoc,
        hu2]
    rw [mul_sub, mul_smul_comm, a, b, sub_mul, smul_mul_assoc, smul_sub, smul_comm]
  have hFE : Fi * Ei = Ei * Fi - Φ := by rw [← hef]; abel
  have h2 : (Fj * Fi - u • (Fi * Fj)) * Ei =
      Ei * (Fj * Fi - u • (Fi * Fj)) + u • (Fj * G) := by
    have a : Fj * Fi * Ei = Ei * (Fj * Fi) - Fj * Φ := by
      rw [mul_assoc, hFE, mul_sub, ← mul_assoc, ← hef', mul_assoc]
    have b : Fi * Fj * Ei = Ei * (Fi * Fj) - Φ * Fj := by
      rw [mul_assoc, ← hef', ← mul_assoc, hFE, sub_mul, mul_assoc]
    rw [sub_mul, smul_mul_assoc, a, b, ← hΦ, mul_sub, mul_smul_comm, smul_sub]
    abel
  calc (-(Ginv * Ei)) * (Fj * Fi - u • (Fi * Fj)) -
        u • ((Fj * Fi - u • (Fi * Fj)) * (-(Ginv * Ei)))
      = Ginv * ((Fj * Fi - u • (Fi * Fj)) * Ei - Ei * (Fj * Fi - u • (Fi * Fj))) := by
        rw [mul_sub Ginv, ← mul_assoc Ginv (Fj * Fi - u • (Fi * Fj)), h1, mul_neg, smul_neg,
          smul_mul_assoc, mul_assoc _ Ginv Ei, neg_mul, mul_assoc Ginv Ei]
        abel
    _ = (u * uinv) • (Fj * (Ginv * G)) := by
        rw [h2, add_sub_cancel_left, mul_smul_comm, ← mul_assoc, hgf', smul_mul_assoc, smul_smul,
          mul_assoc]
    _ = Fj := by rw [huu, one_smul, hgg, mul_one]

variable {I : Type*} [DecidableEq I] (v : kˣ) {C : CartanDatum I} (e f g ginv : I → B)

/-- When `a i j = -1` the second root vector `E_γ` of the word `[i, j, i]` is
`E_i E_j - v_i⁻¹ E_j E_i`. -/
theorem rootVectorE_triple_one_of_cartan_eq_neg_one {i j : I} (hij : j ≠ i)
    (h : C.cartan i j = -1) :
    rootVectorE v C e f g ginv [i, j, i] (1 : Fin 3) =
      e i * e j - (((v ^ C.d i)⁻¹ : kˣ) : k) • (e j * e i) := by
  rw [sub_eq_add_neg]
  simp [rootVectorE, braidSubst, hij, h, Finset.sum_range_succ, dividedPower_zero,
    dividedPower_one]

/-- When `a i j = -1` the second root vector `F_γ` of the word `[i, j, i]` is
`F_j F_i - v_i F_i F_j`. -/
theorem rootVectorF_triple_one_of_cartan_eq_neg_one {i j : I} (hij : j ≠ i)
    (h : C.cartan i j = -1) :
    rootVectorF v C e f g ginv [i, j, i] (1 : Fin 3) =
      f j * f i - ((v ^ C.d i : kˣ) : k) • (f i * f j) := by
  rw [sub_eq_add_neg]
  simp [rootVectorF, braidSubst, hij, h, Finset.sum_range_succ, dividedPower_zero,
    dividedPower_one]

/-- When `a i j = a j i = -1` the third root vector `E_γ` of the word `[i, j, i]` is
`X (-F_i K_i) - v_i⁻¹ (-F_i K_i) X` with `X = E_i E_j - v_i⁻¹ E_j E_i`. -/
theorem rootVectorE_triple_of_cartan_eq_neg_one {i j : I} (hij : j ≠ i)
    (h : C.cartan i j = -1) (h' : C.cartan j i = -1) :
    rootVectorE v C e f g ginv [i, j, i] (2 : Fin 3) =
      (e i * e j - (((v ^ C.d i)⁻¹ : kˣ) : k) • (e j * e i)) * (-(f i * g i)) -
        (((v ^ C.d i)⁻¹ : kˣ) : k) •
          ((-(f i * g i)) * (e i * e j - (((v ^ C.d i)⁻¹ : kˣ) : k) • (e j * e i))) := by
  have hd : C.d j = C.d i := by
    have := C.symm i j
    rw [h, h'] at this
    omega
  rw [sub_eq_add_neg, sub_eq_add_neg]
  simp [rootVectorE, braidSubst, hij, hij.symm, h, h', hd, Finset.sum_range_succ,
    dividedPower_zero, dividedPower_one]

/-- When `a i j = a j i = -1` the third root vector `F_γ` of the word `[i, j, i]` is
`(-K_i⁻¹ E_i) Y - v_i Y (-K_i⁻¹ E_i)` with `Y = F_j F_i - v_i F_i F_j`. -/
theorem rootVectorF_triple_of_cartan_eq_neg_one {i j : I} (hij : j ≠ i)
    (h : C.cartan i j = -1) (h' : C.cartan j i = -1) :
    rootVectorF v C e f g ginv [i, j, i] (2 : Fin 3) =
      (-(ginv i * e i)) * (f j * f i - ((v ^ C.d i : kˣ) : k) • (f i * f j)) -
        ((v ^ C.d i : kˣ) : k) •
          ((f j * f i - ((v ^ C.d i : kˣ) : k) • (f i * f j)) * (-(ginv i * e i))) := by
  have hd : C.d j = C.d i := by
    have := C.symm i j
    rw [h, h'] at this
    omega
  rw [sub_eq_add_neg, sub_eq_add_neg]
  simp [rootVectorF, braidSubst, hij, hij.symm, h, h', hd, Finset.sum_range_succ,
    dividedPower_zero, dividedPower_one]

end Generic

namespace UhB

open PowerSeries

variable {I : Type*} (k : Type*) [CommRing k] [Algebra ℚ k] (C : CartanDatum I) (t : k⟦X⟧)

/-- For `a_ij = -1`: `q_i E_j [E_i, F_i] - [E_i, F_i] E_j = E_j K_i`. -/
theorem smul_E_mul_comm_sub {i j : I} (h : C.cartan i j = -1) :
    ((q k t ^ C.d i : (k⟦X⟧)ˣ) : k⟦X⟧) •
        (E k C t j * (E k C t i * F k C t i - F k C t i * E k C t i)) -
      (E k C t i * F k C t i - F k C t i * E k C t i) * E k C t j =
    E k C t j * (K k C t i : UhB k C t) := by
  have hbx : H k C t i * E k C t j =
      E k C t j * (H k C t i + algebraMap k⟦X⟧ (UhB k C t) (PowerSeries.C (-1 : k))) := by
    have h1 := H_mul_E_sub k C t i j
    rw [h] at h1
    rw [mul_add, map_neg, map_one, map_neg, map_one, mul_neg, mul_one, ← sub_eq_add_neg,
      eq_sub_iff_add_eq]
    rw [neg_smul, one_smul, sub_eq_iff_eq_add] at h1
    rw [h1]
    abel
  rw [E_mul_F_sub, cartan_eq_cartanEval, cartanEval_mul_of_shift hbx,
    cartanEval_add_cartanSeries _ (Algebra.commutes' (PowerSeries.C (-1 : k)) (H k C t i)).symm,
    cartanEval_algebraMap, cartanEval_algebraMap, map_eval_neg_one_cartanSeries,
    map_exp_subst_neg_cartanArg]
  have hcomp : (Polynomial.evalRingHom (-1 : k)).comp Polynomial.C = RingHom.id k := by
    ext c
    simp
  have hX : (Polynomial.evalRingHom (-1 : k)) Polynomial.X = -1 := by simp
  rw [hcomp, PowerSeries.map_id, hX, id_eq, map_neg, map_one, neg_one_mul, neg_neg, ← q_pow_val,
    ← K_eq_cartanEval, map_neg, map_one, mul_neg, mul_one, mul_add, mul_neg, ← mul_assoc,
    ← Algebra.commutes, ← Algebra.smul_def]
  abel

/-- For `a_ij = -1`: `q_i⁻¹ [E_i, F_i] F_j - F_j [E_i, F_i] = q_i⁻¹ F_j K_i⁻¹`. -/
theorem smul_comm_mul_F_sub {i j : I} (h : C.cartan i j = -1) :
    (((q k t ^ C.d i)⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧) •
        ((E k C t i * F k C t i - F k C t i * E k C t i) * F k C t j) -
      F k C t j * (E k C t i * F k C t i - F k C t i * E k C t i) =
    (((q k t ^ C.d i)⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧) •
      (F k C t j * (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t)) := by
  have hbx : H k C t i * F k C t j =
      F k C t j * (H k C t i + algebraMap k⟦X⟧ (UhB k C t) (PowerSeries.C (1 : k))) := by
    have h1 := H_mul_F_sub k C t i j
    rw [h, neg_smul, one_smul, neg_neg, sub_eq_iff_eq_add] at h1
    rw [mul_add, map_one, map_one, mul_one, h1]
    abel
  rw [E_mul_F_sub, cartan_eq_cartanEval, cartanEval_mul_of_shift hbx, add_comm (H k C t i),
    cartanEval_add_cartanSeries _ (Algebra.commutes' (PowerSeries.C (1 : k)) (H k C t i)),
    cartanEval_algebraMap, map_eval_one_cartanSeries, cartanEval_algebraMap_exp, map_one, one_mul,
    map_one, one_mul, ← q_pow_val, ← K_inv_eq_cartanEval, mul_add, smul_add, ← Algebra.smul_def,
    mul_smul_comm, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
  abel

variable [DecidableEq I]

/-- `T_i T_j (E_i) = E_j` for `a_ij = a_ji = -1`: with the conventions of the R-matrix of
`U_h(𝔤)` (braid operators at `e^{-t h}`, with `K_i⁻¹` in the place of `K_i`) the root vector
`E_γ` of the word `[i, j, i]` at its last position is `E_j`. -/
theorem rootVectorE_triple {i j : I} (hij : j ≠ i) (h : C.cartan i j = -1)
    (h' : C.cartan j i = -1) :
    rootVectorE (q k (-t)) C (E k C t) (F k C t)
      (fun i => (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t))
      (fun i => ((K k C t i : (UhB k C t)ˣ) : UhB k C t)) [i, j, i] (2 : Fin 3) = E k C t j := by
  rw [rootVectorE_triple_of_cartan_eq_neg_one _ _ _ _ _ hij h h']
  have huu : ((q k (-t) ^ C.d i : (k⟦X⟧)ˣ) : k⟦X⟧) *
      (((q k (-t) ^ C.d i)⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hgg : (K k C t i : UhB k C t) * (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hge : (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) * E k C t i =
      (((q k (-t) ^ C.d i : (k⟦X⟧)ˣ) : k⟦X⟧) ^ 2) •
        (E k C t i * (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t)) := by
    rw [K_inv_mul_E, C.cartan_diag, q_neg_eq, ← Units.val_pow_eq_pow_val, zpow_neg, zpow_ofNat,
      inv_pow, inv_pow]
  have hge' : (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) * E k C t j =
      (((q k (-t) ^ C.d i)⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧) •
        (E k C t j * (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t)) := by
    rw [K_inv_mul_E, h, q_neg_eq, neg_neg, zpow_one, inv_pow, inv_inv]
  have hΦ : (((q k (-t) ^ C.d i)⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧) •
        (E k C t j * (E k C t i * F k C t i - F k C t i * E k C t i)) -
      (E k C t i * F k C t i - F k C t i * E k C t i) * E k C t j =
      E k C t j * (K k C t i : UhB k C t) := by
    rw [q_neg_eq, inv_pow, inv_inv]
    exact smul_E_mul_comm_sub k C t h
  exact braid_triple_E _ _ huu _ _ _ _ _ _ hgg hge hge' rfl (E_mul_F_of_ne k C t hij) hΦ

/-- `T_i T_j (F_i) = F_j` for `a_ij = a_ji = -1`: with the conventions of the R-matrix of
`U_h(𝔤)` the root vector `F_γ` of the word `[i, j, i]` at its last position is `F_j`. -/
theorem rootVectorF_triple {i j : I} (hij : j ≠ i) (h : C.cartan i j = -1)
    (h' : C.cartan j i = -1) :
    rootVectorF (q k (-t)) C (E k C t) (F k C t)
      (fun i => (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t))
      (fun i => ((K k C t i : (UhB k C t)ˣ) : UhB k C t)) [i, j, i] (2 : Fin 3) = F k C t j := by
  rw [rootVectorF_triple_of_cartan_eq_neg_one _ _ _ _ _ hij h h']
  have huu : ((q k (-t) ^ C.d i : (k⟦X⟧)ˣ) : k⟦X⟧) *
      (((q k (-t) ^ C.d i)⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hgg : (K k C t i : UhB k C t) * (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hgf : (K k C t i : UhB k C t) * F k C t i =
      (((q k (-t) ^ C.d i : (k⟦X⟧)ˣ) : k⟦X⟧) ^ 2) • (F k C t i * (K k C t i : UhB k C t)) := by
    rw [K_mul_F, C.cartan_diag, q_neg_eq, ← Units.val_pow_eq_pow_val, zpow_neg, zpow_ofNat,
      inv_pow, inv_pow]
  have hgf' : (K k C t i : UhB k C t) * F k C t j =
      (((q k (-t) ^ C.d i)⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧) • (F k C t j * (K k C t i : UhB k C t)) := by
    rw [K_mul_F, h, q_neg_eq, neg_neg, zpow_one, inv_pow, inv_inv]
  have hΦ : ((q k (-t) ^ C.d i : (k⟦X⟧)ˣ) : k⟦X⟧) •
        ((E k C t i * F k C t i - F k C t i * E k C t i) * F k C t j) -
      F k C t j * (E k C t i * F k C t i - F k C t i * E k C t i) =
      ((q k (-t) ^ C.d i : (k⟦X⟧)ˣ) : k⟦X⟧) •
        (F k C t j * (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t)) := by
    rw [q_neg_eq, inv_pow]
    exact smul_comm_mul_F_sub k C t h
  exact braid_triple_F _ _ huu _ _ _ _ _ _ hgg hgf hgf' rfl (E_mul_F_of_ne k C t hij.symm) hΦ

end UhB

end QuantumGroup
