/-
The braid relation of Lusztig's operators `T'_{i,-1}` for two indices joined by a simple edge.
-/
import Canon.Lemmas.QuantumGroup.LusztigPBW.BraidSubstInv
import Canon.Lemmas.RootSystem.BraidRelation
import Canon.Lemmas.RootSystem.SmallRank

/-!
# The braid relation `T'_i T'_j T'_i = T'_j T'_i T'_j`

Let `U` be the quantized enveloping algebra of a Cartan datum of finite type, at a unit `q` that
is not a root of unity, with torus part indexed by the root lattice, and let
`T'_i = Uq.braidHomConj k q hC hq i` be Lusztig's operator `T'_{i,-1}`, the conjugate of the braid
automorphism `T_i = T''_{i,1}` by the anti-involution `σ`.  For two indices with
`a i j = a j i = -1` the operators satisfy the braid relation of the Weyl group.

## Main results

* `Uq.braidHomConj_E_self`, `braidHomConj_F_self`, `braidHomConj_K`,
  `braidHomConj_E_of_cartan_eq_neg_one`, `braidHomConj_F_of_cartan_eq_neg_one`: the values of
  `T'_i` on the generators.
* `Uq.braidHomConj_braidHomConj_E`, `braidHomConj_braidHomConj_F`:
  `T'_i T'_j (E_i) = E_j` and `T'_i T'_j (F_i) = F_j` when `a i j = a j i = -1`.
* `Uq.braidHomConj_braid_three`: `T'_i T'_j T'_i = T'_j T'_i T'_j` when `a i j = a j i = -1`.
* `Uq.lift_braidSubstInv_braid_three`: the same for the substitutions `braidSubstInv` on the
  free algebra, after evaluation in `U`.
-/

namespace QuantumGroup

section Abstract

variable {k : Type*} [Field k] {B : Type*} [Ring B] [Algebra k B]

/-- The computation behind `T'_i T'_j (E_i) = E_j` for `a i j = a j i = -1`, in any algebra: with
`E = E_i`, `F = F_i`, `K = K_i`, `K' = K_i⁻¹`, `X = E_j`, `c = q_i`, `ci = q_i⁻¹` and
`s = (q_i - q_i⁻¹)⁻¹`. -/
theorem braid_three_aux_E (E F K K' X : B) (c ci s : k) (hc : c * ci = 1)
    (hs : s * (c - ci) = 1) (hFX : F * X = X * F) (hEF : E * F - F * E = s • (K - K'))
    (hEK' : E * K' = (c * c) • (K' * E)) (hXK' : X * K' = ci • (K' * X))
    (hXK : X * K = c • (K * X)) (hK'K : K' * K = 1) :
    -(K' * F) * (X * E - ci • (E * X)) - ci • ((X * E - ci • (E * X)) * -(K' * F)) = X := by
  have hFX' : ∀ t, F * (X * t) = X * (F * t) := fun t => by rw [← mul_assoc, hFX, mul_assoc]
  have hFE : F * E = E * F - s • (K - K') := by rw [← hEF]; abel
  have hFE' : ∀ t, F * (E * t) = E * (F * t) - s • (K * t - K' * t) := fun t => by
    rw [← mul_assoc, hFE, sub_mul, smul_mul_assoc, sub_mul, mul_assoc]
  have hXK'_ : ∀ t, X * (K' * t) = ci • (K' * (X * t)) := fun t => by
    rw [← mul_assoc, hXK', smul_mul_assoc, mul_assoc]
  have hEK'_ : ∀ t, E * (K' * t) = (c * c) • (K' * (E * t)) := fun t => by
    rw [← mul_assoc, hEK', smul_mul_assoc, mul_assoc]
  have hK'K_ : ∀ t, K' * (K * t) = t := fun t => by rw [← mul_assoc, hK'K, one_mul]
  simp only [neg_mul, mul_neg, mul_sub, sub_mul, smul_sub, mul_smul_comm, smul_mul_assoc,
    mul_assoc, smul_smul, neg_sub, hFX, hFX', hFE, hFE', hXK, hXK', hXK'_, hEK'_, hK'K_]
  match_scalars
  · linear_combination hs
  · ring
  · linear_combination (c * ci + 1) * hc
  · linear_combination (-ci * (c * ci + 1)) * hc

/-- The computation behind `T'_i T'_j (F_i) = F_j` for `a i j = a j i = -1`, in any algebra: with
`E = E_i`, `F = F_i`, `K = K_i`, `K' = K_i⁻¹`, `Y = F_j`, `c = q_i`, `ci = q_i⁻¹` and
`s = (q_i - q_i⁻¹)⁻¹`. -/
theorem braid_three_aux_F (E F K K' Y : B) (c ci s : k) (hc : c * ci = 1)
    (hs : s * (c - ci) = 1) (hEY : E * Y = Y * E) (hEF : E * F - F * E = s • (K - K'))
    (hKF : K * F = (ci * ci) • (F * K)) (hKY : K * Y = c • (Y * K))
    (hK'Y : K' * Y = ci • (Y * K')) (hK'K : K' * K = 1) :
    (F * Y - c • (Y * F)) * -(E * K) - c • (-(E * K) * (F * Y - c • (Y * F))) = Y := by
  have hEY' : ∀ t, E * (Y * t) = Y * (E * t) := fun t => by rw [← mul_assoc, hEY, mul_assoc]
  have hEF0 : E * F = F * E + s • (K - K') := by rw [← hEF]; abel
  have hEF' : ∀ t, E * (F * t) = F * (E * t) + s • (K * t - K' * t) := fun t => by
    rw [← mul_assoc, hEF0, add_mul, smul_mul_assoc, sub_mul, mul_assoc]
  have hKF' : ∀ t, K * (F * t) = (ci * ci) • (F * (K * t)) := fun t => by
    rw [← mul_assoc, hKF, smul_mul_assoc, mul_assoc]
  have hKY' : ∀ t, K * (Y * t) = c • (Y * (K * t)) := fun t => by
    rw [← mul_assoc, hKY, smul_mul_assoc, mul_assoc]
  have hK'Y' : ∀ t, K' * (Y * t) = ci • (Y * (K' * t)) := fun t => by
    rw [← mul_assoc, hK'Y, smul_mul_assoc, mul_assoc]
  simp only [neg_mul, mul_neg, mul_sub, sub_mul, mul_add, smul_sub, smul_add, mul_smul_comm,
    smul_mul_assoc, mul_assoc, smul_smul, neg_sub, mul_one, hEY', hEF', hKF, hKF', hKY, hKY',
    hK'Y', hK'K]
  match_scalars
  · linear_combination (-c * (c * ci + 1)) * hc
  · linear_combination (c * ci + 1) * hc
  · ring
  · linear_combination (c * ci) ^ 2 * hs + (c * ci + 1) * hc

/-- Inverting a commutation relation up to a unit scalar. -/
theorem eq_units_smul_of_eq_units_smul {a b : B} {u v : kˣ} (h : a * b = (u : k) • (b * a))
    (huv : v * u = 1) : b * a = (v : k) • (a * b) := by
  rw [h, smul_smul, ← Units.val_mul, huv, Units.val_one, one_smul]

end Abstract

namespace Uq

open Finsupp

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type*} [Field k]
  {q : kˣ}

/-- `T'_i (E_i) = -K_i⁻¹ F_i`. -/
theorem braidHomConj_E_self (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (i : I) :
    braidHomConj k q hC hq i (E k q (RootDatum.rootLattice C) i) =
      -(K k q (RootDatum.rootLattice C) (single i (-1)) * F k q (RootDatum.rootLattice C) i) := by
  rw [braidHomConj_apply, sigma_E, braidHom_E, braidE, if_pos rfl, map_neg, sigma_mul, sigma_K,
    sigma_F, ← single_neg]

/-- `T'_i (F_i) = -E_i K_i`. -/
theorem braidHomConj_F_self (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (i : I) :
    braidHomConj k q hC hq i (F k q (RootDatum.rootLattice C) i) =
      -(E k q (RootDatum.rootLattice C) i * K k q (RootDatum.rootLattice C) (single i 1)) := by
  rw [braidHomConj_apply, sigma_F, braidHom_F, braidF, if_pos rfl, map_neg, sigma_mul, sigma_K,
    sigma_E, ← single_neg, neg_neg]

/-- `T'_i (K_μ) = K_(s_i μ)`. -/
theorem braidHomConj_K (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (i : I)
    (μ : I →₀ ℤ) :
    braidHomConj k q hC hq i (K k q (RootDatum.rootLattice C) μ) =
      K k q (RootDatum.rootLattice C) (C.rootLatticeReflection i μ) := by
  rw [braidHomConj_apply, sigma_K, braidHom_K, sigma_K, map_neg, neg_neg]

/-- `T'_i (E_j) = E_j E_i - q_i⁻¹ E_i E_j` when `a i j = -1`. -/
theorem braidHomConj_E_of_cartan_eq_neg_one (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {i j : I} (hji : j ≠ i) (h : C.cartan i j = -1) :
    braidHomConj k q hC hq i (E k q (RootDatum.rootLattice C) j) =
      E k q (RootDatum.rootLattice C) j * E k q (RootDatum.rootLattice C) i -
        (((q ^ C.d i)⁻¹ : kˣ) : k) •
          (E k q (RootDatum.rootLattice C) i * E k q (RootDatum.rootLattice C) j) := by
  rw [braidHomConj_apply, sigma_E, braidHom_E, braidE_eq_sum hq hji, h]
  simp [Finset.sum_range_succ, sigma_mul, sub_eq_add_neg]

/-- `T'_i (F_j) = F_i F_j - q_i F_j F_i` when `a i j = -1`. -/
theorem braidHomConj_F_of_cartan_eq_neg_one (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {i j : I} (hji : j ≠ i) (h : C.cartan i j = -1) :
    braidHomConj k q hC hq i (F k q (RootDatum.rootLattice C) j) =
      F k q (RootDatum.rootLattice C) i * F k q (RootDatum.rootLattice C) j -
        ((q ^ C.d i : kˣ) : k) •
          (F k q (RootDatum.rootLattice C) j * F k q (RootDatum.rootLattice C) i) := by
  rw [braidHomConj_apply, sigma_F, braidHom_F, braidF_eq_sum hq hji, h]
  simp [Finset.sum_range_succ, sigma_mul, sub_eq_add_neg]

omit [Fintype I] [DecidableEq I] in
/-- The scalars `q_i`, `q_i⁻¹` and `(q_i - q_i⁻¹)⁻¹` of the commutation relations. -/
theorem inv_sub_inv_mul_sub (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (i : I) :
    (((q ^ C.d i : kˣ) : k) - ((q ^ C.d i)⁻¹ : kˣ))⁻¹ *
      (((q ^ C.d i : kˣ) : k) - ((q ^ C.d i)⁻¹ : kˣ)) = 1 := by
  refine inv_mul_cancel₀ ?_
  rw [Units.val_inv_eq_inv_val]
  exact KBinomial.sub_inv_ne_zero (pow_d_ne_one hq i)

/-- `T'_i T'_j (E_i) = E_j` when `a i j = a j i = -1`. -/
theorem braidHomConj_braidHomConj_E (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    {i j : I} (hji : j ≠ i) (h : C.cartan i j = -1) (h' : C.cartan j i = -1) :
    braidHomConj k q hC hq i (braidHomConj k q hC hq j (E k q (RootDatum.rootLattice C) i)) =
      E k q (RootDatum.rootLattice C) j := by
  have hd : C.d j = C.d i := by
    have := C.symm i j
    rw [h, h'] at this
    exact_mod_cast (by linarith : (C.d j : ℤ) = C.d i)
  rw [braidHomConj_E_of_cartan_eq_neg_one hC hq (Ne.symm hji) h', map_sub, map_smul, map_mul,
    map_mul, braidHomConj_E_self, braidHomConj_E_of_cartan_eq_neg_one hC hq hji h, hd]
  refine braid_three_aux_E (E k q (RootDatum.rootLattice C) i) (F k q (RootDatum.rootLattice C) i)
    (K k q (RootDatum.rootLattice C) (single i 1)) (K k q (RootDatum.rootLattice C) (single i (-1)))
    (E k q (RootDatum.rootLattice C) j) ((q ^ C.d i : kˣ) : k) (((q ^ C.d i)⁻¹ : kˣ) : k)
    ((((q ^ C.d i : kˣ) : k) - ((q ^ C.d i)⁻¹ : kˣ))⁻¹) ?_ (inv_sub_inv_mul_sub hq i)
    (E_mul_F_comm hji).symm ?_ ?_ ?_ ?_ ?_
  · rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  · have h1 := E_mul_F_sub (k := k) (q := q) (R := RootDatum.rootLattice C) i
    have h2 : (RootDatum.rootLattice C).root i = single i 1 := rfl
    rwa [h2, ← single_neg] at h1
  · have h1 := K_single_mul_E (k := k) (q := q) (C := C) i i (-1)
    rw [C.cartan_diag] at h1
    rw [← Units.val_mul]
    exact eq_units_smul_of_eq_units_smul h1 (by simp [zpow_neg, sq])
  · have h1 := K_single_mul_E (k := k) (q := q) (C := C) i j (-1)
    rw [h] at h1
    exact eq_units_smul_of_eq_units_smul h1 (by simp)
  · have h1 := K_single_mul_E (k := k) (q := q) (C := C) i j 1
    rw [h] at h1
    exact eq_units_smul_of_eq_units_smul h1 (by simp)
  · rw [K_mul_K, ← single_add]
    simp

/-- `T'_i T'_j (F_i) = F_j` when `a i j = a j i = -1`. -/
theorem braidHomConj_braidHomConj_F (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    {i j : I} (hji : j ≠ i) (h : C.cartan i j = -1) (h' : C.cartan j i = -1) :
    braidHomConj k q hC hq i (braidHomConj k q hC hq j (F k q (RootDatum.rootLattice C) i)) =
      F k q (RootDatum.rootLattice C) j := by
  have hd : C.d j = C.d i := by
    have := C.symm i j
    rw [h, h'] at this
    exact_mod_cast (by linarith : (C.d j : ℤ) = C.d i)
  rw [braidHomConj_F_of_cartan_eq_neg_one hC hq (Ne.symm hji) h', map_sub, map_smul, map_mul,
    map_mul, braidHomConj_F_self, braidHomConj_F_of_cartan_eq_neg_one hC hq hji h, hd]
  refine braid_three_aux_F (E k q (RootDatum.rootLattice C) i) (F k q (RootDatum.rootLattice C) i)
    (K k q (RootDatum.rootLattice C) (single i 1)) (K k q (RootDatum.rootLattice C) (single i (-1)))
    (F k q (RootDatum.rootLattice C) j) ((q ^ C.d i : kˣ) : k) (((q ^ C.d i)⁻¹ : kˣ) : k)
    ((((q ^ C.d i : kˣ) : k) - ((q ^ C.d i)⁻¹ : kˣ))⁻¹) ?_ (inv_sub_inv_mul_sub hq i)
    (E_mul_F_comm (Ne.symm hji)) ?_ ?_ ?_ ?_ ?_
  · rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  · have h1 := E_mul_F_sub (k := k) (q := q) (R := RootDatum.rootLattice C) i
    have h2 : (RootDatum.rootLattice C).root i = single i 1 := rfl
    rwa [h2, ← single_neg] at h1
  · have h1 := K_single_mul_F (k := k) (q := q) (C := C) i i 1
    rw [C.cartan_diag] at h1
    rw [h1, ← Units.val_mul]
    congr 2
    simp [zpow_neg, sq]
  · have h1 := K_single_mul_F (k := k) (q := q) (C := C) i j 1
    rw [h] at h1
    rw [h1]
    congr 2
    simp
  · have h1 := K_single_mul_F (k := k) (q := q) (C := C) i j (-1)
    rw [h] at h1
    rw [h1]
    congr 2
    simp
  · rw [K_mul_K, ← single_add]
    simp

omit [Fintype I] [DecidableEq I] in
/-- `s_i s_j (n α_i) = n α_j` when `a i j = a j i = -1`. -/
theorem _root_.QuantumGroup.CartanDatum.rootLatticeReflection_rootLatticeReflection_single
    {i j : I} (h : C.cartan i j = -1) (h' : C.cartan j i = -1) (n : ℤ) :
    C.rootLatticeReflection i (C.rootLatticeReflection j (single i n)) = single j n := by
  have h1 : C.rootLatticeReflection j (single i n) = single i n + single j n := by
    rw [C.rootLatticeReflection_single, h', mul_neg, mul_one, single_neg, sub_neg_eq_add]
  rw [h1, map_add, C.rootLatticeReflection_single_self, C.rootLatticeReflection_single, h,
    mul_neg, mul_one, single_neg]
  abel

/-- **The braid relation** `T'_i T'_j T'_i = T'_j T'_i T'_j` for a Cartan datum of rank two with
`a i j = a j i = -1`. -/
theorem braidHomConj_braid_three (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    {i j : I} (hij : i ≠ j) (h : C.cartan i j = -1) (h' : C.cartan j i = -1)
    (hl : ∀ l : I, l = i ∨ l = j) :
    (braidHomConj k q hC hq i).comp
        ((braidHomConj k q hC hq j).comp (braidHomConj k q hC hq i)) =
      (braidHomConj k q hC hq j).comp
        ((braidHomConj k q hC hq i).comp (braidHomConj k q hC hq j)) := by
  have hE := braidHomConj_braidHomConj_E (k := k) hC hq hij.symm h h'
  have hE' := braidHomConj_braidHomConj_E (k := k) hC hq hij h' h
  have hF := braidHomConj_braidHomConj_F (k := k) hC hq hij.symm h h'
  have hF' := braidHomConj_braidHomConj_F (k := k) hC hq hij h' h
  refine hom_ext_rootLattice (fun l => ?_) (fun l => ?_) (fun l => ?_)
  · rcases hl l with rfl | rfl
    · simp only [AlgHom.comp_apply]
      rw [hE, braidHomConj_E_self, braidHomConj_E_self, map_neg, map_neg, map_mul, map_mul,
        braidHomConj_K, braidHomConj_K, hF,
        C.rootLatticeReflection_rootLatticeReflection_single h h']
    · simp only [AlgHom.comp_apply]
      rw [hE', braidHomConj_E_self, braidHomConj_E_self, map_neg, map_neg, map_mul, map_mul,
        braidHomConj_K, braidHomConj_K, hF',
        C.rootLatticeReflection_rootLatticeReflection_single h' h]
  · rcases hl l with rfl | rfl
    · simp only [AlgHom.comp_apply]
      rw [hF, braidHomConj_F_self, braidHomConj_F_self, map_neg, map_neg, map_mul, map_mul,
        braidHomConj_K, braidHomConj_K, hE,
        C.rootLatticeReflection_rootLatticeReflection_single h h']
    · simp only [AlgHom.comp_apply]
      rw [hF', braidHomConj_F_self, braidHomConj_F_self, map_neg, map_neg, map_mul, map_mul,
        braidHomConj_K, braidHomConj_K, hE',
        C.rootLatticeReflection_rootLatticeReflection_single h' h]
  · simp only [AlgHom.comp_apply, braidHomConj_K]
    rw [C.rootLatticeReflection_braid_three hij (by rw [h, h']; norm_num)]

/-- **The braid relation for the substitutions `T'_{i,-1}`.**  For a Cartan datum of rank two
with `a i j = a j i = -1`, the two composites `T'_i T'_j T'_i` and `T'_j T'_i T'_j` of the
substitutions `braidSubstInv` on the free algebra have the same image in `U`. -/
theorem lift_braidSubstInv_braid_three (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    {i j : I} (hij : i ≠ j) (h : C.cartan i j = -1) (h' : C.cartan j i = -1)
    (hl : ∀ l : I, l = i ∨ l = j) (x : FreeAlgebra k (I ⊕ I ⊕ I ⊕ I)) :
    FreeAlgebra.lift k (Sum.elim (E k q (RootDatum.rootLattice C))
        (Sum.elim (F k q (RootDatum.rootLattice C))
          (Sum.elim (fun l => K k q (RootDatum.rootLattice C) (single l 1))
            (fun l => K k q (RootDatum.rootLattice C) (single l (-1))))))
        (braidSubstInv k q hq C i (braidSubstInv k q hq C j (braidSubstInv k q hq C i x))) =
      FreeAlgebra.lift k (Sum.elim (E k q (RootDatum.rootLattice C))
        (Sum.elim (F k q (RootDatum.rootLattice C))
          (Sum.elim (fun l => K k q (RootDatum.rootLattice C) (single l 1))
            (fun l => K k q (RootDatum.rootLattice C) (single l (-1))))))
        (braidSubstInv k q hq C j (braidSubstInv k q hq C i (braidSubstInv k q hq C j x))) := by
  have key : ∀ (l : I) (y : FreeAlgebra k (I ⊕ I ⊕ I ⊕ I)),
      FreeAlgebra.lift k (Sum.elim (E k q (RootDatum.rootLattice C))
        (Sum.elim (F k q (RootDatum.rootLattice C))
          (Sum.elim (fun l => K k q (RootDatum.rootLattice C) (single l 1))
            (fun l => K k q (RootDatum.rootLattice C) (single l (-1))))))
        (braidSubstInv k q hq C l y) =
      braidHomConj k q hC hq l (FreeAlgebra.lift k (Sum.elim (E k q (RootDatum.rootLattice C))
        (Sum.elim (F k q (RootDatum.rootLattice C))
          (Sum.elim (fun l => K k q (RootDatum.rootLattice C) (single l 1))
            (fun l => K k q (RootDatum.rootLattice C) (single l (-1)))))) y) :=
    fun l y => lift_braidSubstInv hC hq l y
  rw [key, key, key, key, key, key]
  exact DFunLike.congr_fun (braidHomConj_braid_three hC hq hij h h' hl) _

/-- **The braid relation in type `A₂`**: the substitutions `T'_{0,-1}` and `T'_{1,-1}` on the
free algebra satisfy `T'_0 T'_1 T'_0 = T'_1 T'_0 T'_1` after evaluation in `U_q(𝔰𝔩₃)`. -/
theorem lift_braidSubstInv_braid_typeA_two (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (x : FreeAlgebra k (Fin 2 ⊕ Fin 2 ⊕ Fin 2 ⊕ Fin 2)) :
    FreeAlgebra.lift k (Sum.elim (E k q (RootDatum.rootLattice (CartanDatum.typeA 2)))
        (Sum.elim (F k q (RootDatum.rootLattice (CartanDatum.typeA 2)))
          (Sum.elim (fun l => K k q (RootDatum.rootLattice (CartanDatum.typeA 2)) (single l 1))
            (fun l => K k q (RootDatum.rootLattice (CartanDatum.typeA 2)) (single l (-1))))))
        (braidSubstInv k q hq (CartanDatum.typeA 2) 0 (braidSubstInv k q hq (CartanDatum.typeA 2) 1
          (braidSubstInv k q hq (CartanDatum.typeA 2) 0 x))) =
      FreeAlgebra.lift k (Sum.elim (E k q (RootDatum.rootLattice (CartanDatum.typeA 2)))
        (Sum.elim (F k q (RootDatum.rootLattice (CartanDatum.typeA 2)))
          (Sum.elim (fun l => K k q (RootDatum.rootLattice (CartanDatum.typeA 2)) (single l 1))
            (fun l => K k q (RootDatum.rootLattice (CartanDatum.typeA 2)) (single l (-1))))))
        (braidSubstInv k q hq (CartanDatum.typeA 2) 1 (braidSubstInv k q hq (CartanDatum.typeA 2) 0
          (braidSubstInv k q hq (CartanDatum.typeA 2) 1 x))) :=
  lift_braidSubstInv_braid_three CartanDatum.typeA2_isFiniteType_and_isIndecomposable.1 hq
    (by decide) (by decide) (by decide) (by decide) x

end Uq

end QuantumGroup
