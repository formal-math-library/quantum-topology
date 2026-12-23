/-
Lusztig's braid operators on the presented quantum group at parameters that may be roots of
unity.
-/
import Canon.Lemmas.QuantumGroup.DCK.StringSerre
import Canon.Lemmas.QuantumGroup.PBW.Braid
import Canon.Lemmas.QuantumGroup.PBW.Positive

/-!
# Braid operators on the presented algebra at a root of unity

For a Cartan datum and a unit `q` of a field, the values `Uq.braidE`, `Uq.braidF` and
`K_(s_i μ)` of Lusztig's operator `T_i` satisfy all relations of the presented algebra `U_q`,
Serre relations included, as soon as `q_i ≠ q_i⁻¹` and a few quantum factorials at `q_i` do not
vanish (`Uq.isRep_braid_of_qFactorial_ne_zero`).  The parameter may be a root of unity and no
finiteness of type is assumed: the Serre relations of the values are images of those of the
generators under powers of the twisted derivation `y ↦ E_i y - K_i y K_i⁻¹ E_i`.
-/

namespace QuantumGroup

variable {k : Type*} [Field k] {A : Type*} [Ring A] [Algebra k A]

/-- A quantum Serre relation survives rescaling the two elements. -/
theorem qSerre_smul_eq_zero (u : kˣ) (n : ℕ) (a b : k) {x z : A} (h0 : qSerre k u n x z = 0) :
    qSerre k u n (a • x) (b • z) = 0 := by
  rw [qSerre_eq_twAd] at h0 ⊢
  rw [twAd_smul_smul, h0, smul_zero]

/-- The Serre relation of exponent `1` is commutation. -/
theorem qSerre_one_eq_zero (u : kˣ) {x z : A} (h : x * z = z * x) : qSerre k u 1 x z = 0 := by
  simp [qSerre, Finset.sum_range_succ, qBinomial, h]

/-- The string of an element that stops after `r` steps: its normalised top and an element below
the top, a multiple of which is the commutator of the top with `f K`. -/
theorem IsString.exists_isStringTop {v : kˣ} {p' ρ ρ' c : k} {x f K K' z : A} {D : A →ₗ[k] A}
    {σ : A →ₐ[k] A} {r : ℕ} (h : IsString ((v : k) ^ 2) p' ρ ρ' c x f K K' z)
    (hσ : ∀ y, σ y = K * y * K') (hD : ∀ y, D y = x * y - σ y * x)
    (hρ : ρ = ((v⁻¹ : kˣ) : k) ^ r) (hfac : qFactorial v r ≠ 0)
    (hend : qString ρ ((v : k) ^ 2) x z (r + 1) = 0) :
    ∃ Y' : A, IsStringTop v D σ r z ((qFactorial v r)⁻¹ • qString ρ ((v : k) ^ 2) x z r) Y' ∧
      ∃ a : k, (qFactorial v r)⁻¹ • qString ρ ((v : k) ^ 2) x z r * (f * K) =
        ((v⁻¹ : kˣ) : k) ^ r •
          (f * K * ((qFactorial v r)⁻¹ • qString ρ ((v : k) ^ 2) x z r)) + a • Y' := by
  have hr : ρ * (ρ * ((v : k) ^ 2) ^ r) = 1 := by
    rw [hρ, ← pow_mul, two_mul, pow_add]
    have h1 : ((v⁻¹ : kˣ) : k) ^ r * (v : k) ^ r = 1 := by
      rw [← mul_pow, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_pow]
    linear_combination (((v⁻¹ : kˣ) : k) ^ r * (v : k) ^ r + 1) * h1
  refine ⟨_, h.isStringTop hσ hD hρ hfac hend, ?_⟩
  rcases r with _ | m
  · refine ⟨0, ?_⟩
    have hρ1 : ρ = 1 := by rw [hρ, pow_zero]
    have hKz : K * z = z * K := by rw [h.K_z, hρ1, one_smul]
    rw [qString_zero, pow_zero, one_smul, zero_smul, add_zero, smul_mul_assoc, mul_smul_comm,
      ← mul_assoc, h.z_f, mul_assoc, ← hKz, ← mul_assoc]
  · obtain ⟨a, ha⟩ := h.exists_qString_mul_mul_sub _ hr
    rw [Nat.add_sub_cancel, sub_eq_iff_eq_add'] at ha
    refine ⟨(qFactorial v (m + 1))⁻¹ * a * qFactorial v m, ?_⟩
    have h0 : qFactorial v m ≠ 0 := by
      rw [qFactorial_succ] at hfac
      exact left_ne_zero_of_mul hfac
    rw [smul_mul_assoc, ha, if_neg (by omega), mul_smul_comm, hρ]
    simp only [smul_add, smul_smul, Nat.add_sub_cancel]
    rw [mul_comm (qFactorial v (m + 1))⁻¹ (((v⁻¹ : kˣ) : k) ^ (m + 1)),
      mul_assoc _ (qFactorial v m), mul_inv_cancel₀ h0, mul_one]

end QuantumGroup

namespace QuantumGroup

namespace Uq

open Finsupp LinearMap

variable {I : Type*} {k : Type*} [Field k] {q : kˣ} {C : CartanDatum I}

/-- The square of `q_i` as a power in the field. -/
theorem val_zpow_two_eq_sq (v : kˣ) : ((v ^ (2 : ℤ) : kˣ) : k) = (v : k) ^ 2 := by
  rw [← Units.val_pow_eq_pow_val]; rfl

/-- The scalar `q_i ^ (a_ij)` as a power of `q_i⁻¹`. -/
theorem val_zpow_cartan_eq {i j : I} (hij : i ≠ j) :
    (((q ^ C.d i) ^ C.cartan i j : kˣ) : k) =
      (((q ^ C.d i)⁻¹ : kˣ) : k) ^ (-C.cartan i j).toNat := by
  conv_lhs => rw [show C.cartan i j = -(((-C.cartan i j).toNat : ℕ) : ℤ) by
    have := C.cartan_nonpos i j hij
    omega]
  rw [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]

/-- The twists of the Serre relation between `E_j` and `E_i` are the weight of the string of
`E_j` under `E_i`. -/
theorem zpow_one_sub_serreExp {i j : I} (hij : i ≠ j) :
    (q ^ C.d j) ^ (1 - (C.serreExp j i : ℤ)) =
      (q ^ C.d i) ^ (-((-C.cartan i j).toNat : ℤ)) := by
  have h1 := zpow_d_cartan_comm (q := q) (C := C) i j 1
  rw [one_mul, one_mul] at h1
  have h2 : 1 - (C.serreExp j i : ℤ) = C.cartan j i := by
    have := C.cartan_nonpos j i (Ne.symm hij)
    unfold CartanDatum.serreExp
    omega
  rw [h2, h1, Int.toNat_of_nonneg (neg_nonneg.mpr (C.cartan_nonpos i j hij)), neg_neg]

/-- For `a_ij = 0` the Serre exponent of `(j, i)` is `1`, and otherwise the product of it with
`-a_ij` is at least `2`. -/
theorem serreExp_mul_toNat_cases {i j : I} (hij : i ≠ j) :
    ((-C.cartan i j).toNat = 0 ∧ C.serreExp j i = 1) ∨
      2 ≤ C.serreExp j i * (-C.cartan i j).toNat := by
  have hd : (C.d i : ℤ) ≠ 0 := by exact_mod_cast (C.d_pos i).ne'
  have hd' : (C.d j : ℤ) ≠ 0 := by exact_mod_cast (C.d_pos j).ne'
  have hs := C.symm i j
  have h1 := C.cartan_nonpos i j hij
  have h2 := C.cartan_nonpos j i (Ne.symm hij)
  unfold CartanDatum.serreExp
  rcases eq_or_ne (C.cartan i j) 0 with h | h
  · left
    rw [h, mul_zero, eq_comm, mul_eq_zero] at hs
    rw [h, hs.resolve_left hd']
    simp
  · right
    have h3 : C.cartan j i ≠ 0 := by
      intro h0
      rw [h0, mul_zero, mul_eq_zero] at hs
      exact h (hs.resolve_left hd)
    calc 2 = 2 * 1 := rfl
      _ ≤ _ := Nat.mul_le_mul (by omega) (by omega)

section Serre

variable [DecidableEq I]

/-- The twisted derivation of `E_i` and the strings of the other `E_j`. -/
theorem exists_isStringTop_E (i : I)
    (hfac : ∀ j, j ≠ i → qFactorial (q ^ C.d i) (-C.cartan i j).toNat ≠ 0) :
    ∃ (D : Uq k q (RootDatum.rootLattice C) →ₗ[k] Uq k q (RootDatum.rootLattice C))
      (σ : Uq k q (RootDatum.rootLattice C) →ₐ[k] Uq k q (RootDatum.rootLattice C)),
      (∀ y, D y = E k q _ i * y - σ y * E k q _ i) ∧
      ∀ j, j ≠ i → IsTwistedDer (q ^ C.d i) D σ ∧
        ∃ Y', IsStringTop (q ^ C.d i) D σ (-C.cartan i j).toNat (E k q _ j) (braidE k q C i j) Y' ∧
          ∃ a : k, braidE k q C i j * (F k q _ i * K k q _ (single i 1)) =
            (((q ^ C.d i)⁻¹ : kˣ) : k) ^ (-C.cartan i j).toNat •
              (F k q _ i * K k q _ (single i 1) * braidE k q C i j) + a • Y' := by
  refine ⟨LinearMap.mulLeft k (E k q _ i) - (LinearMap.mulRight k (E k q _ i)).comp
      (conjK q (RootDatum.rootLattice C) (single i 1)).toLinearMap,
    conjK q (RootDatum.rootLattice C) (single i 1), fun y => rfl, fun j hj => ?_⟩
  have h := isString_E (k := k) (q := q) (C := C) (Ne.symm hj)
  rw [val_zpow_two_eq_sq] at h
  have hσ : ∀ y, conjK q (RootDatum.rootLattice C) (single i 1) y =
      K k q _ (single i 1) * y * K k q _ (single i (-1)) := fun y => by
    rw [conjK_apply, ← single_neg]
  refine ⟨h.isTwistedDer hσ fun _ => rfl, ?_⟩
  have hend := stringE_succ_eq_zero (k := k) (q := q) (C := C) (Ne.symm hj)
  rw [stringE, val_zpow_two_eq_sq] at hend
  have h1 := h.exists_isStringTop (D := LinearMap.mulLeft k (E k q _ i) -
      (LinearMap.mulRight k (E k q _ i)).comp
        (conjK q (RootDatum.rootLattice C) (single i 1)).toLinearMap) hσ
    (fun _ => rfl) (val_zpow_cartan_eq (Ne.symm hj)) (hfac j hj) hend
  rwa [braidE, if_neg hj, stringE, val_zpow_two_eq_sq]

/-- The twisted derivation of `F_i` and the strings of the other `F_j`; the tops are the values
of `T_i`, up to a sign and a power of `q_i`. -/
theorem exists_isStringTop_F (i : I)
    (hfac : ∀ j, j ≠ i → qFactorial (q ^ C.d i) (-C.cartan i j).toNat ≠ 0) :
    ∃ (D : Uq k q (RootDatum.rootLattice C) →ₗ[k] Uq k q (RootDatum.rootLattice C))
      (σ : Uq k q (RootDatum.rootLattice C) →ₐ[k] Uq k q (RootDatum.rootLattice C)),
      (∀ y, D y = F k q _ i * y - σ y * F k q _ i) ∧
      ∀ j, j ≠ i → IsTwistedDer (q ^ C.d i) D σ ∧
        ∃ Y Y', braidF k q C i j = (-((q ^ C.d i : kˣ) : k)) ^ (-C.cartan i j).toNat • Y ∧
          IsStringTop (q ^ C.d i) D σ (-C.cartan i j).toNat (F k q _ j) Y Y' ∧
          ∃ a : k, Y * (E k q _ i * K k q _ (single i (-1))) =
            (((q ^ C.d i)⁻¹ : kˣ) : k) ^ (-C.cartan i j).toNat •
              (E k q _ i * K k q _ (single i (-1)) * Y) + a • Y' := by
  refine ⟨LinearMap.mulLeft k (F k q _ i) - (LinearMap.mulRight k (F k q _ i)).comp
      (conjK q (RootDatum.rootLattice C) (single i (-1))).toLinearMap,
    conjK q (RootDatum.rootLattice C) (single i (-1)), fun y => rfl, fun j hj => ?_⟩
  have h := isString_F (k := k) (q := q) (C := C) (Ne.symm hj)
  rw [val_zpow_two_eq_sq] at h
  have hσ : ∀ y, conjK q (RootDatum.rootLattice C) (single i (-1)) y =
      K k q _ (single i (-1)) * y * K k q _ (single i 1) := fun y => by
    rw [conjK_apply, ← single_neg, neg_neg]
  refine ⟨h.isTwistedDer hσ fun _ => rfl, ?_⟩
  have hend := stringF_succ_eq_zero (k := k) (q := q) (C := C) (Ne.symm hj)
  rw [stringF, val_zpow_two_eq_sq] at hend
  obtain ⟨Y', h1⟩ := h.exists_isStringTop (D := LinearMap.mulLeft k (F k q _ i) -
      (LinearMap.mulRight k (F k q _ i)).comp
        (conjK q (RootDatum.rootLattice C) (single i (-1))).toLinearMap) hσ
    (fun _ => rfl) (val_zpow_cartan_eq (Ne.symm hj)) (hfac j hj) hend
  refine ⟨_, Y', ?_, h1⟩
  rw [braidF, if_neg hj, stringF, val_zpow_two_eq_sq, smul_smul]

variable (i : I)
  (hv : ((q ^ C.d i : kˣ) : k) - (((q ^ C.d i)⁻¹ : kˣ) : k) ≠ 0)
  (hfac : ∀ j, j ≠ i → qFactorial (q ^ C.d i) (-C.cartan i j).toNat ≠ 0)
  (hne : ∀ j l, j ≠ i → l ≠ i → j ≠ l → qFactorial (q ^ C.d i)
    (C.serreExp j l * (-C.cartan i j).toNat + (-C.cartan i l).toNat) ≠ 0)
  (hself : ∀ j, j ≠ i →
    qFactorial (q ^ C.d i) (C.serreExp j i * (-C.cartan i j).toNat - 2) ≠ 0)

include hv hfac hne hself

/-- The values of `T_i` on the `E_j` satisfy the Serre relations, the parameter being allowed
to be a root of unity. -/
theorem qSerre_braidE_of_qFactorial_ne_zero {j l : I} (hjl : j ≠ l) :
    qSerre k (q ^ C.d j) (C.serreExp j l) (braidE k q C i j) (braidE k q C i l) = 0 := by
  by_cases hj : j = i
  · subst hj
    exact qSerre_braidE_self_left hjl
  obtain ⟨D, σ, hD, hs⟩ := exists_isStringTop_E (k := k) (q := q) (C := C) i hfac
  obtain ⟨hder, Z', hZ, a, ha⟩ := hs j hj
  have h0 := qSerre_E (k := k) (q := q) (R := RootDatum.rootLattice C) hjl
  by_cases hl : l = i
  · subst hl
    have hG : qSerre k (q ^ C.d j) (C.serreExp j l) (braidE k q C l j)
        (F k q _ l * K k q _ (single l 1)) = 0 := by
      rcases serreExp_mul_toNat_cases (C := C) (Ne.symm hj) with ⟨hr, hn⟩ | hn
      · have hZ' := hZ.sub_zero hr
        rw [hr, pow_zero, one_smul, hZ', smul_zero, add_zero] at ha
        rw [hn]
        exact qSerre_one_eq_zero _ ha
      · exact hZ.qSerre_top_lowering_eq_zero hder hD hv (q ^ C.d j)
          (fun h => by rw [h, zero_mul] at hn; omega) hn (zpow_one_sub_serreExp (Ne.symm hj))
          (hself j hj) h0 ha
    have h1 := qSerre_smul_eq_zero (q ^ C.d j) (C.serreExp j l) 1 (-1) hG
    rwa [one_smul, neg_one_smul, show -(F k q _ l * K k q _ (single l 1)) = braidE k q C l l by
      rw [braidE, if_pos rfl]] at h1
  · obtain ⟨-, W', hW, -⟩ := hs l hl
    exact hZ.qSerre_top_eq_zero hder hW (q ^ C.d j) _ (hne j l hj hl hjl) h0

/-- The values of `T_i` on the `F_j` satisfy the Serre relations, the parameter being allowed
to be a root of unity. -/
theorem qSerre_braidF_of_qFactorial_ne_zero {j l : I} (hjl : j ≠ l) :
    qSerre k (q ^ C.d j) (C.serreExp j l) (braidF k q C i j) (braidF k q C i l) = 0 := by
  by_cases hj : j = i
  · subst hj
    exact qSerre_braidF_self_left hjl
  obtain ⟨D, σ, hD, hs⟩ := exists_isStringTop_F (k := k) (q := q) (C := C) i hfac
  obtain ⟨hder, Z, Z', eZ, hZ, a, ha⟩ := hs j hj
  have h0 := qSerre_F (k := k) (q := q) (R := RootDatum.rootLattice C) hjl
  rw [eZ]
  by_cases hl : l = i
  · subst hl
    have hG : qSerre k (q ^ C.d j) (C.serreExp j l) Z
        (E k q _ l * K k q _ (single l (-1))) = 0 := by
      rcases serreExp_mul_toNat_cases (C := C) (Ne.symm hj) with ⟨hr, hn⟩ | hn
      · have hZ' := hZ.sub_zero hr
        rw [hr, pow_zero, one_smul, hZ', smul_zero, add_zero] at ha
        rw [hn]
        exact qSerre_one_eq_zero _ ha
      · exact hZ.qSerre_top_lowering_eq_zero hder hD hv (q ^ C.d j)
          (fun h => by rw [h, zero_mul] at hn; omega) hn (zpow_one_sub_serreExp (Ne.symm hj))
          (hself j hj) h0 ha
    rw [braidF, if_pos rfl, (isString_E (k := k) (q := q) (C := C) (Ne.symm hj)).K'_x, ← neg_smul]
    exact qSerre_smul_eq_zero _ _ _ _ hG
  · obtain ⟨-, W, W', eW, hW, -⟩ := hs l hl
    rw [eW]
    exact qSerre_smul_eq_zero _ _ _ _
      (hZ.qSerre_top_eq_zero hder hW (q ^ C.d j) _ (hne j l hj hl hjl) h0)

open Triangular in
/-- **The values of `T_i` satisfy all relations of the presented algebra `U_q`**, the parameter
being allowed to be a root of unity. -/
theorem isRep_braid_of_qFactorial_ne_zero :
    IsRep (serreDatum k q (RootDatum.rootLattice C)) (braidE k q C i) (braidF k q C i)
      (fun μ => K k q (RootDatum.rootLattice C) (C.rootLatticeReflection i μ)) where
  toIsPreRep := isPreRep_braid_of_qFactorial_ne_zero i hv hfac
  serre_e j l hjl := by
    rw [serreDatum_serre hjl]
    exact qSerre_braidE_of_qFactorial_ne_zero i hv hfac hne hself hjl
  serre_f j l hjl := by
    rw [serreDatum_serre hjl]
    exact qSerre_braidF_of_qFactorial_ne_zero i hv hfac hne hself hjl

end Serre

end Uq

end QuantumGroup
