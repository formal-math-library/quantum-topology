/-
The vector module of quantum affine sl(3).
-/
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.QuantumGroup.QuantumAffine.Trivial

/-!
# The vector module of quantum affine `sl(3)`

With `v = q` and `b i = a v ^ i`, the three by three matrices `x^+_{i,r} = (b i)^r E_{i,i+1}`,
`x^-_{i,r} = (b i)^r E_{i+1,i}`, `k_i = diag v^{e}`, `h_{i,r} = ([r]_v / r) (b i)^r diag (e v^{-e r})`,
where `e` is the weight of a basis vector at the node `i`, and `c^{1/2} = 1` satisfy Drinfeld's
relations for every `a ≠ 0` and every `v` with `v² ≠ 1`.  The weights of the basis vectors,
`(1, 0)`, `(-1, 1)` and `(0, -1)`, are not symmetric under negation.

* `slThreeWeight`, `slThreeRep C q a hv`, `slThreeEnd C q a hv`.
-/

namespace QuantumGroup

namespace QuantumAffine

open Matrix

/-- The weight of the basis vector `p` of the vector module at the node `i`. -/
def slThreeWeight (i : Fin 2) (p : Fin 3) : ℤ :=
  if p = i.castSucc then 1 else if p = i.succ then -1 else 0

variable {q : ℂˣ} (a : ℂˣ)

variable (q) in
/-- The values of the vector module on the generators. -/
noncomputable def slThreeGen : Gen (Fin 2) → Matrix (Fin 3) (Fin 3) ℂ
  | .inl (s, i, r) =>
      Matrix.single (if s = 1 then i.castSucc else i.succ) (if s = 1 then i.succ else i.castSucc)
        (((a * q ^ (i : ℕ)) ^ r : ℂˣ) : ℂ)
  | .inr (.inl (i, r)) =>
      (((r : ℤ) : ℂ)⁻¹ * qInt q r * (((a * q ^ (i : ℕ)) ^ (r : ℤ) : ℂˣ) : ℂ)) •
        Matrix.diagonal fun p =>
          (slThreeWeight i p : ℂ) * ((q ^ (-(slThreeWeight i p * (r : ℤ))) : ℂˣ) : ℂ)
  | .inr (.inr (.inl (s, i))) =>
      Matrix.diagonal fun p => ((q ^ ((s : ℤ) * slThreeWeight i p) : ℂˣ) : ℂ)
  | .inr (.inr (.inr _)) => 1

/-- The powers of the central generator act as `1`. -/
theorem slThree_freeCPow (n : ℤ) : FreeAlgebra.lift ℂ (slThreeGen q a) (freeCPow n) = 1 := by
  unfold freeCPow freeC
  split <;> simp [slThreeGen]

/-- The scalar `q_i` of the datum of type `A_2` is `q`. -/
theorem qPow_typeA_two (i : Fin 2) : qPow (CartanDatum.typeA 2) q i = q := by
  simp [qPow, CartanDatum.typeA, CartanDatum.ofSymm]

variable (hv : (q : ℂ) - (q⁻¹ : ℂˣ) ≠ 0)

/-- A scalar times the identity of weights: `(v - v⁻¹) [r] e v^{-e r} = 1 - v^{-2 e r}`. -/
theorem weight_mul_qInt (i : Fin 2) (p : Fin 3) (r : ℤ) :
    ((q : ℂ) - (q⁻¹ : ℂˣ)) * qInt q r *
        ((slThreeWeight i p : ℂ) * ((q ^ (-(slThreeWeight i p * r)) : ℂˣ) : ℂ)) =
      1 - ((q ^ (-(2 * slThreeWeight i p * r)) : ℂˣ) : ℂ) := by
  rw [sub_inv_mul_qInt]
  have h : slThreeWeight i p = 1 ∨ slThreeWeight i p = -1 ∨ slThreeWeight i p = 0 := by
    unfold slThreeWeight; split_ifs <;> simp
  rcases h with h | h | h <;> rw [h] <;> simp [zpow_neg, zpow_mul']
  all_goals field_simp
  ring

/-- The row of the matrix of `x^s_{i,r}`. -/
def slThreeRow (s : ℤˣ) (i : Fin 2) : Fin 3 := if s = 1 then i.castSucc else i.succ

/-- The column of the matrix of `x^s_{i,r}`. -/
def slThreeCol (s : ℤˣ) (i : Fin 2) : Fin 3 := if s = 1 then i.succ else i.castSucc

/-- The matrix of `x^s_{i,r}` has the weight `±α_i`. -/
theorem weight_row_sub_col (s : ℤˣ) (i j : Fin 2) :
    slThreeWeight i (slThreeRow s j) - slThreeWeight i (slThreeCol s j) =
      (s : ℤ) * (CartanDatum.typeA 2).cartan i j := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> fin_cases i <;> fin_cases j <;> decide

include hv in
/-- The scalar of the relation between `h` and `x`. -/
theorem h_x_scalar (s : ℤˣ) (i j : Fin 2) (r : ℤ) :
    qInt q r * (((slThreeWeight i (slThreeRow s j) : ℂ) *
          ((q ^ (-(slThreeWeight i (slThreeRow s j) * r)) : ℂˣ) : ℂ)) -
        (slThreeWeight i (slThreeCol s j) : ℂ) *
          ((q ^ (-(slThreeWeight i (slThreeCol s j) * r)) : ℂˣ) : ℂ)) *
        (((a * q ^ (i : ℕ)) ^ r : ℂˣ) : ℂ) =
      ((s : ℤ) : ℂ) * qInt q (r * (CartanDatum.typeA 2).cartan i j) *
        (((a * q ^ (j : ℕ)) ^ r : ℂˣ) : ℂ) := by
  apply mul_left_cancel₀ hv
  rw [← mul_assoc, ← mul_assoc, mul_sub, weight_mul_qInt, weight_mul_qInt, ← mul_assoc, ← mul_assoc,
    mul_comm _ ((s : ℤ) : ℂ), mul_assoc ((s : ℤ) : ℂ) (((q : ℂ) - (q⁻¹ : ℂˣ))), sub_inv_mul_qInt]
  have hA : (CartanDatum.typeA 2).cartan = !![2, -1; -1, 2] := by decide
  rw [hA]
  rcases Int.units_eq_one_or s with rfl | rfl <;> fin_cases i <;> fin_cases j <;>
    simp [slThreeWeight, slThreeRow, slThreeCol, mul_zpow, mul_comm r, zpow_mul', zpow_neg] <;>
    field_simp

/-- A diagonal matrix times a matrix unit. -/
theorem diagonal_mul_single' (D : Fin 3 → ℂ) (p t : Fin 3) (c : ℂ) :
    Matrix.diagonal D * Matrix.single p t c = Matrix.single p t (D p * c) := by
  ext x y
  rw [Matrix.diagonal_mul, Matrix.single_apply, Matrix.single_apply]
  split_ifs with h <;> simp [h]

/-- A matrix unit times a diagonal matrix. -/
theorem single_mul_diagonal' (D : Fin 3 → ℂ) (p t : Fin 3) (c : ℂ) :
    Matrix.single p t c * Matrix.diagonal D = Matrix.single p t (c * D t) := by
  ext x y
  rw [Matrix.mul_diagonal, Matrix.single_apply, Matrix.single_apply]
  split_ifs with h <;> simp [h]

/-- The commutator of `x^+_{i,r}` and `x^-_{i,l}`. -/
theorem x_commutator (i : Fin 2) (r l : ℤ) :
    slThreeGen q a (.inl (1, i, r)) * slThreeGen q a (.inl (-1, i, l)) -
        slThreeGen q a (.inl (-1, i, l)) * slThreeGen q a (.inl (1, i, r)) =
      (((a * q ^ (i : ℕ)) ^ (r + l) : ℂˣ) : ℂ) •
        Matrix.diagonal fun p => (slThreeWeight i p : ℂ) := by
  have hne : (-1 : ℤˣ) ≠ 1 := by decide
  rw [_root_.zpow_add, Units.val_mul]
  simp only [slThreeGen, if_true, if_neg hne, Matrix.single_mul_single_same]
  fin_cases i <;> ext p p' <;> fin_cases p <;> fin_cases p' <;>
    simp [slThreeWeight, Matrix.single, mul_comm]

/-- The Cartan–Drinfeld elements act by diagonal matrices. -/
theorem slThree_freePhi (s : ℤˣ) (i : Fin 2) (n : ℤ) :
    FreeAlgebra.lift ℂ (slThreeGen q a) (freePhi (CartanDatum.typeA 2) q s i n) =
      if (s : ℤ) * n < 0 then 0
      else if n = 0 then slThreeGen q a (.inr (.inr (.inl (s, i))))
      else (((s : ℤ) : ℂ) * ((q : ℂ) - (q⁻¹ : ℂˣ)) * (((a * q ^ (i : ℕ)) ^ n : ℂˣ) : ℂ)) •
        Matrix.diagonal fun p => (slThreeWeight i p : ℂ) := by
  rcases lt_or_ge ((s : ℤ) * n) 0 with h | h
  · rw [if_pos h, freePhi, if_neg (not_le.2 h), map_zero]
  rw [if_neg (not_lt.2 h), freePhi, if_pos h, map_mul, map_expCoeff, qPow_typeA_two]
  obtain ⟨N, hN⟩ := Int.eq_ofNat_of_zero_le h
  rw [hN, Int.toNat_natCast]
  have hn : n = (s : ℤ) * N := by
    rcases Int.units_eq_one_or s with rfl | rfl <;> simp at hN ⊢ <;> omega
  set b : ℂˣ := a * q ^ (i : ℕ) with hb
  set f : ℕ → Fin 3 → ℂ := fun m => if m = 0 then 0 else
    (((s : ℤ) : ℂ) * ((q : ℂ) - (q⁻¹ : ℂˣ)) *
      ((((s : ℤ) * m : ℤ) : ℂ)⁻¹ * qInt q ((s : ℤ) * m) * ((b ^ ((s : ℤ) * m) : ℂˣ) : ℂ))) •
      fun p => (slThreeWeight i p : ℂ) *
        ((q ^ (-(slThreeWeight i p * ((s : ℤ) * m))) : ℂˣ) : ℂ) with hf
  have key : (fun m : ℕ => FreeAlgebra.lift ℂ (slThreeGen q a) (if hm : m = 0 then 0 else
      (((s : ℤ) : ℂ) * ((q : ℂ) - (q⁻¹ : ℂˣ))) •
        freeH i ⟨(s : ℤ) * m, mul_ne_zero s.ne_zero (Nat.cast_ne_zero.2 hm)⟩)) =
      fun m => Matrix.diagonalAlgHom ℂ (f m) := by
    funext m
    rcases eq_or_ne m 0 with rfl | hm
    · simp [hf]
    · rw [dif_neg hm]
      simp only [freeH, map_smul, FreeAlgebra.lift_ι_apply, slThreeGen, hf, if_neg hm, smul_smul,
        Matrix.diagonalAlgHom_apply, ← Matrix.diagonal_smul, ← hb]
  rw [key, ← map_expCoeff, Matrix.diagonalAlgHom_apply]
  have value : ∀ p, expCoeff f N p = if N = 0 then 1 else
      (1 - ((q ^ (-(2 * (s : ℤ) * slThreeWeight i p)) : ℂˣ) : ℂ)) *
        ((b ^ (s : ℤ) : ℂˣ) : ℂ) ^ N := by
    intro p
    refine (map_expCoeff (Pi.evalAlgHom ℂ (fun _ : Fin 3 => ℂ) p) f N).trans
      (expCoeff_ratio _ _ _ (fun m hm => ?_) N)
    have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hm
    have hs : ((s : ℤ) : ℂ) * (((s : ℤ) * m : ℤ) : ℂ)⁻¹ = (m : ℂ)⁻¹ := by
      rcases Int.units_eq_one_or s with rfl | rfl <;> push_cast <;> simp [inv_neg]
    have hpow : ∀ (x : ℂˣ) (e : ℤ),
        ((x ^ (e * m) : ℂˣ) : ℂ) = ((x ^ e : ℂˣ) : ℂ) ^ m := fun x e => by
      rw [zpow_mul, zpow_natCast, Units.val_pow_eq_pow_val]
    simp only [Pi.evalAlgHom_apply, hf, if_neg hm, Pi.smul_apply, smul_eq_mul]
    calc _ = ((m : ℂ) * (((s : ℤ) : ℂ) * (((s : ℤ) * m : ℤ) : ℂ)⁻¹)) *
          ((b ^ ((s : ℤ) * m) : ℂˣ) : ℂ) *
          (((q : ℂ) - (q⁻¹ : ℂˣ)) * qInt q ((s : ℤ) * m) * ((slThreeWeight i p : ℂ) *
            ((q ^ (-(slThreeWeight i p * ((s : ℤ) * m))) : ℂˣ) : ℂ))) := by ring
      _ = _ := by
        rw [hs, mul_inv_cancel₀ hm', one_mul, weight_mul_qInt, hpow b,
          show -(2 * slThreeWeight i p * ((s : ℤ) * m)) =
            -(2 * (s : ℤ) * slThreeWeight i p) * m by ring, hpow q]
  simp only [freeK, FreeAlgebra.lift_ι_apply, slThreeGen, Matrix.diagonal_mul_diagonal, value]
  rcases eq_or_ne N 0 with hN0 | hN0
  · subst hN0
    simp [show n = 0 by simp [hn]]
  · have : n ≠ 0 := by rw [hn]; exact mul_ne_zero s.ne_zero (by exact_mod_cast hN0)
    rw [if_neg this, ← Matrix.diagonal_smul]
    congr 1
    funext p
    have ha : ((b ^ n : ℂˣ) : ℂ) = ((b ^ (s : ℤ) : ℂˣ) : ℂ) ^ N := by
      rw [hn, zpow_mul, zpow_natCast, Units.val_pow_eq_pow_val]
    have he : slThreeWeight i p = 1 ∨ slThreeWeight i p = -1 ∨ slThreeWeight i p = 0 := by
      unfold slThreeWeight; split_ifs <;> simp
    rw [if_neg hN0, Pi.smul_apply, smul_eq_mul, ha]
    rcases Int.units_eq_one_or s with rfl | rfl <;> rcases he with he | he | he <;> rw [he] <;>
      simp [zpow_neg] <;> field_simp <;> ring

include hv in
/-- The values of the vector module respect Drinfeld's relations. -/
theorem slThreeGen_rel (u w : FreeAlgebra ℂ (Gen (Fin 2)))
    (h : Rel (CartanDatum.typeA 2) q u w) :
    FreeAlgebra.lift ℂ (slThreeGen q a) u = FreeAlgebra.lift ℂ (slThreeGen q a) w := by
  have hA : (CartanDatum.typeA 2).cartan = !![2, -1; -1, 2] := by decide
  have hne : (-1 : ℤˣ) ≠ 1 := by decide
  rcases h with ⟨s, rfl, rfl⟩ | ⟨g, rfl, rfl⟩ | ⟨s, i, rfl, rfl⟩ | ⟨i, j, rfl, rfl⟩ |
    ⟨i, j, r, rfl, rfl⟩ | ⟨s, i, j, r, rfl, rfl⟩ | ⟨i, j, r, t, rfl, rfl⟩ |
    ⟨s, i, j, r, l, rfl, rfl⟩ | ⟨s, i, j, r, l, rfl, rfl⟩ | ⟨i, r, l, rfl, rfl⟩ |
    ⟨i, j, r, l, hij, rfl, rfl⟩ | ⟨s, i, j, r, l, hij, rfl, rfl⟩
  · simp [freeC, slThreeGen]
  · simp [freeC, slThreeGen]
  · simp only [freeK, map_mul, map_one, FreeAlgebra.lift_ι_apply, slThreeGen,
      Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext p
    rw [← Units.val_mul, ← _root_.zpow_add, Units.val_neg, neg_mul, add_neg_cancel, zpow_zero,
      Units.val_one]
  · simp [freeK, slThreeGen, mul_comm]
  · simp only [freeK, freeH, map_mul, FreeAlgebra.lift_ι_apply, slThreeGen, mul_smul_comm,
      smul_mul_assoc, Matrix.diagonal_mul_diagonal]
    congr 2
    funext p
    exact mul_comm _ _
  · simp only [qPow_typeA_two, freeK, freeX, map_mul, map_smul, FreeAlgebra.lift_ι_apply,
      slThreeGen, ← slThreeRow.eq_def, ← slThreeCol.eq_def, diagonal_mul_single',
      single_mul_diagonal', Matrix.smul_single, smul_eq_mul]
    congr 1
    rw [← weight_row_sub_col s i j, Units.val_one, one_mul, one_mul, _root_.zpow_sub, Units.val_mul,
      Units.val_inv_eq_inv_val]
    field_simp
  · have hz : FreeAlgebra.lift ℂ (slThreeGen q a) (freeH i r * freeH j t - freeH j t * freeH i r) =
        0 := by
      simp [freeH, slThreeGen, Matrix.diagonal_mul_diagonal, smul_smul, mul_comm]
    rw [hz]
    split <;> simp [slThree_freeCPow]
  · simp only [qPow_typeA_two, freeH, freeX, map_sub, map_mul, map_smul, slThree_freeCPow, one_mul,
      FreeAlgebra.lift_ι_apply, slThreeGen, ← slThreeRow.eq_def, ← slThreeCol.eq_def, smul_mul_assoc,
      mul_smul_comm, diagonal_mul_single', single_mul_diagonal', Matrix.smul_single, smul_eq_mul]
    rw [sub_eq_add_neg, Matrix.single_neg, ← Matrix.single_add]
    congr 1
    rw [_root_.zpow_add, Units.val_mul]
    linear_combination (((r : ℤ) : ℂ)⁻¹ * (((a * q ^ (j : ℕ)) ^ l : ℂˣ) : ℂ)) *
      h_x_scalar a hv s i j r
  · simp only [qPow_typeA_two, freeX, map_sub, map_mul, map_smul, FreeAlgebra.lift_ι_apply,
      slThreeGen, ← slThreeRow.eq_def, ← slThreeCol.eq_def, hA]
    rcases Int.units_eq_one_or s with rfl | rfl <;> fin_cases i <;> fin_cases j <;>
      simp [slThreeRow, slThreeCol, hne, Matrix.single_mul_single_of_ne, Matrix.smul_single] <;>
      (congr 1; simp [mul_zpow, zpow_add₀]; field_simp)
  · rw [map_smul, map_sub, map_sub, map_mul, map_mul, map_mul, map_mul, slThree_freeCPow,
      slThree_freeCPow, one_mul, one_mul, slThree_freePhi a, slThree_freePhi a, qPow_typeA_two]
    simp only [freeX, FreeAlgebra.lift_ι_apply, Units.val_one, one_mul, Units.val_neg, neg_mul,
      Int.neg_neg_iff_pos, Int.cast_neg, Int.cast_one, x_commutator]
    rcases lt_trichotomy (r + l) 0 with h0 | h0 | h0
    · rw [if_pos h0, if_neg (by omega : ¬ 0 < r + l), if_neg h0.ne, zero_sub, ← neg_smul,
        neg_neg, smul_smul, inv_mul_cancel_left₀ hv]
    · rw [if_neg (by omega : ¬ r + l < 0), if_pos h0, if_neg (by omega : ¬ 0 < r + l), if_pos h0,
        h0, zpow_zero, Units.val_one, one_smul]
      simp only [slThreeGen, Matrix.diagonal_sub, ← Matrix.diagonal_smul]
      congr 1
      funext p
      have he : slThreeWeight i p = 1 ∨ slThreeWeight i p = -1 ∨ slThreeWeight i p = 0 := by
        unfold slThreeWeight; split_ifs <;> simp
      have hv' : (q : ℂ) - (q : ℂ)⁻¹ ≠ 0 := by simpa using hv
      rcases he with he | he | he <;> simp [he, inv_mul_cancel₀ hv']
      rw [← mul_right_inj' hv', ← mul_assoc, mul_inv_cancel₀ hv']
      ring
    · rw [if_neg (by omega : ¬ r + l < 0), if_neg h0.ne', if_pos h0, sub_zero, smul_smul,
        inv_mul_cancel_left₀ hv]
  · fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | simp [freeX, slThreeGen, hne, Matrix.single_mul_single_of_ne]
  · have hm : ∀ x y z : Gen (Fin 2), (∃ s' i' r', x = .inl (s', i', r') ∧ s' = s) →
        (∃ s' i' r', y = .inl (s', i', r') ∧ s' = s) →
        (∃ s' i' r', z = .inl (s', i', r') ∧ s' = s) →
        slThreeGen q a x * slThreeGen q a y * slThreeGen q a z = 0 := by
      rintro _ _ _ ⟨s₁, i₁, r₁, rfl, rfl⟩ ⟨s₂, i₂, r₂, rfl, rfl⟩ ⟨s₃, i₃, r₃, rfl, rfl⟩
      rcases Int.units_eq_one_or s₃ with rfl | rfl <;> fin_cases i₁ <;> fin_cases i₂ <;>
        fin_cases i₃ <;> simp [slThreeGen, hne]
    have hlen : (CartanDatum.typeA 2).serreExp i j = 2 := by
      rw [CartanDatum.serreExp, hA]
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | rfl
    rw [map_zero]
    generalize r = r'
    revert r'
    rw [hlen]
    intro r'
    simp only [freeSerre, map_sum, List.ofFn_succ, List.ofFn_zero, Finset.sum_range_succ,
      Finset.sum_range_zero, List.take_succ_cons, List.take_zero, List.drop_succ_cons,
      List.drop_zero, List.take_nil, List.drop_nil, List.prod_cons, List.prod_nil, mul_one, one_mul,
      freeX]
    refine Finset.sum_eq_zero fun π _ => ?_
    simp only [map_add, map_smul, map_mul, map_zero, FreeAlgebra.lift_ι_apply]
    simp only [← mul_assoc, hm _ _ _ ⟨s, _, _, rfl, rfl⟩ ⟨s, _, _, rfl, rfl⟩ ⟨s, _, _, rfl, rfl⟩,
      smul_zero, add_zero]

/-- The vector module of quantum affine `sl(3)`, as an algebra map into three by three
matrices. -/
noncomputable def slThreeRep :
    QuantumAffine (CartanDatum.typeA 2) q →ₐ[ℂ] Matrix (Fin 3) (Fin 3) ℂ :=
  lift (slThreeGen q a) (slThreeGen_rel a hv)

/-- The vector module of quantum affine `sl(3)`, on `Fin 3 → ℂ`. -/
noncomputable def slThreeEnd :
    QuantumAffine (CartanDatum.typeA 2) q →ₐ[ℂ] Module.End ℂ (Fin 3 → ℂ) :=
  (Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin 3)).toAlgHom.comp (slThreeRep a hv)

end QuantumAffine

end QuantumGroup
