/-
The lift of the reflection in terms of the spin group.
-/
import Canon.Lemmas.FurtherNotions.Stabilization.CompactTurns
import Canon.Lemmas.SymmetryType.ReflectionLiftExistence
import Canon.Lemmas.SymmetryType.SpinLift
import Mathlib.GroupTheory.NoncommCoprod

/-!
# The lift of the reflection is `[e a₁ a₂ a₃, 1]`

Let `K` be the internal symmetries of a stabilization in dimension `n + k ≥ 3`, the kernel of its
homomorphism to the orthogonal group. The rotations in `H_{n+k}` are the product
`Spin_{n+k} × K / ⟨(-1, k₀)⟩`, by exactly one homomorphism `(z, k) ↦ [z, k]` over the covering that
is the inclusion on `K` (Freed–Hopkins, Theorem 2.7).

The source defines the lift `ĥ` of the reflection `r` in `e` by `ρ̂(ĥ) = (-1, r)` and
`φ(ĥ) = [e a₁ a₂ a₃, 1]` in `H_{n+3}`, for the three further coordinates `a₁, a₂, a₃` (3.25);
`SymmetryType.Stabilization.ReflectionLift.eq_lift_iff` proves that this is the library's lift.
-/

open Matrix CliffordAlgebra

noncomputable section

namespace SymmetryType.Stabilization

variable {m : ℕ}

/-- The coordinate vector of index `m + i`: `e, a₁, a₂, a₃` for `i = 0, 1, 2, 3`. -/
def coordVec (m : ℕ) (i : Fin 4) : Fin (m + 1 + 3) → ℝ :=
  Pi.single (splittingCoord m i) 1

/-- The unit vector along `eᵢ + a eⱼ`, for `a = ±1`. -/
def diagVec (m : ℕ) (i j : Fin 4) (a : ℝ) : Fin (m + 1 + 3) → ℝ :=
  (Real.sqrt 2 / 2) • (coordVec m i + a • coordVec m j)

theorem coordVec_dotProduct (i j : Fin 4) :
    coordVec m i ⬝ᵥ coordVec m j = if i = j then 1 else 0 := by
  simp [coordVec, dotProduct_single, Pi.single_apply, splittingCoord, Fin.ext_iff, eq_comm]

theorem diagVec_dotProduct_coordVec (i j : Fin 4) (a : ℝ) (k : Fin 4) :
    diagVec m i j a ⬝ᵥ coordVec m k =
      Real.sqrt 2 / 2 * ((if i = k then 1 else 0) + a * if j = k then 1 else 0) := by
  simp only [diagVec, smul_dotProduct, add_dotProduct, coordVec_dotProduct, smul_eq_mul]

theorem diagVec_dotProduct_self {i j : Fin 4} (h : i ≠ j) {a : ℝ} (ha : a * a = 1) :
    diagVec m i j a ⬝ᵥ diagVec m i j a = 1 := by
  nth_rewrite 2 [diagVec]
  simp only [dotProduct_smul, dotProduct_add, diagVec_dotProduct_coordVec, if_pos, h, h.symm,
    if_false, smul_eq_mul]
  linear_combination (Real.sqrt 2 * Real.sqrt 2 / 4) * ha +
    (1 / 2 : ℝ) * Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)

/-- The product of two unit vectors, an element of the spin group. -/
def vectorPair {N : ℕ} (v w : Fin N → ℝ) (hv : v ⬝ᵥ v = 1) (hw : w ⬝ᵥ w = 1) : spinOfPinPlus N :=
  ⟨pinVector v hv * pinVector w hw, Units.ext (by
    show involute (ι (sumSquaresForm N) v * ι (sumSquaresForm N) w) = _
    rw [map_mul, involute_ι, involute_ι, neg_mul_neg]
    rfl)⟩

/-- The rotation covered by a product of two unit vectors. -/
theorem pinPlusCover_vectorPair {N : ℕ} (v w : Fin N → ℝ) (hv : v ⬝ᵥ v = 1) (hw : w ⬝ᵥ w = 1)
    (x : Fin N → ℝ) :
    (pinPlusCover N (vectorPair v w hv hw) : Matrix (Fin N) (Fin N) ℝ) *ᵥ x =
      x - (2 * (w ⬝ᵥ x)) • w - (2 * (v ⬝ᵥ (x - (2 * (w ⬝ᵥ x)) • w))) • v := by
  show (pinPlusCover N (pinVector v hv * pinVector w hw) : Matrix (Fin N) (Fin N) ℝ) *ᵥ x = _
  rw [map_mul, Submonoid.coe_mul, ← mulVec_mulVec,
    pinPlusCover_mulVec_of_eq_ι (pinVector w hw) w rfl hw,
    pinPlusCover_mulVec_of_eq_ι (pinVector v hv) v rfl hv]

/-- An entry of the rotation covered by a product of two unit vectors. -/
theorem pinPlusCover_vectorPair_apply {N : ℕ} (v w : Fin N → ℝ) (hv : v ⬝ᵥ v = 1)
    (hw : w ⬝ᵥ w = 1) (i j : Fin N) :
    (pinPlusCover N (vectorPair v w hv hw) : Matrix (Fin N) (Fin N) ℝ) i j =
      (if i = j then 1 else 0) - 2 * w j * w i - 2 * (v j - 2 * w j * (v ⬝ᵥ w)) * v i := by
  have h := congrFun (pinPlusCover_vectorPair v w hv hw (Pi.single j 1)) i
  simp only [mulVec_single_one, col_apply, dotProduct_single, dotProduct_sub, dotProduct_smul,
    Pi.sub_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_one] at h
  exact h

theorem coordVec_apply (k : Fin 4) (l : Fin (m + 1 + 3)) :
    coordVec m k l = if (l : ℕ) = m + k then 1 else 0 := by
  simp [coordVec, Pi.single_apply, splittingCoord, Fin.ext_iff]

theorem diagVec_apply (i j : Fin 4) (a : ℝ) (l : Fin (m + 1 + 3)) :
    diagVec m i j a l = Real.sqrt 2 / 2 *
      ((if (l : ℕ) = m + i then 1 else 0) + a * if (l : ℕ) = m + j then 1 else 0) := by
  simp only [diagVec, Pi.smul_apply, Pi.add_apply, coordVec_apply, smul_eq_mul]

/-- An index is below the four coordinates of the splitting or is one of them. -/
theorem index_cases (l : Fin (m + 1 + 3)) :
    (l : ℕ) < m ∨ ∃ k : Fin 4, l = splittingCoord m k := by
  rcases lt_or_ge (l : ℕ) m with h | h
  · exact Or.inl h
  · exact Or.inr ⟨⟨(l : ℕ) - m, by omega⟩, Fin.ext (by simp [splittingCoord]; omega)⟩

/-- The index `m + a` is the index `m + b` only for `a = b`. -/
theorem splittingCoord_inj (a b : Fin 4) : splittingCoord m a = splittingCoord m b ↔ a = b := by
  simp [splittingCoord, Fin.ext_iff]

theorem val_splittingCoord (a : Fin 4) : (splittingCoord m a : ℕ) = m + a :=
  rfl

theorem swap_splittingCoord (a b l : Fin 4) :
    Equiv.swap (splittingCoord m a) (splittingCoord m b) (splittingCoord m l) =
      splittingCoord m (Equiv.swap a b l) := by
  have hinj : Function.Injective (splittingCoord m) := fun x y h => (splittingCoord_inj x y).1 h
  exact hinj.swap_apply a b l

theorem swap_of_lt {l : Fin (m + 1 + 3)} (hl : (l : ℕ) < m) (a b : Fin 4) :
    Equiv.swap (splittingCoord m a) (splittingCoord m b) l = l :=
  Equiv.swap_apply_of_ne_of_ne (fun h => by rw [h, val_splittingCoord] at hl; omega)
    fun h => by rw [h, val_splittingCoord] at hl; omega

theorem splittingCoord_ne {l : Fin (m + 1 + 3)} (hl : (l : ℕ) < m) (a : Fin 4) :
    splittingCoord m a ≠ l ∧ l ≠ splittingCoord m a ∧ (l : ℕ) ≠ m + a :=
  ⟨fun h => by rw [← h, val_splittingCoord] at hl; omega,
    fun h => by rw [h, val_splittingCoord] at hl; omega, by omega⟩

/-- The product of the unit vectors along `e + a₁` and `e` covers the quarter turn. -/
theorem pinPlusCover_turn (hu : diagVec m 0 1 1 ⬝ᵥ diagVec m 0 1 1 = 1)
    (he : coordVec m 0 ⬝ᵥ coordVec m 0 = 1) :
    (pinPlusCover (m + 1 + 3) (vectorPair _ _ hu he) :
        Matrix (Fin (m + 1 + 3)) (Fin (m + 1 + 3)) ℝ) = quarterTurn m := by
  have hr : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  ext i j
  rw [pinPlusCover_vectorPair_apply, diagVec_dotProduct_coordVec]
  simp only [quarterTurn, signedPerm_apply, diagVec_apply, coordVec_apply]
  rcases index_cases i with hi | ⟨k, rfl⟩ <;> rcases index_cases j with hj | ⟨l, rfl⟩
  · have hi' : (i : ℕ) ≠ m + 1 ∧ (i : ℕ) ≠ m + 2 ∧ (i : ℕ) ≠ m + 3 := by omega
    have hj' : (j : ℕ) ≠ m + 1 ∧ (j : ℕ) ≠ m + 2 ∧ (j : ℕ) ≠ m + 3 := by omega
    simp [hi'.1, hj'.1, swap_of_lt hj, hi.ne, hj.ne]
  · have hi' : (i : ℕ) ≠ m + 1 ∧ (i : ℕ) ≠ m + 2 ∧ (i : ℕ) ≠ m + 3 := by omega
    simp [hi'.1, swap_splittingCoord, hi.ne, fun a : Fin 4 => (splittingCoord_ne hi a).2.1]
  · have hj' : (j : ℕ) ≠ m + 1 ∧ (j : ℕ) ≠ m + 2 ∧ (j : ℕ) ≠ m + 3 := by omega
    simp [hj'.1, swap_of_lt hj, hj.ne, fun a : Fin 4 => (splittingCoord_ne hj a).1]
  · simp only [swap_splittingCoord, splittingCoord_inj, val_splittingCoord, add_right_inj]
    fin_cases k <;> fin_cases l <;> simp [Equiv.swap_apply_def] <;> linarith [hr]

/-- The product of `a₁` and `a₂` covers the half turn. -/
theorem pinPlusCover_flip (h₁ : coordVec m 1 ⬝ᵥ coordVec m 1 = 1)
    (h₂ : coordVec m 2 ⬝ᵥ coordVec m 2 = 1) :
    (pinPlusCover (m + 1 + 3) (vectorPair _ _ h₁ h₂) :
        Matrix (Fin (m + 1 + 3)) (Fin (m + 1 + 3)) ℝ) = halfTurn m := by
  ext i j
  rw [pinPlusCover_vectorPair_apply, coordVec_dotProduct]
  simp only [halfTurn, signedPerm_apply, coordVec_apply, Equiv.Perm.coe_one, id_eq]
  rcases index_cases i with hi | ⟨k, rfl⟩ <;> rcases index_cases j with hj | ⟨l, rfl⟩
  · have hj1 : ¬((j : ℕ) = m + 1 ∨ (j : ℕ) = m + 2) := by omega
    have hi1 : (i : ℕ) ≠ m + 1 ∧ (i : ℕ) ≠ m + 2 := by omega
    simp [hj1, hi1.1, hi1.2]
  · have hi1 : (i : ℕ) ≠ m + 1 ∧ (i : ℕ) ≠ m + 2 := by omega
    simp [hi1.1, hi1.2, fun a : Fin 4 => (splittingCoord_ne hi a).2.1]
  · have hj1 : (j : ℕ) ≠ m + 1 ∧ (j : ℕ) ≠ m + 2 := by omega
    simp [hj1.1, hj1.2, fun a : Fin 4 => (splittingCoord_ne hj a).1]
  · simp only [splittingCoord_inj, val_splittingCoord, add_right_inj]
    fin_cases k <;> fin_cases l <;> simp <;> norm_num

/-- The product of the unit vectors along `e - a₂` and `a₁ - a₃` covers the double transposition. -/
theorem pinPlusCover_swap (hv : diagVec m 0 2 (-1) ⬝ᵥ diagVec m 0 2 (-1) = 1)
    (hw : diagVec m 1 3 (-1) ⬝ᵥ diagVec m 1 3 (-1) = 1) :
    (pinPlusCover (m + 1 + 3) (vectorPair _ _ hv hw) :
        Matrix (Fin (m + 1 + 3)) (Fin (m + 1 + 3)) ℝ) = planeSwap m := by
  have hr : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hvw : diagVec m 0 2 (-1) ⬝ᵥ diagVec m 1 3 (-1) = 0 := by
    nth_rewrite 2 [diagVec]
    simp [dotProduct_smul, dotProduct_add, diagVec_dotProduct_coordVec]
  ext i j
  rw [pinPlusCover_vectorPair_apply, hvw]
  simp only [planeSwap, signedPerm_apply, diagVec_apply, Equiv.Perm.mul_apply, Pi.one_apply]
  rcases index_cases i with hi | ⟨k, rfl⟩ <;> rcases index_cases j with hj | ⟨l, rfl⟩
  · have hi' : (i : ℕ) ≠ m + 1 ∧ (i : ℕ) ≠ m + 2 ∧ (i : ℕ) ≠ m + 3 := by omega
    have hj' : (j : ℕ) ≠ m + 1 ∧ (j : ℕ) ≠ m + 2 ∧ (j : ℕ) ≠ m + 3 := by omega
    simp [hi'.1, hi'.2.1, hi'.2.2, hj'.1, hj'.2.1, hj'.2.2, swap_of_lt hj, hi.ne]
  · have hi' : (i : ℕ) ≠ m + 1 ∧ (i : ℕ) ≠ m + 2 ∧ (i : ℕ) ≠ m + 3 := by omega
    simp [hi'.1, hi'.2.1, hi'.2.2, swap_splittingCoord, hi.ne,
      fun a : Fin 4 => (splittingCoord_ne hi a).2.1]
  · have hj' : (j : ℕ) ≠ m + 1 ∧ (j : ℕ) ≠ m + 2 ∧ (j : ℕ) ≠ m + 3 := by omega
    simp [hj'.1, hj'.2.1, hj'.2.2, swap_of_lt hj, hj.ne,
      fun a : Fin 4 => (splittingCoord_ne hj a).1]
  · simp only [swap_splittingCoord, splittingCoord_inj, val_splittingCoord, add_right_inj]
    fin_cases k <;> fin_cases l <;> simp [Equiv.swap_apply_def] <;> linarith [hr]

/-- `v w v = 2 (v · w) v - w` for a unit vector `v`. -/
theorem ι_sandwich {N : ℕ} (v w : Fin N → ℝ) (hv : v ⬝ᵥ v = 1) :
    ι (sumSquaresForm N) v * ι (sumSquaresForm N) w * ι (sumSquaresForm N) v =
      ι (sumSquaresForm N) ((2 * (v ⬝ᵥ w)) • v - w) := by
  rw [ι_mul_ι_mul_ι, polar_sumSquaresForm, sumSquaresForm_apply, hv, one_smul]

theorem vectorPair_val {N : ℕ} (v w : Fin N → ℝ) (hv : v ⬝ᵥ v = 1) (hw : w ⬝ᵥ w = 1) :
    (((vectorPair v w hv hw : pinPlus N) : (CliffordAlgebra (sumSquaresForm N))ˣ) :
      CliffordAlgebra (sumSquaresForm N)) = ι _ v * ι _ w :=
  rfl

theorem vectorPair_inv_val {N : ℕ} (v w : Fin N → ℝ) (hv : v ⬝ᵥ v = 1) (hw : w ⬝ᵥ w = 1) :
    ((((vectorPair v w hv hw)⁻¹ : spinOfPinPlus N) : pinPlus N) :
      (CliffordAlgebra (sumSquaresForm N))ˣ) =
      ((pinVector w hw : pinPlus N) : (CliffordAlgebra (sumSquaresForm N))ˣ) *
        pinVector v hv := by
  refine (_root_.mul_inv_rev _ _).trans ?_
  rfl

/-- The product of the commutator of the two rotations and of its conjugate is `e a₁ a₂ a₃`. -/
theorem ι_product_eq :
    letI Q := sumSquaresForm (m + 1 + 3)
    letI E : Fin 4 → CliffordAlgebra Q := fun i => ι Q (coordVec m i)
    letI U := ι Q (diagVec m 0 1 1)
    letI V := ι Q (diagVec m 0 2 (-1))
    letI W := ι Q (diagVec m 1 3 (-1))
    U * E 0 * (E 1 * E 2) * (E 0 * U) * (E 2 * E 1) *
        (V * W * (U * E 0 * (E 1 * E 2) * (E 0 * U) * (E 2 * E 1)) * (W * V)) =
      E 0 * E 1 * E 2 * E 3 := by
  have h1 : ∀ i, coordVec m i ⬝ᵥ coordVec m i = 1 := fun i => by simp [coordVec_dotProduct]
  have hu : diagVec m 0 1 1 ⬝ᵥ diagVec m 0 1 1 = 1 :=
    diagVec_dotProduct_self (by decide) (by norm_num)
  have hv : diagVec m 0 2 (-1) ⬝ᵥ diagVec m 0 2 (-1) = 1 :=
    diagVec_dotProduct_self (by decide) (by norm_num)
  have hw : diagVec m 1 3 (-1) ⬝ᵥ diagVec m 1 3 (-1) = 1 :=
    diagVec_dotProduct_self (by decide) (by norm_num)
  have hr : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  simp only
  set E : Fin 4 → CliffordAlgebra (sumSquaresForm (m + 1 + 3)) := fun i => ι _ (coordVec m i)
    with hE
  set U := ι (sumSquaresForm (m + 1 + 3)) (diagVec m 0 1 1) with hU
  set V := ι (sumSquaresForm (m + 1 + 3)) (diagVec m 0 2 (-1)) with hV
  set W := ι (sumSquaresForm (m + 1 + 3)) (diagVec m 1 3 (-1)) with hW
  have sq : ∀ i, E i * E i = 1 := fun i => by
    rw [hE]; simp only; rw [ι_sq_scalar, sumSquaresForm_apply, h1, map_one]
  have sqV : V * V = 1 := by rw [hV, ι_sq_scalar, sumSquaresForm_apply, hv, map_one]
  have sqW : W * W = 1 := by rw [hW, ι_sq_scalar, sumSquaresForm_apply, hw, map_one]
  have hsq : ∀ i, E 0 * E i * E 0 = if i = 0 then E i else -E i := fun i => by
    rw [hE]; simp only
    rw [ι_sandwich _ _ (h1 0), coordVec_dotProduct]
    fin_cases i <;> simp [two_smul]
  have e012 : E 0 * (E 1 * E 2) * E 0 = E 1 * E 2 := by
    calc E 0 * (E 1 * E 2) * E 0 = E 0 * E 1 * (E 0 * E 0) * E 2 * E 0 := by
          rw [sq, mul_one, mul_assoc (E 0) (E 1) (E 2)]
      _ = E 0 * E 1 * E 0 * (E 0 * E 2 * E 0) := by simp only [mul_assoc]
      _ = E 1 * E 2 := by rw [hsq, hsq]; simp
  have e2U2 : E 2 * U * E 2 = -U := by
    rw [hU, hE]; simp only
    rw [ι_sandwich _ _ (h1 2), dotProduct_comm, diagVec_dotProduct_coordVec]
    simp
  have eU1U : U * E 1 * U = E 0 := by
    rw [hU, hE]; simp only
    rw [ι_sandwich _ _ hu, diagVec_dotProduct_coordVec]
    congr 1
    funext l
    simp only [diagVec, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Fin.reduceEq,
      if_false, if_true]
    linear_combination ((coordVec m 0 l + coordVec m 1 l) / 2) * hr
  have hc : U * E 0 * (E 1 * E 2) * (E 0 * U) * (E 2 * E 1) = -(E 0 * E 1) := by
    calc U * E 0 * (E 1 * E 2) * (E 0 * U) * (E 2 * E 1)
        = U * (E 0 * (E 1 * E 2) * E 0) * U * (E 2 * E 1) := by simp only [mul_assoc]
      _ = U * (E 1 * E 2) * U * (E 2 * E 1) := by rw [e012]
      _ = U * E 1 * (E 2 * U * E 2) * E 1 := by simp only [mul_assoc]
      _ = -(U * E 1 * U * E 1) := by rw [e2U2]; simp
      _ = -(E 0 * E 1) := by rw [eU1U]
  have eW0W : W * E 0 * W = -E 0 := by
    rw [hW, hE]; simp only
    rw [ι_sandwich _ _ hw, diagVec_dotProduct_coordVec]
    simp
  have eW1W : W * E 1 * W = -E 3 := by
    rw [hW, hE]; simp only
    rw [ι_sandwich _ _ hw, diagVec_dotProduct_coordVec, ← map_neg]
    congr 1
    funext l
    simp only [diagVec, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul,
      Fin.reduceEq, if_false, if_true]
    linear_combination ((coordVec m 1 l - coordVec m 3 l) / 2) * hr
  have eV0V : V * E 0 * V = -E 2 := by
    rw [hV, hE]; simp only
    rw [ι_sandwich _ _ hv, diagVec_dotProduct_coordVec, ← map_neg]
    congr 1
    funext l
    simp only [diagVec, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul,
      Fin.reduceEq, if_false, if_true]
    linear_combination ((coordVec m 0 l - coordVec m 2 l) / 2) * hr
  have eV3V : V * E 3 * V = -E 3 := by
    rw [hV, hE]; simp only
    rw [ι_sandwich _ _ hv, diagVec_dotProduct_coordVec]
    simp
  have hconj : V * W * (E 0 * E 1) * (W * V) = E 2 * E 3 := by
    calc V * W * (E 0 * E 1) * (W * V) = V * (W * E 0 * (W * W) * E 1 * W) * V := by
          rw [sqW]; simp only [mul_assoc, one_mul]
      _ = V * ((W * E 0 * W) * (W * E 1 * W)) * V := by simp only [mul_assoc]
      _ = V * (E 0 * E 3) * V := by rw [eW0W, eW1W, neg_mul_neg]
      _ = V * E 0 * (V * V) * E 3 * V := by rw [sqV]; simp only [mul_assoc, one_mul]
      _ = (V * E 0 * V) * (V * E 3 * V) := by simp only [mul_assoc]
      _ = E 2 * E 3 := by rw [eV0V, eV3V, neg_mul_neg]
  rw [hc]
  simp only [mul_neg, neg_mul, neg_neg]
  rw [hconj]
  simp only [hE, mul_assoc]

variable {H : Type} [Group H] [TopologicalSpace H] {S : SymmetryType (m + 1) H}
  {T : S.Stabilization}

/-- The homomorphism from `Spin_{n+k} × K` restricts to a homomorphism of the spin group by elements
that commute with the internal symmetries. -/
theorem centralisesKer_spinProduct {k : ℕ}
    {q : spinOfPinPlus (m + 1 + k) × (T.ρ k).ker →* T.group k} (hK : ∀ κ, q (1, κ) = κ)
    (z : spinOfPinPlus (m + 1 + k)) : (T.ρ k).CentralisesKer (q (z, 1)) := fun κ hκ => by
  have h := hK ⟨κ, hκ⟩
  show q (z, 1) * κ = κ * q (z, 1)
  rw [show κ = q (1, ⟨κ, hκ⟩) from h.symm, ← map_mul, ← map_mul, Prod.mk_mul_mk, Prod.mk_mul_mk,
    one_mul, mul_one, one_mul, mul_one]

variable (T) in
/-- **The rotations of a symmetry group are a product of the spin group and the internal part**
(Freed–Hopkins, Theorem 2.7): for `n + k ≥ 3` there is exactly one homomorphism from
`Spin_{n+k} × K` to `H_{n+k}` over the covering of `SO(n + k)` that is the inclusion on the
internal symmetries `K`. -/
theorem existsUnique_spinProduct (k : ℕ) (hk : 3 ≤ m + 1 + k) :
    ∃! q : spinOfPinPlus (m + 1 + k) × (T.ρ k).ker →* T.group k,
      (∀ z κ, T.ρ k (q (z, κ)) = pinPlusCover _ z) ∧ ∀ κ, q (1, κ) = κ := by
  have := T.compactSpace k
  obtain ⟨M, φ, hφ, hφi⟩ := T.exists_orthogonal_faithful k
  obtain ⟨U, hU, -⟩ := FurtherNotions.exists_turnSystem hφ hφi (T.continuous_ρ k) fun A hA => by
    obtain ⟨g, hg⟩ := T.specialOrthogonal_le k A hA
    exact ⟨g, hg⟩
  obtain ⟨s, hs, hc⟩ := U.exists_spinHom hk
  rw [hU] at hs hc
  have hcomm : ∀ z κ, Commute (s z) ((T.ρ k).ker.subtype κ) := fun z κ =>
    hc z κ (MonoidHom.mem_ker.1 κ.2)
  refine ⟨s.noncommCoprod (T.ρ k).ker.subtype hcomm, ⟨fun z κ => ?_, fun κ => ?_⟩, fun q hq => ?_⟩
  · rw [MonoidHom.noncommCoprod_apply, map_mul, hs, Subgroup.coe_subtype,
      MonoidHom.mem_ker.1 κ.2, mul_one]
  · rw [MonoidHom.noncommCoprod_apply, map_one, one_mul, Subgroup.coe_subtype]
  · have h := spinHom_unique hk (s := q.comp (MonoidHom.inl _ _)) (s' := s) (fun z => hq.1 z 1) hs
      (fun z => centralisesKer_spinProduct hq.2 z) fun z κ hκ => hc z κ hκ
    refine MonoidHom.ext fun x => ?_
    rw [MonoidHom.noncommCoprod_apply, ← h, Subgroup.coe_subtype, ← hq.2 x.2]
    show q x = q (x.1, 1) * q (1, x.2)
    rw [← map_mul, Prod.mk_mul_mk, one_mul, mul_one]

/-- So the rotations of `H_{n+k}` are `Spin_{n+k} × K / ⟨(-1, k₀)⟩`, for a central internal symmetry
`k₀` of square one: the homomorphism has this kernel, and its image is the part over
`SO(n + k)`. -/
theorem spinProduct_ker_range {k : ℕ} (hk : 3 ≤ m + 1 + k)
    {q : spinOfPinPlus (m + 1 + k) × (T.ρ k).ker →* T.group k}
    (hq : ∀ z κ, T.ρ k (q (z, κ)) = pinPlusCover _ z) (hK : ∀ κ, q (1, κ) = κ) :
    (∃ k₀ ∈ Subgroup.center (T.ρ k).ker, k₀ ^ 2 = 1 ∧
      ∀ x, q x = 1 ↔ x = 1 ∨ x = (spinNegOne _, k₀)) ∧
      ∀ g, (∃ x, q x = g) ↔ (T.ρ k g : Matrix (Fin (m + 1 + k)) (Fin (m + 1 + k)) ℝ).det = 1 := by
  have hmul : ∀ z κ, q (z, κ) = q (z, 1) * κ := fun z κ => by
    rw [← hK κ, ← map_mul, Prod.mk_mul_mk, mul_one, one_mul]
  have hneg : (spinNegOne (m + 1 + k)) * spinNegOne _ = 1 := Subtype.ext (pinPlus_ext (by
    show (-1 : CliffordAlgebra (sumSquaresForm (m + 1 + k))) * -1 = 1
    rw [neg_mul_neg, one_mul]))
  let k₀ : (T.ρ k).ker := ⟨q (spinNegOne _, 1), MonoidHom.mem_ker.2 ((hq _ 1).trans
    (MonoidHom.mem_ker.1 (pinPlusNegOne (m + 1 + k)).2))⟩
  have hk₀ : k₀ * k₀ = 1 := Subtype.ext (by
    show q (spinNegOne _, 1) * q (spinNegOne _, 1) = 1
    rw [← map_mul, Prod.mk_mul_mk, hneg, one_mul]
    exact map_one q)
  refine ⟨⟨k₀, Subgroup.mem_center_iff.2 fun κ => Subtype.ext
    (centralisesKer_spinProduct hK _ κ (MonoidHom.mem_ker.1 κ.2)).symm, by rw [sq, hk₀],
    fun ⟨z, κ⟩ => ⟨fun h => ?_, ?_⟩⟩, fun g => ⟨?_, fun hg => ?_⟩⟩
  · have hz : pinPlusCover _ (z : pinPlus (m + 1 + k)) = 1 := by rw [← hq z κ, h, map_one]
    rcases (pinTurnSystem _).eq_or_eq_of_π_eq_one hk (mem_turnGroup_of_mem_spin hk z.2) hz
      with e | e
    · obtain rfl : z = 1 := Subtype.ext e
      rw [hK] at h
      exact Or.inl (Prod.ext rfl (Subtype.ext h))
    · obtain rfl : z = spinNegOne _ := Subtype.ext (pinPlus_ext (by
        rw [e, pinValue_fullTurn hk]; rfl))
      rw [hmul] at h
      have h' : k₀ * κ = 1 := Subtype.ext h
      exact Or.inr (Prod.ext rfl ((eq_inv_of_mul_eq_one_right h').trans
        (inv_eq_of_mul_eq_one_right hk₀)))
  · rintro (h | h)
    · rw [h, map_one]
    · rw [h, hmul]
      exact congrArg Subtype.val hk₀
  · rintro ⟨⟨z, κ⟩, rfl⟩
    rw [hq]
    exact (mem_spinOfPinPlus_iff_det _).1 z.2
  · obtain ⟨z, -, hz⟩ := (pinTurnSystem _).exists_π_eq hk hg
    have hz' : pinPlusCover _ z = T.ρ k g := hz
    let z' : spinOfPinPlus (m + 1 + k) := ⟨z, (mem_spinOfPinPlus_iff_det z).2 (by rw [hz', hg])⟩
    exact ⟨(z', ⟨(q (z', 1))⁻¹ * g, MonoidHom.mem_ker.2 (by
      rw [map_mul, map_inv, hq, hz', inv_mul_cancel])⟩), by rw [hmul, mul_inv_cancel_left]⟩

/-- **The lift of the reflection is the element of (3.25)**: it is the only `x` in `Ĥ_n` with
`ρ̂(x) = (-1, r)` and `φ(x) = [e a₁ a₂ a₃, 1]` in `H_{n+3}`, for the homomorphism `(z, κ) ↦ [z, κ]`
from `Spin_{n+3} × K` of `existsUnique_spinProduct`. -/
theorem ReflectionLift.eq_lift_iff (L : T.ReflectionLift)
    {q : spinOfPinPlus (m + 1 + 3) × (T.ρ 3).ker →* T.group 3}
    (hq : ∀ z κ, T.ρ 3 (q (z, κ)) = pinPlusCover _ z) (hK : ∀ κ, q (1, κ) = κ)
    {ξ : spinOfPinPlus (m + 1 + 3)} (hξ : pinValue (ξ : pinPlus (m + 1 + 3)) =
      ι _ (coordVec m 0) * ι _ (coordVec m 1) * ι _ (coordVec m 2) * ι _ (coordVec m 3))
    (x : T.extendedGroup 0) :
    x = L.lift ↔
      T.extendedHom 0 x = (-1, lastReflection (m + 1)) ∧ T.extendedFst 0 x = q (ξ, 1) := by
  have h1 : ∀ i, coordVec m i ⬝ᵥ coordVec m i = 1 := fun i => by simp [coordVec_dotProduct]
  have hu : diagVec m 0 1 1 ⬝ᵥ diagVec m 0 1 1 = 1 :=
    diagVec_dotProduct_self (by decide) (by norm_num)
  have hv : diagVec m 0 2 (-1) ⬝ᵥ diagVec m 0 2 (-1) = 1 :=
    diagVec_dotProduct_self (by decide) (by norm_num)
  have hw : diagVec m 1 3 (-1) ⬝ᵥ diagVec m 1 3 (-1) = 1 :=
    diagVec_dotProduct_self (by decide) (by norm_num)
  let s : spinOfPinPlus (m + 1 + 3) →* T.group 3 := q.comp (MonoidHom.inl _ _)
  let x₀ := vectorPair (diagVec m 0 1 1) (coordVec m 0) hu (h1 0)
  let y₀ := vectorPair (coordVec m 1) (coordVec m 2) (h1 1) (h1 2)
  let p₀ := vectorPair (diagVec m 0 2 (-1)) (diagVec m 1 3 (-1)) hv hw
  have hx : (T.ρ 3 (s x₀) : Matrix (Fin (m + 1 + 3)) (Fin (m + 1 + 3)) ℝ) = quarterTurn m := by
    rw [show T.ρ 3 (s x₀) = _ from hq x₀ 1]; exact pinPlusCover_turn hu (h1 0)
  have hy : (T.ρ 3 (s y₀) : Matrix (Fin (m + 1 + 3)) (Fin (m + 1 + 3)) ℝ) = halfTurn m := by
    rw [show T.ρ 3 (s y₀) = _ from hq y₀ 1]; exact pinPlusCover_flip (h1 1) (h1 2)
  have hp : (T.ρ 3 (s p₀) : Matrix (Fin (m + 1 + 3)) (Fin (m + 1 + 3)) ℝ) = planeSwap m := by
    rw [show T.ρ 3 (s p₀) = _ from hq p₀ 1]; exact pinPlusCover_swap hv hw
  have hc := centralisesKer_spinProduct (T := T) hK
  have hξ' : ξ = x₀ * y₀ * x₀⁻¹ * y₀⁻¹ * (p₀ * (x₀ * y₀ * x₀⁻¹ * y₀⁻¹) * p₀⁻¹) := by
    refine Subtype.ext (pinPlus_ext (hξ.trans (Eq.trans (ι_product_eq (m := m)).symm ?_)))
    simp only [x₀, y₀, p₀, pinValue, Subgroup.coe_mul, Units.val_mul, vectorPair_val,
      vectorPair_inv_val]
    rfl
  have key : T.extendedFst 0 L.lift = q (ξ, 1) := by
    rw [Subsingleton.elim L (ReflectionLift.ofLifts (s x₀) (s y₀) (s p₀) hx hy hp (hc _) (hc _)
      (hc _)), show q (ξ, 1) = s ξ from rfl, hξ']
    simp only [map_mul, map_inv]
    rfl
  refine ⟨?_, fun h => T.extendedFst_injective 0 (h.2.trans key.symm)⟩
  rintro rfl
  exact ⟨L.extendedHom_lift, key⟩

end SymmetryType.Stabilization

end
