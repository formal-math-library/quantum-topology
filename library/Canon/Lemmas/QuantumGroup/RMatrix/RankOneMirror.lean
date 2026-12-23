/-
The bar involution and the mirror homomorphism on the R-matrix of the h-adic quantum group along
a one-letter word.
-/
import Canon.Lemmas.QuantumGroup.RMatrix.OppositeForm
import Canon.Lemmas.QuantumGroup.UhMirror
import Canon.Lemmas.QuantumGroup.UhCartanFactor
import Canon.Lemmas.QuantumGroup.UhTensorRep
import Canon.Lemmas.QuantumGroup.RootVectorValues

/-!
# The bar involution and the mirror homomorphism along a one-letter word

Along a one-letter word `[i]` the quasi-R-matrix of `UhB k C t` is
`Θ = exp_{v_i²} (-(v_i - v_i⁻¹) • F_i ⊗̂ E_i)` and its inverse is
`exp_{v_i⁻²} ((v_i - v_i⁻¹) • F_i ⊗̂ E_i)`.  For a parameter `t` that is even in `h`, the bar
involution carries the first exponential to the second, and the mirror homomorphism carries the
R-matrix `D Θ⁻¹` to the inverse of its flip.

## Main results

* `Hadic.mul_qExp_of_mul_eq`: intertwining of two `q`-exponentials.
* `QuantumGroup.UhB.quasiRMatrixOp_singleton`, `QuantumGroup.UhB.inverse_quasiRMatrixOp_singleton`:
  the two exponentials.
* `QuantumGroup.UhB.bar_quasiRMatrixOp_singleton`: `(ι ⊗̂ ι) Θ = Θ⁻¹`.
* `QuantumGroup.UhB.exists_bar_quasiRMatrixOp_singleton`: such `ι`, `ι ⊗̂ ι` exist.
* `QuantumGroup.UhB.mirror_rMatrixOp_singleton`: `(φ ⊗̂ φ) R = (R⁻¹)₂₁`.
-/

open PowerSeries

namespace Hadic

/-- If `u x = y u`, then `u` intertwines the `q`-exponentials of `x` and `y`, at a base whose
`q`-factorials are units, for multiples `x`, `y` of `h`. -/
theorem mul_qExp_of_mul_eq (k : Type*) [CommRing k] {A : Type*} [Ring A] [Algebra k⟦X⟧ A]
    [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A] (p : k⟦X⟧)
    (hp : ∀ m : ℕ, IsUnit (∏ j ∈ Finset.range m, ∑ l ∈ Finset.range (j + 1), p ^ l)) {x y u : A}
    (hx : ∃ z : A, x = (X : k⟦X⟧) • z) (hy : ∃ z : A, y = (X : k⟦X⟧) • z) (h : u * x = y * u) :
    u * qExp k p x = qExp k p y * u := by
  rw [qExp_eq_tsum_smul k p hp, qExp_eq_tsum_smul k p hp]
  have h1 := (hasSum_tsum_smul_pow k (fun m : ℕ =>
    Ring.inverse (∏ j ∈ Finset.range m, ∑ l ∈ Finset.range (j + 1), p ^ l)) hx).map k
    (LinearMap.mulLeft k⟦X⟧ u)
  have h2 := (hasSum_tsum_smul_pow k (fun m : ℕ =>
    Ring.inverse (∏ j ∈ Finset.range m, ∑ l ∈ Finset.range (j + 1), p ^ l)) hy).map k
    (LinearMap.mulRight k⟦X⟧ u)
  simp only [LinearMap.mulLeft_apply, LinearMap.mulRight_apply, mul_smul_comm, smul_mul_assoc,
    (SemiconjBy.pow_right (show SemiconjBy u x y from h) _).eq] at h1 h2
  exact h1.unique k h2

end Hadic

namespace QuantumGroup.UhB

variable {I : Type*} (k : Type*) [CommRing k] [Algebra ℚ k] (C : CartanDatum I) (t : k⟦X⟧)

section Theta

variable [DecidableEq I]

/-- Along a one-letter word `Θ` is `exp_{v²} (-(v - v⁻¹) • F_i ⊗̂ E_i)`, `v = e^{t h d_i}`. -/
theorem quasiRMatrixOp_singleton (i : I) :
    quasiRMatrixOp k C t [i] =
      Hadic.qExp k ((((q k t ^ C.d i) ^ (-2 : ℤ))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)
        (-((((q k t ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) - (((q k t ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) •
          Hadic.tmul k (F k C t i) (E k C t i))) := by
  rw [quasiRMatrixOp_eq_prod]
  simp [List.ofFn_succ, negRootVector, posRootVector, rootVectorE, rootVectorF]

/-- Along a one-letter word `Θ⁻¹` is `exp_{v⁻²} ((v - v⁻¹) • F_i ⊗̂ E_i)`, `v = e^{t h d_i}`. -/
theorem inverse_quasiRMatrixOp_singleton (i : I) :
    Ring.inverse (quasiRMatrixOp k C t [i]) =
      Hadic.qExp k (((q k t ^ C.d i) ^ (-2 : ℤ) : k⟦X⟧ˣ) : k⟦X⟧)
        ((((q k t ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) - (((q k t ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) •
          Hadic.tmul k (F k C t i) (E k C t i)) := by
  rw [inverse_quasiRMatrixOp, completedTensorComm_map_quasi]
  simp [List.ofFn_succ, negRootVector, posRootVector, rootVectorE, rootVectorF]

/-- Along a one-letter word the quasi-R-matrix is invertible. -/
theorem isUnit_quasiRMatrixOp_singleton (i : I) : IsUnit (quasiRMatrixOp k C t [i]) := by
  rw [quasiRMatrixOp_singleton]
  have hP : ∀ m : ℕ, IsUnit (∑ l ∈ Finset.range (m + 1),
      (((q k t ^ C.d i) ^ (-2 : ℤ) : k⟦X⟧ˣ) : k⟦X⟧) ^ l) :=
    isUnit_sum_range_zpow_neg_two k (isUnit_qFactorial_q_pow k t (C.d i))
  have hP' : ∀ m : ℕ, IsUnit (∑ l ∈ Finset.range (m + 1),
      ((((q k t ^ C.d i) ^ (-2 : ℤ))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) ^ l) := fun m => by
    rw [PowerSeries.isUnit_iff_constantCoeff, map_sum]
    simp only [map_pow, ← zpow_neg, ← zpow_natCast _ (C.d i), ← zpow_mul, constantCoeff_q_zpow,
      one_pow]
    rw [Finset.sum_const, Finset.card_range, nsmul_one, ← map_natCast (algebraMap ℚ k)]
    exact (IsUnit.mk0 _ (Nat.cast_ne_zero.2 (Nat.succ_ne_zero m))).map _
  obtain ⟨y, hy⟩ := exists_q_pow_sub_inv_smul_eq k t (C.d i)
    (Hadic.tmul k (F k C t i) (E k C t i))
  have h1 := Hadic.qExp_mul_qExp_inv_neg k _ hP' (x := -((((q k t ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) -
    (((q k t ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) • Hadic.tmul k (F k C t i) (E k C t i)))
    ⟨-y, by rw [hy, smul_neg]⟩
  have h2 := Hadic.qExp_mul_qExp_inv_neg k _ hP ⟨y, hy⟩
  rw [neg_neg, inv_inv] at h1
  exact ⟨⟨_, _, h1, h2⟩, rfl⟩

end Theta

variable {t} in
/-- For a parameter even in `h`, the substitution `h ↦ -h` inverts the powers of `q = e^{t h}`. -/
theorem evalNegHom_q_pow (ht : evalNegHom t = t) (n : ℕ) :
    evalNegHom ((q k t ^ n : k⟦X⟧ˣ) : k⟦X⟧) = (((q k t ^ n)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) := by
  rw [Units.val_pow_eq_pow_val, map_pow, evalNegHom_q ht, ← Units.val_pow_eq_pow_val, inv_pow]

/-- The image of a power of `v = e^{t h n}` under `h ↦ -h`, for `t` even in `h`, is its
inverse. -/
theorem evalNegHom_q_pow_zpow {t : k⟦X⟧} (ht : evalNegHom t = t) (n : ℕ) (m : ℤ) :
    evalNegHom (((q k t ^ n) ^ m : k⟦X⟧ˣ) : k⟦X⟧) = ((((q k t ^ n) ^ m)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) := by
  have h : Units.map (evalNegHom : k⟦X⟧ →+* k⟦X⟧).toMonoidHom (q k t ^ n) = (q k t ^ n)⁻¹ :=
    Units.ext (evalNegHom_q_pow k ht n)
  rw [← inv_zpow, ← h, ← map_zpow]
  rfl

variable {t}
  {f₂ : Hadic.completedTensor k (UhB k C t) (UhB k C t) →+*
    Hadic.completedTensor k (UhB k C t) (UhB k C t)}
  (hf₂ : ∀ (r : k⟦X⟧) (z : Hadic.completedTensor k (UhB k C t) (UhB k C t)),
    f₂ (r • z) = evalNegHom r • f₂ z)
  (ht : evalNegHom t = t)

include hf₂ ht in
/-- A semilinear ring endomorphism of the completed tensor square carries
`exp_{v⁻²} ((v - v⁻¹) • z)` to `exp_{v²} (-(v - v⁻¹) • f₂ z)`, `v = e^{t h n}`. -/
theorem map_qExp_neg_two_of_semilinear (n : ℕ)
    (z : Hadic.completedTensor k (UhB k C t) (UhB k C t)) :
    f₂ (Hadic.qExp k (((q k t ^ n) ^ (-2 : ℤ) : k⟦X⟧ˣ) : k⟦X⟧)
        ((((q k t ^ n : k⟦X⟧ˣ) : k⟦X⟧) - (((q k t ^ n)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) • z)) =
      Hadic.qExp k ((((q k t ^ n) ^ (-2 : ℤ))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)
        (-((((q k t ^ n : k⟦X⟧ˣ) : k⟦X⟧) - (((q k t ^ n)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) • f₂ z)) := by
  have hX : evalNegHom (X : k⟦X⟧) = (-1) * X := by rw [evalNegHom_X, neg_one_mul]
  have hv := evalNegHom_q_pow k ht n
  have hw : evalNegHom (((q k t ^ n)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) = ((q k t ^ n : k⟦X⟧ˣ) : k⟦X⟧) := by
    rw [← hv, evalNegHom_evalNegHom]
  rw [Hadic.map_qExp_of_semilinear evalNegHom hX f₂ hf₂ _ (isUnit_prod_sum_range_q_pow k t _)
    (exists_q_pow_sub_inv_smul_eq k t _ _), hf₂, map_sub, hv, hw, ← neg_smul, neg_sub]
  rw [evalNegHom_q_pow_zpow k ht]

include hf₂ ht in
/-- **Formula (68) of Habiro and Lê along a one-letter word.**  A semilinear ring endomorphism
`f₂` of the completed tensor square that fixes `F_i ⊗̂ E_i`, such as `ι ⊗̂ ι` for the bar
involution `ι`, carries `Θ` to `Θ⁻¹`. -/
theorem bar_quasiRMatrixOp_singleton [DecidableEq I] (i : I)
    (h : f₂ (Hadic.tmul k (F k C t i) (E k C t i)) = Hadic.tmul k (F k C t i) (E k C t i)) :
    f₂ (quasiRMatrixOp k C t [i]) = Ring.inverse (quasiRMatrixOp k C t [i]) := by
  rw [inverse_quasiRMatrixOp_singleton, quasiRMatrixOp_singleton]
  have e := map_qExp_neg_two_of_semilinear k C hf₂ ht (C.d i)
    (Hadic.tmul k (F k C t i) (E k C t i))
  rw [h] at e
  have hX : evalNegHom (X : k⟦X⟧) = (-1) * X := by rw [evalNegHom_X, neg_one_mul]
  have hv := evalNegHom_q_pow k ht (C.d i)
  have hw : evalNegHom (((q k t ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) =
      ((q k t ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) := by
    rw [← hv, evalNegHom_evalNegHom]
  rw [← neg_smul, Hadic.map_qExp_of_semilinear evalNegHom hX f₂ hf₂ _ ?_ ?_, hf₂, h, map_neg,
    map_sub, hv, hw, neg_sub]
  · rw [← zpow_neg, evalNegHom_q_pow_zpow k ht, ← zpow_neg, neg_neg]
  · exact Hadic.isUnit_prod_sum_range_pow
      (by rw [← zpow_neg, ← zpow_natCast _ (C.d _), ← zpow_mul, constantCoeff_q_zpow])
  · obtain ⟨y, hy⟩ := exists_q_pow_sub_inv_smul_eq k t (C.d i)
      (Hadic.tmul k (F k C t i) (E k C t i))
    exact ⟨-y, by rw [neg_smul, hy, smul_neg]⟩

variable [Fintype I] [DecidableEq I]
  {φ : UhB k C t →+* UhB k C t}
  (hE : ∀ i, φ (E k C t i) = -(F k C t i * (K k C t i : UhB k C t)))
  (hF : ∀ i, φ (F k C t i) = -((((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) * E k C t i))
  (hH : ∀ i, φ (H k C t i) = -H k C t i)
  (hT : ∀ a b : UhB k C t, f₂ (Hadic.tmul k a b) = Hadic.tmul k (φ a) (φ b))

include hf₂ ht hH hT in
/-- A semilinear ring endomorphism that sends each `H_i` to `-H_i` carries the diagonal part
`D` to its inverse. -/
theorem mirror_cartan : f₂ (rMatrix.cartan k C t t) = rMatrix.cartan k C t (-t) := by
  have hX : evalNegHom (X : k⟦X⟧) = (-1) * X := by rw [evalNegHom_X, neg_one_mul]
  rw [rMatrix.cartan_eq, rMatrix.cartan_eq,
    Hadic.map_exp_of_semilinear evalNegHom hX f₂ hf₂
      ⟨t • rMatrix.cartanExponent k C t, mul_smul _ _ _⟩, hf₂, map_mul, ht, evalNegHom_X]
  have hκ : f₂ (rMatrix.cartanExponent k C t) = rMatrix.cartanExponent k C t := by
    simp only [rMatrix.cartanExponent, map_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hf₂, evalNegHom_C, hT, hH, hH, Hadic.neg_tmul, Hadic.tmul_neg, neg_neg]
  rw [hκ, neg_mul, mul_neg]

/-- Along a one-letter word the inverse of `R = D Θ⁻¹` is `Θ D⁻¹`. -/
theorem inverse_rMatrixOp_singleton (hC : C.IsFiniteType) (i : I) :
    Ring.inverse (rMatrixOp k C t hC [i]) =
      quasiRMatrixOp k C t [i] * rMatrix.cartan k C t (-t) := by
  obtain ⟨u, hu⟩ := isUnit_quasiRMatrixOp_singleton k C t i
  rw [rMatrixOp, ← hu, Ring.inverse_unit, ← Units.val_mul, Ring.inverse_unit, mul_inv_rev,
    inv_inv, Units.val_mul]
  rfl

/-- `D⁻¹ (K_i⁻¹ E_i ⊗̂ F_i K_i) = (E_i ⊗̂ F_i) D⁻¹`. -/
theorem cartan_neg_mul_tmul_conj (hC : C.IsFiniteType) (i : I) :
    rMatrix.cartan k C t (-t) *
        Hadic.tmul k ((((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) * E k C t i)
          (F k C t i * (K k C t i : UhB k C t)) =
      Hadic.tmul k (E k C t i) (F k C t i) * rMatrix.cartan k C t (-t) := by
  have hdet := hC.isUnit_det_pairing
  have hcomm := cartan_commute_tmul k C t (-t)
    (x := (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t)) (y := (K k C t i : UhB k C t))
    (fun j => (K_commute_H k C t i j).units_inv_left.symm)
    (fun j => (K_commute_H k C t i j).symm)
  have h1 : Hadic.tmul k ((((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) * E k C t i)
      (F k C t i * (K k C t i : UhB k C t)) =
      Hadic.tmul k (E k C t i) 1 * (Hadic.tmul k (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t)
        (K k C t i : UhB k C t) * Hadic.tmul k 1 (F k C t i)) := by
    rw [Hadic.tmul_mul_tmul, Hadic.tmul_mul_tmul, mul_one, one_mul, K_inv_mul_E, K_mul_F,
      Hadic.smul_tmul, Hadic.tmul_smul]
  calc _ = rMatrix.cartan k C t (-t) * (Hadic.tmul k (E k C t i) 1 *
        (Hadic.tmul k (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) (K k C t i : UhB k C t) *
          Hadic.tmul k 1 (F k C t i))) := congrArg _ h1
    _ = Hadic.tmul k (E k C t i) (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) *
        (Hadic.tmul k (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) (K k C t i : UhB k C t) *
          (rMatrix.cartan k C t (-t) * Hadic.tmul k 1 (F k C t i))) := by
      rw [← mul_assoc, cartan_mul_tmul_E_one k t hdet, mul_assoc,
        ← mul_assoc (rMatrix.cartan k C t (-t)), hcomm.eq, mul_assoc]
    _ = _ := by
      rw [cartan_mul_tmul_one_F k t hdet, ← mul_assoc, ← mul_assoc, Hadic.tmul_mul_tmul,
        Hadic.tmul_mul_tmul, mul_assoc, Units.inv_mul, mul_one, one_mul]

include hf₂ ht hE hF hH hT in
/-- **The mirror identity along a one-letter word.**  For the mirror homomorphism `φ`,
`(φ ⊗̂ φ) R = (R⁻¹)₂₁` for the R-matrix `R = D Θ⁻¹` of the word `[i]`. -/
theorem mirror_rMatrixOp_singleton (hC : C.IsFiniteType) (i : I) :
    f₂ (rMatrixOp k C t hC [i]) =
      Hadic.completedTensorComm k (UhB k C t) (UhB k C t)
        (Ring.inverse (rMatrixOp k C t hC [i])) := by
  rw [inverse_rMatrixOp_singleton, map_mul, completedTensorComm_cartan, rMatrixOp,
    inverse_quasiRMatrixOp_singleton, map_mul,
    show ((diagonalPart k C t hC : (Hadic.completedTensor k (UhB k C t) (UhB k C t))ˣ) :
      Hadic.completedTensor k (UhB k C t) (UhB k C t)) = rMatrix.cartan k C t t from rfl,
    mirror_cartan k C hf₂ ht hH hT, map_qExp_neg_two_of_semilinear k C hf₂ ht, hT, hF, hE,
    Hadic.neg_tmul, Hadic.tmul_neg, neg_neg, quasiRMatrixOp_singleton]
  have hneg : ∀ z : Hadic.completedTensor k (UhB k C t) (UhB k C t),
      ∃ y, -((((q k t ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) -
        (((q k t ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) • z) = (X : k⟦X⟧) • y := fun z => by
    obtain ⟨y, hy⟩ := exists_q_pow_sub_inv_smul_eq k t (C.d i) z
    exact ⟨-y, by rw [hy, smul_neg]⟩
  have hp : ∀ m : ℕ, IsUnit (∏ j ∈ Finset.range m, ∑ l ∈ Finset.range (j + 1),
      ((((q k t ^ C.d i) ^ (-2 : ℤ))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) ^ l) :=
    Hadic.isUnit_prod_sum_range_pow
      (by rw [← zpow_neg, ← zpow_natCast _ (C.d _), ← zpow_mul, constantCoeff_q_zpow])
  rw [Hadic.map_qExp k _ _ hp (hneg _), map_neg, map_smul, Hadic.completedTensorComm_tmul]
  refine Hadic.mul_qExp_of_mul_eq k _ hp (hneg _) (hneg _) ?_
  rw [← neg_smul, ← neg_smul, mul_smul_comm, smul_mul_assoc, cartan_neg_mul_tmul_conj k C hC i]

/-- For a parameter even in `h` there are a bar involution `ι` and its completed tensor square
`ι₂`, with `D Θ⁻¹ = D ι₂(Θ)` along every one-letter word. -/
theorem exists_bar_quasiRMatrixOp_singleton (ht : evalNegHom t = t) :
    ∃ (ι : UhB k C t →+* UhB k C t)
      (ι₂ : Hadic.completedTensor k (UhB k C t) (UhB k C t) →+*
        Hadic.completedTensor k (UhB k C t) (UhB k C t)),
      (∀ (r : k⟦X⟧) (u : UhB k C t), ι (r • u) = evalNegHom r • ι u) ∧
      (∀ i, ι (E k C t i) = E k C t i ∧ ι (F k C t i) = F k C t i ∧ ι (H k C t i) = H k C t i) ∧
      (∀ (r : k⟦X⟧) (z : Hadic.completedTensor k (UhB k C t) (UhB k C t)),
        ι₂ (r • z) = evalNegHom r • ι₂ z) ∧
      (∀ a b : UhB k C t, ι₂ (Hadic.tmul k a b) = Hadic.tmul k (ι a) (ι b)) ∧
      ∀ (hC : C.IsFiniteType) (i : I), rMatrixOp k C t hC [i] =
        ((diagonalPart k C t hC : (Hadic.completedTensor k (UhB k C t) (UhB k C t))ˣ) :
          Hadic.completedTensor k (UhB k C t) (UhB k C t)) *
            ι₂ (quasiRMatrixOp k C t [i]) := by
  obtain ⟨ι, hι, hE, hF, hH, -, -⟩ := exists_barHom k C ht
  obtain ⟨ι₂, hι₂, hT⟩ := Hadic.exists_ringHom_completedTensor_of_semilinear evalNegHom
    (-1 : k⟦X⟧ˣ) (by rw [evalNegHom_X, Units.val_neg, Units.val_one, neg_one_mul]) ι hι ι hι
  refine ⟨ι, ι₂, hι, fun i => ⟨hE i, hF i, hH i⟩, hι₂, hT,
    fun hC i => ?_⟩
  rw [bar_quasiRMatrixOp_singleton k C hι₂ ht i (by rw [hT, hE, hF])]
  rfl

end QuantumGroup.UhB
