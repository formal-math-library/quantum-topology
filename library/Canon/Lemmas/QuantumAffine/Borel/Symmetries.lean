import Canon.Lemmas.QuantumAffine.AlgebraRelations
import Canon.Lemmas.QuantumGroup.QuantumAffine.ExpCoeff

/-!
# Symmetries of the relations at central charge one

An algebra map `π` out of the quantum affine algebra with `π c^{1/2} = 1` stays one after the
translation `x^s_{i,r} ↦ x^s_{i,r + s μ_i}`, which fixes the `h_{i,r}` and the `k_i`, and after the
exchange `x^s_{i,r} ↦ x^{-s}_{i,-r}`, `h_{i,r} ↦ -h_{i,-r}`, `k_i ↦ k_i⁻¹` of the two halves.

## Main definitions

* `QuantumGroup.QuantumAffine.shiftHom`: the translate of `π`.
* `QuantumGroup.QuantumAffine.swapHom`: the exchange of the halves of `π`.

## Main statements

* `QuantumGroup.QuantumAffine.shiftHom_phi`, `swapHom_phi`.
-/

namespace QuantumGroup.QuantumAffine

open _root_.QuantumAffine

variable {I : Type} {C : CartanDatum I} {q : ℂˣ} {A : Type*} [Ring A] [Algebra ℂ A]

/-- The negative of a nonzero mode. -/
def negMode (r : {r : ℤ // r ≠ 0}) : {r : ℤ // r ≠ 0} := ⟨-(r : ℤ), neg_ne_zero.2 r.2⟩

variable (π : QuantumAffine C q →ₐ[ℂ] A)

/-- The values of the translate on the generators. -/
noncomputable def shiftGen (μ : I → ℤ) : Gen I → A
  | .inl (s, i, r) => π (x C q s i (r + (s : ℤ) * μ i))
  | .inr (.inl (i, r)) => π (h C q i r)
  | .inr (.inr (.inl (s, i))) => π (k C q s i)
  | .inr (.inr (.inr _)) => 1

/-- The values of the exchange on the generators. -/
noncomputable def swapGen : Gen I → A
  | .inl (s, i, r) => π (x C q (-s) i (-r))
  | .inr (.inl (i, r)) => -π (h C q i (negMode r))
  | .inr (.inr (.inl (s, i))) => π (k C q (-s) i)
  | .inr (.inr (.inr _)) => 1

/-- The translate on a Cartan–Drinfeld element. -/
theorem lift_shiftGen_freePhi (μ : I → ℤ) (s : ℤˣ) (i : I) (n : ℤ) :
    FreeAlgebra.lift ℂ (shiftGen π μ) (freePhi C q s i n) = π (phi C q s i n) := by
  rw [phi, freePhi]
  split_ifs with hn
  · rw [map_mul, map_mul, map_mul, ← AlgHom.comp_apply π (mk C q) (expCoeff _ _), map_expCoeff,
      map_expCoeff]
    congr 1
    · simp [freeK, shiftGen, k]
    · congr 1
      funext m
      split_ifs <;> simp [freeH, shiftGen, h]
  · simp

/-- The exchange on a Cartan–Drinfeld element. -/
theorem lift_swapGen_freePhi (s : ℤˣ) (i : I) (n : ℤ) :
    FreeAlgebra.lift ℂ (swapGen π) (freePhi C q s i n) = π (phi C q (-s) i (-n)) := by
  rw [phi, freePhi, freePhi]
  have hn : (((-s : ℤˣ) : ℤ) * -n) = (s : ℤ) * n := by rw [Units.val_neg, neg_mul_neg]
  rw [hn]
  split_ifs with h0
  · rw [map_mul, map_mul, map_mul, ← AlgHom.comp_apply π (mk C q) (expCoeff _ _), map_expCoeff,
      map_expCoeff]
    congr 1
    · simp [freeK, swapGen, k]
    · congr 1
      funext m
      split_ifs with hm
      · simp
      · simp [freeH, swapGen, h, negMode]
  · simp

/-- The Drinfeld–Serre relations in the algebra. -/
theorem map_freeSerre (s : ℤˣ) {i j : I} (hij : i ≠ j) (r : Fin (C.serreExp i j) → ℤ) (l : ℤ) :
    π (mk C q (freeSerre C q s i j r l)) = 0 := by
  rw [mk_eq_of_rel (C := C) (q := q) (u := freeSerre C q s i j r l) (v := 0)
    (.inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr
      ⟨s, i, j, r, l, hij, rfl, rfl⟩), map_zero, map_zero]

/-- The exchange relation of two currents in the algebra. -/
theorem map_x_exchange (s : ℤˣ) (i j : I) (r l : ℤ) :
    π (x C q s i (r + 1)) * π (x C q s j l) -
        ((qPow C q i ^ ((s : ℤ) * C.cartan i j) : ℂˣ) : ℂ) •
          (π (x C q s j l) * π (x C q s i (r + 1))) =
      ((qPow C q i ^ ((s : ℤ) * C.cartan i j) : ℂˣ) : ℂ) •
          (π (x C q s i r) * π (x C q s j (l + 1))) -
        π (x C q s j (l + 1)) * π (x C q s i r) := by
  have hrel := congrArg π (mk_eq_of_rel (C := C) (q := q)
    (u := freeX s i (r + 1) * freeX s j l -
      ((qPow C q i ^ ((s : ℤ) * C.cartan i j) : ℂˣ) : ℂ) • (freeX s j l * freeX s i (r + 1)))
    (v := _) (.inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl
      ⟨s, i, j, r, l, rfl, rfl⟩))
  simpa only [map_sub, map_mul, map_smul, x] using hrel

/-- Powers of the central element go to `1` under the translate and the exchange. -/
theorem lift_freeCPow (μ : I → ℤ) (n : ℤ) :
    FreeAlgebra.lift ℂ (shiftGen π μ) (freeCPow n) = 1 ∧
      FreeAlgebra.lift ℂ (swapGen π) (freeCPow n) = 1 := by
  unfold freeCPow
  split_ifs <;> simp [freeC, shiftGen, swapGen]

variable {π} (hπ : π (cHalf C q 1) = 1)
include hπ

/-- The modes `h` commute in the algebra. -/
theorem map_h_mul_h (i j : I) (r t : {r : ℤ // r ≠ 0}) :
    π (h C q i r) * π (h C q j t) = π (h C q j t) * π (h C q i r) := by
  have hrel := congrArg π (mk_eq_of_rel (C := C) (q := q)
    (u := freeH i r * freeH j t - freeH j t * freeH i r) (v := _)
    (.inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl ⟨i, j, r, t, rfl, rfl⟩))
  simp only [map_sub, map_mul] at hrel
  refine sub_eq_zero.1 (hrel.trans ?_)
  split_ifs
  · simp only [map_smul, map_sub, show ∀ n, π (mk C q (freeCPow n)) = 1 from map_cHalfPow hπ,
      sub_self, smul_zero]
  · simp

/-- The translate respects the relations. -/
theorem lift_shiftGen_rel (μ : I → ℤ) {a b : FreeAlgebra ℂ (Gen I)} (hab : Rel C q a b) :
    FreeAlgebra.lift ℂ (shiftGen π μ) a = FreeAlgebra.lift ℂ (shiftGen π μ) b := by
  have hC : ∀ n, FreeAlgebra.lift ℂ (shiftGen π μ) (freeCPow n) = 1 :=
    fun n => (lift_freeCPow π μ n).1
  have hX : ∀ s i r, FreeAlgebra.lift ℂ (shiftGen π μ) (freeX s i r) =
      π (x C q s i (r + (s : ℤ) * μ i)) := fun s i r => by simp [freeX, shiftGen]
  have hH : ∀ i r, FreeAlgebra.lift ℂ (shiftGen π μ) (freeH i r) = π (h C q i r) :=
    fun i r => by simp [freeH, shiftGen]
  have hK : ∀ s i, FreeAlgebra.lift ℂ (shiftGen π μ) (freeK s i) = π (k C q s i) :=
    fun s i => by simp [freeK, shiftGen]
  rcases hab with ⟨s, rfl, rfl⟩ | ⟨w, rfl, rfl⟩ | ⟨s, i, rfl, rfl⟩ | ⟨i, j, rfl, rfl⟩ |
    ⟨i, j, r, rfl, rfl⟩ | ⟨s, i, j, r, rfl, rfl⟩ | ⟨i, j, r, t, rfl, rfl⟩ |
    ⟨s, i, j, r, l, rfl, rfl⟩ | ⟨s, i, j, r, l, rfl, rfl⟩ | ⟨i, r, l, rfl, rfl⟩ |
    ⟨i, j, r, l, hij, rfl, rfl⟩ | ⟨s, i, j, r, l, hij, rfl, rfl⟩
  · simp [freeC, shiftGen]
  · simp [freeC, shiftGen]
  · rw [map_mul, hK, hK, map_one, ← map_mul, k_mul_k_neg, map_one]
  · simp only [map_mul, hK]
    rw [← map_mul, k_mul_k_comm, map_mul]
  · simp only [map_mul, hK, hH]
    rw [← map_mul, k_mul_h_comm, map_mul]
  · simp only [map_mul, map_smul, hK, hX]
    rw [← map_mul, k_mul_x, map_smul, map_mul]
  · rw [map_sub, map_mul, map_mul, hH, hH, map_h_mul_h hπ, sub_self]
    split_ifs
    · simp [hC]
    · simp
  · simp only [map_sub, map_mul, map_smul, hH, hX, hC, one_mul, map_h_commutator_x hπ, add_assoc]
  · simp only [map_sub, map_mul, map_smul, hX, add_right_comm _ (1 : ℤ)]
    exact map_x_exchange π s i j _ _
  · simp only [map_sub, map_mul, map_smul, hX, hC, lift_shiftGen_freePhi, one_mul,
      Units.val_one, Units.val_neg, neg_mul]
    rw [map_x_commutator hπ, show r + μ i + (l + -μ i) = r + l by ring]
  · simp only [map_sub, map_mul, hX, map_zero]
    rw [← map_mul, ← map_mul, x_mul_x_of_ne hij, sub_self]
  · have h0 := map_freeSerre π s hij (fun p => r p + (s : ℤ) * μ i) (l + (s : ℤ) * μ j)
    simpa [freeSerre, map_sum, map_list_prod, List.map_take, List.map_drop, List.map_ofFn,
      Function.comp_def, hX, x] using h0

/-- The exchange respects the relations. -/
theorem lift_swapGen_rel {a b : FreeAlgebra ℂ (Gen I)} (hab : Rel C q a b) :
    FreeAlgebra.lift ℂ (swapGen π) a = FreeAlgebra.lift ℂ (swapGen π) b := by
  have hC : ∀ n, FreeAlgebra.lift ℂ (swapGen π) (freeCPow n) = 1 :=
    fun n => (lift_freeCPow π 0 n).2
  have hX : ∀ s i r, FreeAlgebra.lift ℂ (swapGen π) (freeX s i r) = π (x C q (-s) i (-r)) :=
    fun s i r => by simp [freeX, swapGen]
  have hH : ∀ i r, FreeAlgebra.lift ℂ (swapGen π) (freeH i r) = -π (h C q i (negMode r)) :=
    fun i r => by simp [freeH, swapGen]
  have hK : ∀ s i, FreeAlgebra.lift ℂ (swapGen π) (freeK s i) = π (k C q (-s) i) :=
    fun s i => by simp [freeK, swapGen]
  rcases hab with ⟨s, rfl, rfl⟩ | ⟨w, rfl, rfl⟩ | ⟨s, i, rfl, rfl⟩ | ⟨i, j, rfl, rfl⟩ |
    ⟨i, j, r, rfl, rfl⟩ | ⟨s, i, j, r, rfl, rfl⟩ | ⟨i, j, r, t, rfl, rfl⟩ |
    ⟨s, i, j, r, l, rfl, rfl⟩ | ⟨s, i, j, r, l, rfl, rfl⟩ | ⟨i, r, l, rfl, rfl⟩ |
    ⟨i, j, r, l, hij, rfl, rfl⟩ | ⟨s, i, j, r, l, hij, rfl, rfl⟩
  · simp [freeC, swapGen]
  · simp [freeC, swapGen]
  · rw [map_mul, hK, hK, map_one, ← map_mul, k_mul_k_neg, map_one]
  · simp only [map_mul, hK]
    rw [← map_mul, ← map_mul]
    exact congrArg π
      ((commute_k_of_commute (commute_k_of_commute (k_mul_k_comm j i) (-1)).symm (-1)).eq)
  · simp only [map_mul, hK, hH, mul_neg, neg_mul]
    rw [← map_mul, (commute_k_of_commute (k_mul_h_comm i j _) (-1)).eq, map_mul]
  · simp only [map_mul, map_smul, hK, hX]
    have hk : (((kImage π i)⁻¹ : Aˣ) : A) * π (x C q (-s) j (-r)) =
        (((qPow C q i ^ (((-s : ℤˣ) : ℤ) * C.cartan i j))⁻¹ : ℂˣ) : ℂ) •
          (π (x C q (-s) j (-r)) * ((kImage π i)⁻¹ : Aˣ)) :=
      inv_mul_smul (by rw [kImage_val, ← map_mul, k_mul_x, map_smul, map_mul])
    rw [kImage_inv_val] at hk
    simpa [← zpow_neg] using hk
  · rw [map_sub, map_mul, map_mul, hH, hH, neg_mul_neg, neg_mul_neg, map_h_mul_h hπ, sub_self]
    split_ifs
    · simp [hC]
    · simp
  · simp only [map_sub, map_mul, map_smul, hH, hX, hC, one_mul, neg_mul, mul_neg]
    rw [← neg_sub', map_h_commutator_x hπ, ← neg_smul, neg_add]
    congr 1
    simp [negMode, qInt_neg]
  · simp only [map_sub, map_mul, map_smul, hX]
    have h0 := map_x_exchange π (-s) i j (-r - 1) (-l - 1)
    simp only [sub_add_cancel, Units.val_neg, neg_mul, zpow_neg] at h0
    set V := qPow C q i ^ ((s : ℤ) * C.cartan i j)
    have h1 := congrArg ((V : ℂ) • ·) h0
    simp only [smul_sub, smul_smul, Units.mul_inv, one_smul] at h1
    simp only [neg_add, ← sub_eq_add_neg]
    linear_combination (norm := module) -h1
  · simp only [map_sub, map_mul, map_smul, hX, hC, lift_swapGen_freePhi, one_mul, neg_neg]
    rw [← neg_sub (π (x C q 1 i (-l)) * _), map_x_commutator hπ, ← smul_neg, neg_sub]
    simp [add_comm]
  · simp only [map_sub, map_mul, hX, map_zero, neg_neg]
    rw [← map_mul, ← map_mul, x_mul_x_of_ne (Ne.symm hij), sub_self]
  · have h0 := map_freeSerre π (-s) hij (fun p => -r p) (-l)
    simpa [freeSerre, map_sum, map_list_prod, List.map_take, List.map_drop, List.map_ofFn,
      Function.comp_def, hX, x] using h0

/-- The translate of an algebra map by an element of the weight lattice. -/
noncomputable def shiftHom (μ : I → ℤ) : QuantumAffine C q →ₐ[ℂ] A :=
  lift (shiftGen π μ) fun _ _ => lift_shiftGen_rel hπ μ

/-- The exchange of the two halves of an algebra map. -/
noncomputable def swapHom : QuantumAffine C q →ₐ[ℂ] A :=
  lift (swapGen π) fun _ _ => lift_swapGen_rel hπ

/-- The translate fixes the central element. -/
theorem shiftHom_cHalf (μ : I → ℤ) (s : ℤˣ) : shiftHom hπ μ (cHalf C q s) = 1 := by
  simp [shiftHom, cHalf, freeC, shiftGen]

/-- The translate of a current. -/
@[simp]
theorem shiftHom_x (μ : I → ℤ) (s : ℤˣ) (i : I) (r : ℤ) :
    shiftHom hπ μ (x C q s i r) = π (x C q s i (r + (s : ℤ) * μ i)) := by
  simp [shiftHom, x, freeX, shiftGen]

/-- The translate fixes the `k_i`. -/
@[simp]
theorem shiftHom_k (μ : I → ℤ) (s : ℤˣ) (i : I) :
    shiftHom hπ μ (k C q s i) = π (k C q s i) := by
  simp [shiftHom, k, freeK, shiftGen]

/-- The translate fixes the Cartan–Drinfeld elements. -/
theorem shiftHom_phi (μ : I → ℤ) (s : ℤˣ) (i : I) (n : ℤ) :
    shiftHom hπ μ (phi C q s i n) = π (phi C q s i n) := by
  rw [shiftHom, phi, lift_mk, lift_shiftGen_freePhi]
  rfl

/-- The exchange fixes the central element. -/
theorem swapHom_cHalf (s : ℤˣ) : swapHom hπ (cHalf C q s) = 1 := by
  simp [swapHom, cHalf, freeC, swapGen]

/-- The exchange of a current. -/
@[simp]
theorem swapHom_x (s : ℤˣ) (i : I) (r : ℤ) :
    swapHom hπ (x C q s i r) = π (x C q (-s) i (-r)) := by
  simp [swapHom, x, freeX, swapGen]

/-- The exchange inverts the `k_i`. -/
@[simp]
theorem swapHom_k (s : ℤˣ) (i : I) : swapHom hπ (k C q s i) = π (k C q (-s) i) := by
  simp [swapHom, k, freeK, swapGen]

/-- The exchange of the Cartan modes. -/
@[simp]
theorem swapHom_h (i : I) (r : {r : ℤ // r ≠ 0}) :
    swapHom hπ (h C q i r) = -π (h C q i (negMode r)) := by
  simp [swapHom, h, freeH, swapGen]

/-- The exchange of the Cartan–Drinfeld elements. -/
theorem swapHom_phi (s : ℤˣ) (i : I) (n : ℤ) :
    swapHom hπ (phi C q s i n) = π (phi C q (-s) i (-n)) := by
  rw [swapHom, phi, lift_mk, lift_swapGen_freePhi]

end QuantumGroup.QuantumAffine
