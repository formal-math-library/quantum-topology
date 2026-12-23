/-
The fold over the oriented black strands: the recursion on the rightmost strand and first values.
-/
import Canon.Lemmas.QuantumGroup.StandardVector
import Canon.Lemmas.QuantumGroup.TensorRaiseFormula

/-!
# The fold over oriented black strands

`QuantumGroup.IntegrableModule.RootForm.orientedFold C lam n i κ up` applies to the tensor product
of the highest weight vectors, for the black strands `a = 0, …, n - 1` in turn, the operator
`E_{i a}` or `F_{i a}` on the factors `m` with `κ m ≤ a`.  This file adds to its recursion the
step of a rightmost black strand in terms of the operators of the whole tensor product, the
vanishing when the first black strand has no red strand on its left, and the values for one and
two black strands.
-/

open scoped TensorProduct

namespace QuantumGroup

namespace IntegrableModule.RootForm

variable {I : Type*} (C : CartanDatum I)

section General

variable {l : ℕ} (lam : Fin l → I → ℕ)

/-- The fold over black strands with signed labels `(ε, j)`, where the strand applies `E_j` if
`ε = 1` and `F_j` otherwise, is the fold over the strands with the labels `j`, oriented upwards
if `ε = 1`. -/
theorem foldl_signed_eq_orientedFold (n : ℕ) (i : Fin n → ℤˣ × I) (κ : Fin l → ℕ) :
    Fin.foldl n
        (fun x a => (if (i a).1 = 1 then raiseGen C lam else lowerGen C lam)
          (Finset.card {m : Fin l | κ m ≤ a.val}) (i a).2 x)
        (PiTensorProduct.tprod (RatFunc ℚ) fun m => vector C (lam m)) =
      orientedFold C lam n (fun a => (i a).2) κ fun a => decide ((i a).1 = 1) := by
  unfold orientedFold
  congr 1
  funext x a
  by_cases h : (i a).1 = 1
  · rw [if_pos h, if_pos (decide_eq_true h)]
  · rw [if_neg h, if_neg fun h' => h (of_decide_eq_true h')]

/-- If every red strand has at most `n` black strands on its left, the last of `n + 1` black
strands acts on the whole tensor product: by `E_j` if it is oriented upwards, by `F_j`
otherwise. -/
theorem orientedFold_succ_of_le (n : ℕ) (i : Fin (n + 1) → I) (κ : Fin l → ℕ)
    (up : Fin (n + 1) → Bool) (h : ∀ m, κ m ≤ n) :
    orientedFold C lam (n + 1) i κ up =
      (if up (Fin.last n) then Carrier.piTensorE C lam (i (Fin.last n))
        else Carrier.piTensorF C lam (i (Fin.last n)))
        (orientedFold C lam n (fun a => i a.castSucc) κ fun a => up a.castSucc) := by
  have h1 : Finset.card {m : Fin l | κ m ≤ n} = l := by
    rw [Finset.filter_true_of_mem fun m _ => h m, Finset.card_univ, Fintype.card_fin]
  rw [orientedFold_succ, h1]
  by_cases hu : up (Fin.last n) = true
  · rw [if_pos hu, if_pos hu, raiseGen_eq_piTensorE C lam le_rfl]
  · rw [if_neg hu, if_neg hu, lowerGen_eq_piTensorF C lam le_rfl]

/-- If every red strand has a black strand on its left, the first black strand acts on no
factor and the fold is zero. -/
theorem orientedFold_eq_zero_of_pos (n : ℕ) (i : Fin (n + 1) → I) (κ : Fin l → ℕ)
    (up : Fin (n + 1) → Bool) (h : ∀ m, 0 < κ m) : orientedFold C lam (n + 1) i κ up = 0 := by
  induction n with
  | zero =>
    have h1 : Finset.card {m : Fin l | κ m ≤ 0} = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro m _
      exact not_le.mpr (h m)
    rw [orientedFold_succ, h1]
    by_cases hu : up (Fin.last 0) = true
    · rw [if_pos hu, raiseGen_zero, LinearMap.zero_apply]
    · rw [if_neg hu, lowerGen_zero, LinearMap.zero_apply]
  | succ n ih =>
    rw [orientedFold_succ, ih (fun a => i a.castSucc) (fun a => up a.castSucc)]
    split_ifs <;> exact map_zero _

/-- If the first step of a fold acts on no factor, the fold is zero. -/
theorem foldl_succ_eq_zero (n : ℕ) (p : Fin (n + 1) → Prop) [DecidablePred p]
    (r : Fin (n + 1) → ℕ) (i : Fin (n + 1) → I) (hr : r 0 = 0) :
    Fin.foldl (n + 1)
        (fun x a => (if p a then raiseGen C lam else lowerGen C lam) (r a) (i a) x)
        (PiTensorProduct.tprod (RatFunc ℚ) fun m => vector C (lam m)) = 0 := by
  induction n with
  | zero =>
    have h0 : Fin.last 0 = (0 : Fin 1) := rfl
    rw [Fin.foldl_succ_last, Fin.foldl_zero, h0, hr]
    by_cases hp : p 0
    · rw [if_pos hp, raiseGen_zero, LinearMap.zero_apply]
    · rw [if_neg hp, lowerGen_zero, LinearMap.zero_apply]
  | succ n ih =>
    rw [Fin.foldl_succ_last]
    have h := ih (fun a => p a.castSucc) (fun a => r a.castSucc) (fun a => i a.castSucc) hr
    rw [h]
    split_ifs <;> exact map_zero _

/-- One black strand: `E_j` or `F_j` on the factors of the red strands on its left, applied to
the tensor product of the highest weight vectors. -/
theorem orientedFold_one (i : Fin 1 → I) (κ : Fin l → ℕ) (up : Fin 1 → Bool) :
    orientedFold C lam 1 i κ up =
      (if up 0 then raiseGen C lam else lowerGen C lam) (Finset.card {m : Fin l | κ m ≤ 0}) (i 0)
        (PiTensorProduct.tprod (RatFunc ℚ) fun m => vector C (lam m)) := by
  rw [orientedFold_succ, orientedFold_zero]
  rfl

/-- Two black strands with the same label `j` on the right of all red strands, the first
oriented downwards and the second upwards: the fold is
`E_j F_j (v ⊗ ⋯ ⊗ v) = [⟨h_j, λ₁ + ⋯ + λ_ℓ⟩]_{q_j} • v ⊗ ⋯ ⊗ v`. -/
theorem orientedFold_two_down_up (i : Fin 2 → I) (κ : Fin l → ℕ) (up : Fin 2 → Bool) (j : I)
    (hκ : ∀ m, κ m = 0) (hi0 : i 0 = j) (hi1 : i 1 = j) (h0 : up 0 = false) (h1 : up 1 = true) :
    orientedFold C lam 2 i κ up =
      (((RatFunc.X : RatFunc ℚ) ^ C.d j - ((RatFunc.X : RatFunc ℚ) ^ C.d j)⁻¹)⁻¹ *
        ((RatFunc.X : RatFunc ℚ) ^ (C.d j * ∑ m, lam m j) -
          ((RatFunc.X : RatFunc ℚ) ^ (C.d j * ∑ m, lam m j))⁻¹)) •
        PiTensorProduct.tprod (RatFunc ℚ) fun m => vector C (lam m) := by
  have hl1 : up (Fin.last 1) = true := h1
  have hl0 : up (Fin.castSucc (Fin.last 0)) = false := h0
  have hi1' : i (Fin.last 1) = j := hi1
  have hi0' : i (Fin.castSucc (Fin.last 0)) = j := hi0
  rw [orientedFold_succ_of_le C lam 1 i κ up fun m => (hκ m).le.trans (Nat.zero_le 1),
    orientedFold_succ_of_le C lam 0 _ κ _ fun m => (hκ m).le, orientedFold_zero, if_pos hl1,
    if_neg (by rw [hl0]; exact Bool.false_ne_true), hi1', hi0',
    piTensorE_piTensorF_tprod_vector]

end General

section Small

/-- Without strands the tensor product is `ℚ(q)` and the fold is `1`. -/
theorem isEmptyEquiv_orientedFold (lam : Fin 0 → I → ℕ) (i : Fin 0 → I) (κ : Fin 0 → ℕ)
    (up : Fin 0 → Bool) :
    PiTensorProduct.isEmptyEquiv (Fin 0) (orientedFold C lam 0 i κ up) = 1 := by
  rw [orientedFold_zero, PiTensorProduct.isEmptyEquiv_apply_tprod]

/-- For one factor of weight `λ` with `⟨h_j, λ⟩ ≥ 1`, the generator `F_j` on this factor does
not kill the highest weight vector. -/
theorem lowerGen_tprod_vector_ne_zero (lam : Fin 1 → I → ℕ) (j : I) (hj : 1 ≤ lam 0 j) {r : ℕ}
    (hr : 1 ≤ r) :
    lowerGen C lam r j (PiTensorProduct.tprod (RatFunc ℚ) fun m => vector C (lam m)) ≠ 0 := by
  intro h
  rw [lowerGen_eq_piTensorF C lam hr] at h
  have h1 := subsingletonEquiv_piTensorF C lam j
    (PiTensorProduct.tprod (RatFunc ℚ) fun m => vector C (lam m))
  rw [h, map_zero, PiTensorProduct.subsingletonEquiv_apply_tprod] at h1
  exact theta_smul_vector_ne_zero C (lam 0) hj h1.symm

/-- One red strand of weight `λ` with `⟨h_j, λ⟩ ≥ 1` and on its right one black strand with
label `j` oriented downwards: the fold `F_j v` is not zero. -/
theorem orientedFold_one_ne_zero (lam : Fin 1 → I → ℕ) (i : Fin 1 → I) (κ : Fin 1 → ℕ)
    (up : Fin 1 → Bool) (hj : 1 ≤ lam 0 (i 0)) (h0 : κ 0 = 0) (hup : up 0 = false) :
    orientedFold C lam 1 i κ up ≠ 0 := by
  have hc : Finset.card {m : Fin 1 | κ m ≤ 0} = 1 := by
    rw [Finset.card_filter, Fin.sum_univ_one, h0]
    rfl
  rw [orientedFold_one, hc, if_neg (by rw [hup]; exact Bool.false_ne_true)]
  exact lowerGen_tprod_vector_ne_zero C lam (i 0) hj le_rfl

/-- One factor of weight `λ` with `⟨h_j, λ⟩ ≥ 1` and one step that applies `F_j` to it: the
result `F_j v` is not zero. -/
theorem foldl_one_ne_zero (lam : Fin 1 → I → ℕ) (p : Fin 1 → Prop) [DecidablePred p]
    (r : Fin 1 → ℕ) (i : Fin 1 → I) (hp : ¬p 0) (hr : 1 ≤ r 0) (hj : 1 ≤ lam 0 (i 0)) :
    Fin.foldl 1 (fun x a => (if p a then raiseGen C lam else lowerGen C lam) (r a) (i a) x)
        (PiTensorProduct.tprod (RatFunc ℚ) fun m => vector C (lam m)) ≠ 0 := by
  rw [Fin.foldl_succ_last, Fin.foldl_zero]
  have h0 : Fin.last 0 = (0 : Fin 1) := rfl
  rw [h0, if_neg hp]
  exact lowerGen_tprod_vector_ne_zero C lam (i 0) hj hr

/-- Two red strands and between them one black strand with label `j` oriented downwards: the
fold is `F_j v ⊗ v'`. -/
theorem orientedFold_one_between (lam : Fin 2 → I → ℕ) (i : Fin 1 → I) (κ : Fin 2 → ℕ)
    (up : Fin 1 → Bool) (h0 : κ 0 = 0) (h1 : 0 < κ 1) (hup : up 0 = false) :
    orientedFold C lam 1 i κ up =
      PiTensorProduct.tprod (RatFunc ℚ) (Function.update (fun m => vector C (lam m)) 0
        (opF C (lam 0) (i 0) (vector C (lam 0)))) := by
  have hc : Finset.card {m : Fin 2 | κ m ≤ 0} = 1 := by
    rw [Finset.card_filter, Fin.sum_univ_two, h0, if_pos le_rfl, if_neg (not_le.mpr h1)]
  rw [orientedFold_one, hc, if_neg (by rw [hup]; exact Bool.false_ne_true), lowerGen_tprod,
    Finset.sum_filter, Fin.sum_univ_two]
  simp only [Fin.val_zero, Nat.lt_one_iff, if_true, Fin.val_one, one_ne_zero, if_false, add_zero]
  congr 1
  funext m'
  fin_cases m'
  · simp
  · simp

/-- Two red strands and on their right one black strand with label `j` oriented downwards: the
fold is `F_j (v ⊗ v') = q_j ^ (-⟨h_j, λ₂⟩) • F_j v ⊗ v' + v ⊗ F_j v'`. -/
theorem orientedFold_one_right (lam : Fin 2 → I → ℕ) (i : Fin 1 → I) (κ : Fin 2 → ℕ)
    (up : Fin 1 → Bool) (h0 : κ 0 = 0) (h1 : κ 1 = 0) (hup : up 0 = false) :
    orientedFold C lam 1 i κ up =
      ((RatFunc.X : RatFunc ℚ) ^ (C.d (i 0) * lam 1 (i 0)))⁻¹ •
          PiTensorProduct.tprod (RatFunc ℚ) (Function.update (fun m => vector C (lam m)) 0
            (opF C (lam 0) (i 0) (vector C (lam 0)))) +
        PiTensorProduct.tprod (RatFunc ℚ) (Function.update (fun m => vector C (lam m)) 1
          (opF C (lam 1) (i 0) (vector C (lam 1)))) := by
  have hc : Finset.card {m : Fin 2 | κ m ≤ 0} = 2 := by
    rw [Finset.card_filter, Fin.sum_univ_two, h0, h1]
    rfl
  rw [orientedFold_one, hc, if_neg (by rw [hup]; exact Bool.false_ne_true),
    lowerGen_eq_piTensorF C lam le_rfl, piTensorF_tprod_vector_two]

/-- Two red strands and on their right two black strands with the labels `j`, `k`, both oriented
downwards: the fold is `F_k F_j (v ⊗ v')`, written out through the coproduct
`Δ F = F ⊗ K⁻¹ + 1 ⊗ F`; the summand `F_k v ⊗ F_j v'` carries the scalar of `K_k⁻¹` on the
vector `F_j v'` of weight `λ₂ - α_j`. -/
theorem orientedFold_two_down_down_right (lam : Fin 2 → I → ℕ) (i : Fin 2 → I) (κ : Fin 2 → ℕ)
    (up : Fin 2 → Bool) (hκ : ∀ m, κ m = 0) (h0 : up 0 = false) (h1 : up 1 = false) :
    orientedFold C lam 2 i κ up =
      ((RatFunc.X : RatFunc ℚ) ^ (C.d (i 0) * lam 1 (i 0)))⁻¹ •
          (((RatFunc.X : RatFunc ℚ) ^ (C.d (i 1) * lam 1 (i 1)))⁻¹ •
              PiTensorProduct.tprod (RatFunc ℚ) (Function.update (fun m => vector C (lam m)) 0
                (opF C (lam 0) (i 1) (opF C (lam 0) (i 0) (vector C (lam 0))))) +
            PiTensorProduct.tprod (RatFunc ℚ)
              (Function.update (Function.update (fun m => vector C (lam m)) 0
                (opF C (lam 0) (i 0) (vector C (lam 0)))) 1
                (opF C (lam 1) (i 1) (vector C (lam 1))))) +
        (((RatFunc.X : RatFunc ℚ) ^
              ((C.d (i 1) : ℤ) * lam 1 (i 1) - C.pairing (i 1) (i 0)))⁻¹ •
            PiTensorProduct.tprod (RatFunc ℚ)
              (Function.update (Function.update (fun m => vector C (lam m)) 0
                (opF C (lam 0) (i 1) (vector C (lam 0)))) 1
                (opF C (lam 1) (i 0) (vector C (lam 1)))) +
          PiTensorProduct.tprod (RatFunc ℚ) (Function.update (fun m => vector C (lam m)) 1
            (opF C (lam 1) (i 1) (opF C (lam 1) (i 0) (vector C (lam 1)))))) := by
  have hl1 : up (Fin.last 1) = false := h1
  have hl0 : up (Fin.castSucc (Fin.last 0)) = false := h0
  have hi1 : i (Fin.last 1) = i 1 := rfl
  have hi0 : i (Fin.castSucc (Fin.last 0)) = i 0 := rfl
  rw [orientedFold_succ_of_le C lam 1 i κ up fun m => (hκ m).le.trans (Nat.zero_le 1),
    orientedFold_succ_of_le C lam 0 _ κ _ fun m => (hκ m).le, orientedFold_zero,
    if_neg (by rw [hl1]; exact Bool.false_ne_true),
    if_neg (by rw [hl0]; exact Bool.false_ne_true), hi1, hi0,
    piTensorF_tprod_vector_two, map_add, map_smul, piTensorF_tprod_two, piTensorF_tprod_two]
  have hK : opKInv C (lam 1) (i 1) (opF C (lam 1) (i 0) (vector C (lam 1))) =
      ((RatFunc.X : RatFunc ℚ) ^ ((C.d (i 1) : ℤ) * lam 1 (i 1) - C.pairing (i 1) (i 0)))⁻¹ •
        opF C (lam 1) (i 0) (vector C (lam 1)) := by
    rw [opKInv_of_mem_weightSpace C (lam 1) (i 1)
        (opF_mem_weightSpace C (lam 1) (i 0) (vector_mem_weightSpace C (lam 1))),
      zero_add, Finsupp.sum_single_index (by rw [Nat.cast_zero, zero_mul]), Nat.cast_one, one_mul]
  have e0 : Function.update (fun m => vector C (lam m)) 0
      (opF C (lam 0) (i 0) (vector C (lam 0))) 0 = opF C (lam 0) (i 0) (vector C (lam 0)) :=
    Function.update_self ..
  have e1 : Function.update (fun m => vector C (lam m)) 0
      (opF C (lam 0) (i 0) (vector C (lam 0))) 1 = vector C (lam 1) :=
    Function.update_of_ne (by decide) ..
  have e2 : Function.update (fun m => vector C (lam m)) 1
      (opF C (lam 1) (i 0) (vector C (lam 1))) 0 = vector C (lam 0) :=
    Function.update_of_ne (by decide) ..
  have e3 : Function.update (fun m => vector C (lam m)) 1
      (opF C (lam 1) (i 0) (vector C (lam 1))) 1 = opF C (lam 1) (i 0) (vector C (lam 1)) :=
    Function.update_self ..
  have ha : Function.update (Function.update (fun m => vector C (lam m)) 0
      (opF C (lam 0) (i 1) (opF C (lam 0) (i 0) (vector C (lam 0))))) 1 (vector C (lam 1)) =
      Function.update (fun m => vector C (lam m)) 0
        (opF C (lam 0) (i 1) (opF C (lam 0) (i 0) (vector C (lam 0)))) := by
    funext m'
    fin_cases m' <;> simp
  have hc : Function.update (Function.update (Function.update (fun m => vector C (lam m)) 1
      (opF C (lam 1) (i 0) (vector C (lam 1)))) 0 (opF C (lam 0) (i 1) (vector C (lam 0)))) 1
      (opF C (lam 1) (i 0) (vector C (lam 1))) =
      Function.update (Function.update (fun m => vector C (lam m)) 0
        (opF C (lam 0) (i 1) (vector C (lam 0)))) 1 (opF C (lam 1) (i 0) (vector C (lam 1))) := by
    funext m'
    fin_cases m' <;> simp
  rw [e0, e1, e2, e3, Function.update_idem, Function.update_idem, opKInv_vector, hK,
    MultilinearMap.map_update_smul, MultilinearMap.map_update_smul, ha, hc]

/-- Two red strands with `⟨h_j, λ₁⟩ = ⟨h_j, λ₂⟩ = 1` and on their right two black strands with
the label `j`, both oriented downwards: the fold is
`F_j F_j (v ⊗ v') = (q_j + q_j⁻¹) • F_j v ⊗ F_j v'`.  In
`F_j (v ⊗ F_j v') = F_j v ⊗ K_j⁻¹ F_j v' + v ⊗ F_j F_j v'` the element `K_j⁻¹` multiplies the
vector `F_j v'` of weight `λ₂ - α_j` by `q_j`. -/
theorem orientedFold_two_down_down_right_of_eq_one (lam : Fin 2 → I → ℕ) (i : Fin 2 → I)
    (κ : Fin 2 → ℕ) (up : Fin 2 → Bool) (j : I) (hκ : ∀ m, κ m = 0) (hi0 : i 0 = j)
    (hi1 : i 1 = j) (h0 : up 0 = false) (h1 : up 1 = false) (hlam : ∀ m, lam m j = 1) :
    orientedFold C lam 2 i κ up =
      ((RatFunc.X : RatFunc ℚ) ^ C.d j + ((RatFunc.X : RatFunc ℚ) ^ C.d j)⁻¹) •
        PiTensorProduct.tprod (RatFunc ℚ)
          (Function.update (Function.update (fun m => vector C (lam m)) 0
            (opF C (lam 0) j (vector C (lam 0)))) 1 (opF C (lam 1) j (vector C (lam 1)))) := by
  have hFF : ∀ m, opF C (lam m) j (opF C (lam m) j (vector C (lam m))) = 0 := by
    intro m
    rw [opF_apply, opF_apply, ← mul_smul, ← pow_two]
    have h := theta_pow_smul_vector C (lam m) j
    rwa [hlam m] at h
  have hp : (C.d j : ℤ) * ((1 : ℕ) : ℤ) - C.pairing j j = -(C.d j : ℤ) := by
    rw [CartanDatum.pairing, C.cartan_diag]
    push_cast
    ring
  rw [orientedFold_two_down_down_right C lam i κ up hκ h0 h1, hi0, hi1, hFF 0, hFF 1,
    MultilinearMap.map_update_zero, MultilinearMap.map_update_zero, smul_zero, zero_add,
    add_zero, hlam 1, hp, zpow_neg, zpow_natCast, inv_inv, mul_one, ← add_smul, add_comm]

end Small

end IntegrableModule.RootForm

end QuantumGroup
