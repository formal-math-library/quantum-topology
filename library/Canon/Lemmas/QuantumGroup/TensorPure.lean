/-
Pure tensors of highest weight vectors and their first descendants in a tensor product of
integrable highest weight modules.
-/
import Canon.Lemmas.QuantumGroup.CanonicalAction
import Canon.Lemmas.Crystal.LusztigString
import Canon.Lemmas.QuantumGroup.IntegralFormOperator
import Mathlib.LinearAlgebra.PiTensorProduct.Dual

/-!
# Pure tensors of weight `λ` and `λ - α_i` in `V(λ₁) ⊗ ⋯ ⊗ V(λ_ℓ)`

The pure tensor `v ⊗ ⋯ ⊗ v` of the highest weight vectors, and the pure tensors
`v ⊗ ⋯ ⊗ F_i v ⊗ ⋯ ⊗ v` with `F_i v` in one place, are the vectors on which the operators of
the tensor product are computed by hand.

* `lowerGen_one`, `lowerGen_two`, `lowerGen_one_tprod`, `lowerGen_two_tprod`: `F_i` on the first
  one or two factors.
* `exists_dual_tprod_update_opF`: a linear form that is `1` on the pure tensor with `F_i v` in
  the place `k` and `0` on those with `F_i v` in another place; so these pure tensors are
  linearly independent.
* `canonicalSum_tprod_update_opF`: the value of `∑_ν c_ν ∑ b⁻ (b*)⁺` on a pure tensor with
  `F_i v` in the place `m`.
-/

open scoped TensorProduct

namespace QuantumGroup

namespace IntegrableModule.RootForm

variable {I : Type*} (C : CartanDatum I) {l : ℕ} (lam : Fin l → I → ℕ)

/-- `q_i^(-n) + (q_i - q_i⁻¹) [n]_i = q_i^n`, with the quantum integer at `q_i = q^(d_i)`. -/
theorem X_pow_inv_add_sub_inv_mul_qInt (i : I) (n : ℕ) :
    ((RatFunc.X : RatFunc ℚ) ^ (C.d i * n))⁻¹ +
        ((RatFunc.X : RatFunc ℚ) ^ C.d i - ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹) *
          qInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) n =
      (RatFunc.X : RatFunc ℚ) ^ (C.d i * n) := by
  have h := sub_inv_mul_qInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (n : ℤ)
  simp only [Units.val_pow_eq_pow_val, Units.val_mk0, zpow_natCast, zpow_neg,
    Units.val_inv_eq_inv_val] at h
  rw [h, pow_mul]
  ring

/-- A product of operators that fix a vector fixes it. -/
theorem list_prod_apply_eq_self {M : Type*} [AddCommGroup M] [Module (RatFunc ℚ) M]
    (L : List (Module.End (RatFunc ℚ) M)) (w : M) (h : ∀ f ∈ L, f w = w) : L.prod w = w := by
  induction L with
  | nil => rw [List.prod_nil, Module.End.one_apply]
  | cons f L ih =>
    rw [List.prod_cons, Module.End.mul_apply, ih fun g hg => h g (List.mem_cons_of_mem _ hg),
      h f List.mem_cons_self]

/-- `F_i` on the first factor alone. -/
theorem lowerGen_one (h : 0 < l) (i : I) :
    lowerGen C lam 1 i = factorEnd C lam ⟨0, h⟩ (opF C (lam ⟨0, h⟩) i) := by
  rw [lowerGen, dif_pos h, lowerGen, zero_mul, zero_add]

/-- `F_i` on the first two factors: `F_i ⊗ K_i⁻¹ + 1 ⊗ F_i`. -/
theorem lowerGen_two (h : 1 < l) (i : I) :
    lowerGen C lam 2 i =
      factorEnd C lam ⟨0, Nat.zero_lt_of_lt h⟩ (opF C (lam ⟨0, Nat.zero_lt_of_lt h⟩) i) *
          factorEnd C lam ⟨1, h⟩ (opKInv C (lam ⟨1, h⟩) i) +
        factorEnd C lam ⟨1, h⟩ (opF C (lam ⟨1, h⟩) i) := by
  rw [lowerGen, dif_pos h, lowerGen_one C lam (Nat.zero_lt_of_lt h)]

/-- `F_i` on the first factor alone, on a pure tensor. -/
theorem lowerGen_one_tprod (h : 0 < l) (i : I) (x : ∀ m : Fin l, IntegrableModule.RootForm C (lam m)) :
    lowerGen C lam 1 i (PiTensorProduct.tprod (RatFunc ℚ) x) =
      PiTensorProduct.tprod (RatFunc ℚ)
        (Function.update x ⟨0, h⟩ (opF C (lam ⟨0, h⟩) i (x ⟨0, h⟩))) := by
  rw [lowerGen_one C lam h, factorEnd_tprod]

/-- `F_i` on the first two factors, on a pure tensor whose second component is the highest weight
vector: `Δ F_i (x ⊗ v) = q_i^(-λ₂(i)) F_i x ⊗ v + x ⊗ F_i v`. -/
theorem lowerGen_two_tprod (h : 1 < l) (i : I) (x : ∀ m : Fin l, IntegrableModule.RootForm C (lam m))
    (hx : x ⟨1, h⟩ = vector C (lam ⟨1, h⟩)) :
    lowerGen C lam 2 i (PiTensorProduct.tprod (RatFunc ℚ) x) =
      ((RatFunc.X : RatFunc ℚ) ^ (C.d i * lam ⟨1, h⟩ i))⁻¹ •
          PiTensorProduct.tprod (RatFunc ℚ)
            (Function.update x ⟨0, Nat.zero_lt_of_lt h⟩
              (opF C (lam ⟨0, Nat.zero_lt_of_lt h⟩) i (x ⟨0, Nat.zero_lt_of_lt h⟩))) +
        PiTensorProduct.tprod (RatFunc ℚ)
          (Function.update x ⟨1, h⟩ (opF C (lam ⟨1, h⟩) i (x ⟨1, h⟩))) := by
  classical
  have h01 : (⟨0, Nat.zero_lt_of_lt h⟩ : Fin l) ≠ ⟨1, h⟩ := by
    intro h'
    exact absurd (congrArg Fin.val h') Nat.zero_ne_one
  have hcomm := (factorEnd_commute C lam h01 (opF C (lam ⟨0, Nat.zero_lt_of_lt h⟩) i)
    (opKInv C (lam ⟨1, h⟩) i)).eq
  rw [lowerGen_two C lam h, hcomm, LinearMap.add_apply, Module.End.mul_apply, factorEnd_tprod,
    factorEnd_tprod, factorEnd_tprod, Function.update_of_ne h01.symm, hx, opKInv_vector,
    MultilinearMap.map_update_smul]
  congr 3
  rw [← hx]
  conv_lhs => rw [← Function.update_of_ne h01.symm
    (opF C (lam ⟨0, Nat.zero_lt_of_lt h⟩) i (x ⟨0, Nat.zero_lt_of_lt h⟩)) x]
  rw [Function.update_eq_self]

/-- A linear form on `V(λ₁) ⊗ ⋯ ⊗ V(λ_ℓ)` that separates the pure tensors
`v ⊗ ⋯ ⊗ F_i v ⊗ ⋯ ⊗ v`: it is `1` when `F_i v` is in the place `k` and `0` when it is in another
place, and it vanishes on `v ⊗ ⋯ ⊗ v`. -/
theorem exists_dual_tprod_update_opF (i : I) (k : Fin l) (hk : 1 ≤ lam k i) :
    ∃ φ : Module.Dual (RatFunc ℚ) (⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m)),
      φ (PiTensorProduct.tprod (RatFunc ℚ)
          (Function.update (fun m => vector C (lam m)) k
            (opF C (lam k) i (vector C (lam k))))) = 1 ∧
        (∀ m : Fin l, m ≠ k →
          φ (PiTensorProduct.tprod (RatFunc ℚ)
            (Function.update (fun m => vector C (lam m)) m
              (opF C (lam m) i (vector C (lam m))))) = 0) ∧
          φ (PiTensorProduct.tprod (RatFunc ℚ) fun m => vector C (lam m)) = 0 := by
  classical
  set a : RatFunc ℚ :=
    qInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (lam k i) with ha
  have ha0 : a ≠ 0 := by
    obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' hk
    rw [ha, hn, Nat.cast_add, Nat.cast_one]
    exact qInt_X_pow_ne_zero (C.d_pos i) n
  refine ⟨a⁻¹ • PiTensorProduct.dualDistrib
    (PiTensorProduct.tprod (RatFunc ℚ)
      (Function.update (fun m => counit C (lam m)) k (counit C (lam k) ∘ₗ opE C (lam k) i))),
    ?_, ?_, ?_⟩
  · rw [LinearMap.smul_apply, PiTensorProduct.dualDistrib_apply,
      Fintype.prod_eq_single k, Function.update_self, Function.update_self,
      LinearMap.comp_apply, opF_apply, opE_theta_smul_vector, map_smul, counit_vector,
      smul_eq_mul, smul_eq_mul, mul_one, ← ha, inv_mul_cancel₀ ha0]
    intro m hm
    rw [Function.update_of_ne hm, Function.update_of_ne hm, counit_vector]
  · intro m hm
    rw [LinearMap.smul_apply, PiTensorProduct.dualDistrib_apply,
      Finset.prod_eq_zero (Finset.mem_univ m), smul_zero]
    rw [Function.update_of_ne hm, Function.update_self, opF_apply, counit_theta_smul]
  · rw [LinearMap.smul_apply, PiTensorProduct.dualDistrib_apply,
      Finset.prod_eq_zero (Finset.mem_univ k), smul_zero]
    rw [Function.update_self, LinearMap.comp_apply, opE_vector, map_zero]

/-- The value of `∑_ν c_ν ∑ b⁻ (b*)⁺` on a pure tensor with `F_i v` in the place `m`: with `x`
a family of vectors whose component at `m` is the highest weight vector, and `x'` the family
with `F_i v` at `m` instead, the pure tensor of `x'` is sent to `c_0` times itself plus
`c_{α_i} (1 - q_i²) [λ_m(i)]_i` times the image of the pure tensor of `x` under `F_i` on the
factors before `m`. -/
theorem canonicalSum_tprod_update_opF (m : Fin l) (c : (I →₀ ℕ) → RatFunc ℚ) (i : I)
    (x : ∀ m : Fin l, IntegrableModule.RootForm C (lam m)) (hx : x m = vector C (lam m)) :
    canonicalSum C lam m c (PiTensorProduct.tprod (RatFunc ℚ)
        (Function.update x m (opF C (lam m) i (vector C (lam m))))) =
      c 0 • PiTensorProduct.tprod (RatFunc ℚ)
          (Function.update x m (opF C (lam m) i (vector C (lam m)))) +
        (c (Finsupp.single i 1) * (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2) *
            qInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (lam m i)) •
          lowerGen C lam m i (PiTensorProduct.tprod (RatFunc ℚ) x) := by
  classical
  have hmem : Function.update x m (opF C (lam m) i (vector C (lam m))) m ∈
      weightSpace C (lam m) (Finsupp.single i 1) := by
    rw [Function.update_self]
    have h := opF_mem_weightSpace C (lam m) i (vector_mem_weightSpace C (lam m))
    rwa [zero_add] at h
  rw [canonicalSum_tprod_of_mem_single C lam m c i _ hmem, Function.update_self,
    Function.update_idem, opF_apply, opE_theta_smul_vector, MultilinearMap.map_update_smul,
    ← hx, Function.update_eq_self, map_smul, smul_smul]

end IntegrableModule.RootForm

end QuantumGroup
