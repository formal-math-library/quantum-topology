/-
The action of the canonical elements of Lusztig's algebra on a tensor product of integrable
highest weight modules: lemmas.
-/
import Canon.QuantumGroup.CanonicalAction

/-!
# Lemmas on the operators `∑ b⁻ (b*)⁺` of `V(λ₁) ⊗ ⋯ ⊗ V(λ_ℓ)`

Computations of the operators `canonicalAction` and `canonicalSum` on pure tensors.

* `lowerUpTo_theta`, `raiseAt_tprod`: the two actions of `f`.
* `canonicalAction_zero`, `canonicalAction_single`: the operators of weight `0` and `α_i` are
  `1` and `(1 - q_i²) F_i ⊗ E_i`.
* `canonicalAction_tprod_eq_zero_of_not_le`: the operator of weight `ν` kills the pure tensors
  whose component at `m` has weight `λ_m - μ`, unless `ν ≤ μ`.
* `canonicalSum_tprod_of_mem_zero`, `canonicalSum_tprod_of_mem_single`: the values of
  `∑_ν c_ν ∑ b⁻ (b*)⁺` on pure tensors whose component at `m` has weight `λ_m` or `λ_m - α_i`.
* `canonicalSum_of_val_eq_zero`: for the first tensor factor the sum is the scalar `c_0`.
-/

open scoped TensorProduct

namespace QuantumGroup

namespace IntegrableModule.RootForm

variable {I : Type*} (C : CartanDatum I) {l : ℕ} (lam : Fin l → I → ℕ)

/-- The class of a polynomial `P` acts on the first `r` factors as `P` in the `F_i`. -/
theorem lowerUpTo_mk (r : ℕ) (P : FreeAlgebra (RatFunc ℚ) I) :
    lowerUpTo C lam r (LusztigAlgebraB.mk C P) =
      FreeAlgebra.lift (RatFunc ℚ) (fun i => lowerGen C lam r i) P :=
  Ideal.Quotient.liftₐ_apply _ _ _ _

/-- The generator `θ_i` acts on the first `r` factors as `F_i`, through the coproduct. -/
theorem lowerUpTo_theta (r : ℕ) (i : I) :
    lowerUpTo C lam r (LusztigAlgebraB.theta C i) = lowerGen C lam r i := by
  rw [← LusztigAlgebraB.mk_ι, lowerUpTo_mk, FreeAlgebra.lift_ι_apply]

/-- On no factor at all, an element of `f` of nonzero weight acts by zero. -/
theorem lowerUpTo_zero_of_mem_weightSpace {ν : I →₀ ℕ} (hν : ν ≠ 0) {a : LusztigAlgebraB C}
    (ha : a ∈ LusztigAlgebraB.weightSpace C ν) : lowerUpTo C lam 0 a = 0 := by
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨w, hw, rfl⟩ := ha
    cases w with
    | nil =>
      rw [LusztigFree.weight_nil] at hw
      exact (hν hw.symm).elim
    | cons i w =>
      rw [lowerUpTo_mk, LusztigFree.word_cons, map_mul, FreeAlgebra.lift_ι_apply]
      change (0 : Module.End (RatFunc ℚ) _) * _ = 0
      rw [zero_mul]
  | zero => rw [map_zero]
  | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
  | smul c a _ ha => rw [map_smul, ha, smul_zero]

/-- The generator `θ_i` acts on the factor `m`, through the `E`s, as `E_i`. -/
theorem raiseAt_theta (m : Fin l) (i : I) :
    raiseAt C lam m (LusztigAlgebraB.theta C i) = factorEnd C lam m (opE C (lam m) i) := by
  rw [raiseAt, LinearMap.comp_apply, AlgHom.toLinearMap_apply, raiseHom_theta]

/-- The unit of `f` acts on the factor `m`, through the `E`s, as the identity. -/
theorem raiseAt_one (m : Fin l) : raiseAt C lam m 1 = 1 := by
  rw [raiseAt, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_one, factorEnd_one]

/-- On a pure tensor, the action of `f` on the factor `m` through the `E_i` changes the
component `m`. -/
theorem raiseAt_tprod (m : Fin l) (y : LusztigAlgebraB C)
    (x : ∀ m : Fin l, IntegrableModule.RootForm C (lam m)) :
    raiseAt C lam m y (PiTensorProduct.tprod (RatFunc ℚ) x) =
      PiTensorProduct.tprod (RatFunc ℚ) (Function.update x m (raiseHom C (lam m) y (x m))) := by
  rw [raiseAt, LinearMap.comp_apply, AlgHom.toLinearMap_apply, factorEnd_tprod]

/-- The operator `∑ b⁻ (b*)⁺` of weight `0` is the identity. -/
theorem canonicalAction_zero (m : Fin l) : canonicalAction C lam m 0 = 1 := by
  rw [canonicalAction, LusztigAlgebraB.canonicalElement_zero, TensorProduct.lift.tmul]
  simp only [LinearMap.compl₁₂_apply, LinearMap.mul_apply', AlgHom.toLinearMap_apply, map_one,
    raiseAt_one, mul_one]

/-- The operator `∑ b⁻ (b*)⁺` of weight `α_i` is `(1 - q_i²) F_i ⊗ E_i`, with `F_i` on the first
factors and `E_i` on the factor `m`. -/
theorem canonicalAction_single (m : Fin l) (i : I) :
    canonicalAction C lam m (Finsupp.single i 1) =
      (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2) •
        (lowerGen C lam m i * factorEnd C lam m (opE C (lam m) i)) := by
  rw [canonicalAction, LusztigAlgebraB.canonicalElement_single, map_smul,
    TensorProduct.lift.tmul]
  simp only [LinearMap.compl₁₂_apply, LinearMap.mul_apply', AlgHom.toLinearMap_apply,
    lowerUpTo_theta, raiseAt_theta]

/-- The operator `∑ b⁻ (b*)⁺` of weight `ν` kills the pure tensors whose component at `m` has
weight `λ_m - μ`, unless `ν ≤ μ`. -/
theorem canonicalAction_tprod_eq_zero_of_not_le (m : Fin l) {ν μ : I →₀ ℕ} (h : ¬ ν ≤ μ)
    (x : ∀ m : Fin l, IntegrableModule.RootForm C (lam m)) (hx : x m ∈ weightSpace C (lam m) μ) :
    canonicalAction C lam m ν (PiTensorProduct.tprod (RatFunc ℚ) x) = 0 :=
  canonicalAction_tprod_eq_zero C lam m ν x fun _ hy =>
    raiseHom_eq_zero_of_not_le C (lam m) h hy hx

/-- The operator `∑_ν c_ν ∑ b⁻ (b*)⁺` is the finite sum of its terms over any finite set of
weights outside of which the terms kill the vector. -/
theorem canonicalSum_apply_eq_sum (m : Fin l) (c : (I →₀ ℕ) → RatFunc ℚ)
    (w : ⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m)) (s : Finset (I →₀ ℕ))
    (h : ∀ ν, ν ∉ s → canonicalAction C lam m ν w = 0) :
    canonicalSum C lam m c w = ∑ ν ∈ s, c ν • canonicalAction C lam m ν w := by
  change ∑ᶠ ν : I →₀ ℕ, c ν • canonicalAction C lam m ν w = _
  refine finsum_eq_sum_of_support_subset _ fun ν hν => ?_
  by_contra hnot
  refine hν ?_
  change c ν • canonicalAction C lam m ν w = 0
  rw [h ν hnot, smul_zero]

/-- The operator `∑_ν c_ν ∑ b⁻ (b*)⁺` multiplies by `c_0` the pure tensors whose component at
`m` has the highest weight `λ_m`. -/
theorem canonicalSum_tprod_of_mem_zero (m : Fin l) (c : (I →₀ ℕ) → RatFunc ℚ)
    (x : ∀ m : Fin l, IntegrableModule.RootForm C (lam m)) (hx : x m ∈ weightSpace C (lam m) 0) :
    canonicalSum C lam m c (PiTensorProduct.tprod (RatFunc ℚ) x) =
      c 0 • PiTensorProduct.tprod (RatFunc ℚ) x := by
  rw [canonicalSum_apply_eq_sum C lam m c _ {0}, Finset.sum_singleton, canonicalAction_zero,
    Module.End.one_apply]
  intro ν hν
  refine canonicalAction_tprod_eq_zero_of_not_le C lam m (fun hle => hν ?_) x hx
  rw [Finset.mem_singleton]
  exact le_antisymm hle zero_le

/-- The value of `∑_ν c_ν ∑ b⁻ (b*)⁺` on a pure tensor whose component at `m` has weight
`λ_m - α_i`: it sends `x ⊗ y` to `c_0 x ⊗ y + c_{α_i} (1 - q_i²) F_i x ⊗ E_i y`. -/
theorem canonicalSum_tprod_of_mem_single (m : Fin l) (c : (I →₀ ℕ) → RatFunc ℚ) (i : I)
    (x : ∀ m : Fin l, IntegrableModule.RootForm C (lam m))
    (hx : x m ∈ weightSpace C (lam m) (Finsupp.single i 1)) :
    canonicalSum C lam m c (PiTensorProduct.tprod (RatFunc ℚ) x) =
      c 0 • PiTensorProduct.tprod (RatFunc ℚ) x +
        (c (Finsupp.single i 1) * (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)) •
          lowerGen C lam m i (PiTensorProduct.tprod (RatFunc ℚ)
            (Function.update x m (opE C (lam m) i (x m)))) := by
  classical
  have hne : (0 : I →₀ ℕ) ≠ Finsupp.single i 1 := by
    intro h
    have h1 := DFunLike.congr_fun h i
    simp at h1
  rw [canonicalSum_apply_eq_sum C lam m c _ {0, Finsupp.single i 1}, Finset.sum_pair hne,
    canonicalAction_zero, Module.End.one_apply, canonicalAction_single, LinearMap.smul_apply,
    Module.End.mul_apply, factorEnd_tprod, smul_smul]
  intro ν hν
  refine canonicalAction_tprod_eq_zero_of_not_le C lam m (fun hle => hν ?_) x hx
  rw [Finset.mem_insert, Finset.mem_singleton]
  by_cases h0 : ν i = 0
  · left
    ext j
    have hj := hle j
    by_cases hji : j = i
    · subst hji
      simpa using h0
    · rw [Finsupp.single_eq_of_ne hji] at hj
      simpa using hj
  · right
    ext j
    have hj := hle j
    by_cases hji : j = i
    · subst hji
      rw [Finsupp.single_eq_same] at hj ⊢
      omega
    · rw [Finsupp.single_eq_of_ne hji] at hj ⊢
      omega

/-- For the first tensor factor, which has no factor before it, the operator
`∑_ν c_ν ∑ b⁻ (b*)⁺` is multiplication by `c_0`. -/
theorem canonicalSum_of_val_eq_zero (m : Fin l) (c : (I →₀ ℕ) → RatFunc ℚ)
    (hm : (m : ℕ) = 0) : canonicalSum C lam m c = c 0 • 1 := by
  have hzero : ∀ ν : I →₀ ℕ, ν ≠ 0 → canonicalAction C lam m ν = 0 := by
    intro ν hν
    obtain ⟨s, hs⟩ := LusztigAlgebraB.canonicalElement_mem_range C ν
    have key : ∀ s : LusztigAlgebraB.weightSpace C ν ⊗[RatFunc ℚ] LusztigAlgebraB.weightSpace C ν,
        TensorProduct.lift
          ((LinearMap.mul (RatFunc ℚ) (Module.End (RatFunc ℚ)
              (⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m)))).compl₁₂
            (lowerUpTo C lam m).toLinearMap (raiseAt C lam m))
          (TensorProduct.map (LusztigAlgebraB.weightSpace C ν).subtype
            (LusztigAlgebraB.weightSpace C ν).subtype s) = 0 := by
      intro s
      induction s using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
        rw [TensorProduct.map_tmul, TensorProduct.lift.tmul]
        simp only [LinearMap.compl₁₂_apply, LinearMap.mul_apply', AlgHom.toLinearMap_apply,
          Submodule.subtype_apply]
        rw [hm, lowerUpTo_zero_of_mem_weightSpace C lam hν a.2, zero_mul]
      | add s t hs ht => rw [map_add, map_add, hs, ht, add_zero]
    rw [canonicalAction, ← hs, key]
  refine LinearMap.ext fun w => ?_
  rw [canonicalSum_apply_eq_sum C lam m c w {0}, Finset.sum_singleton, canonicalAction_zero,
    LinearMap.smul_apply]
  intro ν hν
  rw [hzero ν (fun h => hν (by rw [h, Finset.mem_singleton])), LinearMap.zero_apply]

end IntegrableModule.RootForm

end QuantumGroup
