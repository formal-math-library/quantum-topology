/-
Commutation of the operators on the first factors of a tensor product of integrable modules with
factor-wise operators.
-/
import Canon.Lemmas.QuantumGroup.CanonicalCommutator

/-!
# Factor-wise operators against the operators on the first factors

On `V(λ₁) ⊗ ⋯ ⊗ V(λ_ℓ)` a family `g` of operators of the factors gives the operator
`PiTensorProduct.map g`.  This file records how such operators pass the operator on one factor
(`factorEnd_mul_map`, `map_mul_factorEnd`), the generator `F_j` on the first `r` factors
(`map_mul_lowerGen`) and, when `g` is the identity on the factors involved, the action of `f` on
the first factors and the operators `∑ b⁻ (b*)⁺` (`canonicalSum_commute_map`).
-/

open scoped TensorProduct

namespace QuantumGroup

namespace IntegrableModule.RootForm

variable {I : Type*} (C : CartanDatum I) {l : ℕ} (lam : Fin l → I → ℕ)

/-- An operator on the factor `m` after a factor-wise operator is the factor-wise operator with
the composite at `m`. -/
theorem factorEnd_mul_map (m : Fin l)
    (f : Module.End (RatFunc ℚ) (IntegrableModule.RootForm C (lam m)))
    (g : ∀ m : Fin l, Module.End (RatFunc ℚ) (IntegrableModule.RootForm C (lam m))) :
    factorEnd C lam m f * PiTensorProduct.map g =
      PiTensorProduct.map (Function.update g m (f * g m)) := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun x => ?_)
  simp only [LinearMap.compMultilinearMap_apply, Module.End.mul_apply,
    PiTensorProduct.map_tprod, factorEnd_tprod]
  congr 1
  funext j
  by_cases hj : j = m
  · subst hj
    simp only [Function.update_self, Module.End.mul_apply]
  · simp only [Function.update_of_ne hj]

/-- A factor-wise operator after an operator on the factor `m` is the factor-wise operator with
the composite at `m`. -/
theorem map_mul_factorEnd (m : Fin l)
    (f : Module.End (RatFunc ℚ) (IntegrableModule.RootForm C (lam m)))
    (g : ∀ m : Fin l, Module.End (RatFunc ℚ) (IntegrableModule.RootForm C (lam m))) :
    (PiTensorProduct.map g : Module.End (RatFunc ℚ)
        (⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m))) * factorEnd C lam m f =
      PiTensorProduct.map (Function.update g m (g m * f)) := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun x => ?_)
  simp only [LinearMap.compMultilinearMap_apply, Module.End.mul_apply,
    PiTensorProduct.map_tprod, factorEnd_tprod]
  congr 1
  funext j
  by_cases hj : j = m
  · subst hj
    simp only [Function.update_self, Module.End.mul_apply]
  · simp only [Function.update_of_ne hj]

/-- If `g_m f = a f g_m`, the factor-wise operator `g` passes the operator `f` on the factor `m`
with the factor `a`. -/
theorem map_mul_factorEnd_of_smul (m : Fin l)
    (f : Module.End (RatFunc ℚ) (IntegrableModule.RootForm C (lam m)))
    (g : ∀ m : Fin l, Module.End (RatFunc ℚ) (IntegrableModule.RootForm C (lam m))) (a : RatFunc ℚ)
    (h : g m * f = a • (f * g m)) :
    (PiTensorProduct.map g : Module.End (RatFunc ℚ)
        (⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m))) * factorEnd C lam m f =
      a • (factorEnd C lam m f * PiTensorProduct.map g) := by
  rw [map_mul_factorEnd, h, factorEnd_mul_map, PiTensorProduct.map_update_smul]

/-- A factor-wise operator commutes with an operator on the factor `m` that commutes with its
member at `m`. -/
theorem commute_map_factorEnd (m : Fin l)
    (f : Module.End (RatFunc ℚ) (IntegrableModule.RootForm C (lam m)))
    (g : ∀ m : Fin l, Module.End (RatFunc ℚ) (IntegrableModule.RootForm C (lam m)))
    (h : Commute (g m) f) :
    Commute (PiTensorProduct.map g : Module.End (RatFunc ℚ)
      (⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m))) (factorEnd C lam m f) := by
  have h1 := map_mul_factorEnd_of_smul C lam m f g 1 (by rw [one_smul]; exact h.eq)
  rwa [one_smul] at h1

/-- If each `g_m'` with `m' < r` satisfies `g_m' F_j = a F_j g_m'` and commutes with `K_j⁻¹`,
the factor-wise operator `g` passes `F_j` on the first `r` factors with the factor `a`. -/
theorem map_mul_lowerGen
    (g : ∀ m : Fin l, Module.End (RatFunc ℚ) (IntegrableModule.RootForm C (lam m))) (a : RatFunc ℚ)
    (j : I) (r : ℕ)
    (hF : ∀ m' : Fin l, (m' : ℕ) < r →
      g m' * opF C (lam m') j = a • (opF C (lam m') j * g m'))
    (hK : ∀ m' : Fin l, (m' : ℕ) < r → Commute (g m') (opKInv C (lam m') j)) :
    (PiTensorProduct.map g : Module.End (RatFunc ℚ)
        (⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m))) * lowerGen C lam r j =
      a • (lowerGen C lam r j * PiTensorProduct.map g) := by
  induction r with
  | zero => rw [lowerGen, mul_zero, zero_mul, smul_zero]
  | succ r ih =>
    have ih' := ih (fun m' hm' => hF m' (Nat.lt_succ_of_lt hm'))
      (fun m' hm' => hK m' (Nat.lt_succ_of_lt hm'))
    by_cases hr : r < l
    · rw [lowerGen, dif_pos hr, mul_add, ← mul_assoc, ih', smul_mul_assoc, mul_assoc,
        (commute_map_factorEnd C lam ⟨r, hr⟩ _ g (hK ⟨r, hr⟩ (Nat.lt_succ_self r))).eq,
        map_mul_factorEnd_of_smul C lam ⟨r, hr⟩ _ g a (hF ⟨r, hr⟩ (Nat.lt_succ_self r)),
        add_mul, smul_add, mul_assoc]
    · rw [lowerGen, dif_neg hr]
      exact ih'

/-- A factor-wise operator that is the identity on the first `r` factors commutes with `F_j` on
the first `r` factors. -/
theorem lowerGen_commute_map
    (g : ∀ m : Fin l, Module.End (RatFunc ℚ) (IntegrableModule.RootForm C (lam m))) (j : I) (r : ℕ)
    (h1 : ∀ m' : Fin l, (m' : ℕ) < r → g m' = 1) :
    Commute (lowerGen C lam r j) (PiTensorProduct.map g : Module.End (RatFunc ℚ)
      (⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m))) := by
  have h := map_mul_lowerGen C lam g 1 j r
    (fun m' hm' => by rw [h1 m' hm', one_mul, mul_one, one_smul])
    (fun m' hm' => by rw [h1 m' hm']; exact Commute.one_left _)
  rw [one_smul] at h
  exact h.symm

/-- A factor-wise operator that is the identity on the first `r` factors commutes with the
action of `f` on the first `r` factors. -/
theorem lowerUpTo_commute_map
    (g : ∀ m : Fin l, Module.End (RatFunc ℚ) (IntegrableModule.RootForm C (lam m))) (r : ℕ)
    (h1 : ∀ m' : Fin l, (m' : ℕ) < r → g m' = 1) (a : LusztigAlgebraB C) :
    Commute (lowerUpTo C lam r a) (PiTensorProduct.map g : Module.End (RatFunc ℚ)
      (⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m))) := by
  induction a using LusztigAlgebraB.induction_on with
  | h P =>
    rw [lowerUpTo_mk]
    induction P using FreeAlgebra.induction with
    | grade0 c => rw [AlgHom.commutes]; exact Algebra.commute_algebraMap_left _ _
    | grade1 i => rw [FreeAlgebra.lift_ι_apply]; exact lowerGen_commute_map C lam g i r h1
    | mul x y hx hy => rw [map_mul]; exact hx.mul_left hy
    | add x y hx hy => rw [map_add]; exact hx.add_left hy

/-- A factor-wise operator that is the identity on the factors up to `m` commutes with the
operators `a⁻ b⁺` between the first factors and the factor `m`. -/
theorem lowerRaise_commute_map (m : Fin l)
    (g : ∀ m : Fin l, Module.End (RatFunc ℚ) (IntegrableModule.RootForm C (lam m)))
    (h1 : ∀ m' : Fin l, m' ≤ m → g m' = 1)
    (t : LusztigAlgebraB C ⊗[RatFunc ℚ] LusztigAlgebraB C) :
    Commute (lowerRaise C lam m t) (PiTensorProduct.map g : Module.End (RatFunc ℚ)
      (⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m))) := by
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact Commute.zero_left _
  | tmul a b =>
    rw [lowerRaise_tmul]
    refine (lowerUpTo_commute_map C lam g m (fun m' hm' => h1 m' (le_of_lt hm')) a).mul_left ?_
    rw [raiseAt, LinearMap.comp_apply]
    refine (commute_map_factorEnd C lam m _ g ?_).symm
    rw [h1 m le_rfl]
    exact Commute.one_left _
  | add s t hs ht => rw [map_add]; exact hs.add_left ht

/-- A factor-wise operator that is the identity on the factors up to `m` commutes with the
operators `∑_ν c_ν ∑ b⁻ (b*)⁺` between the first factors and the factor `m`. -/
theorem canonicalSum_commute_map (m : Fin l) (c : (I →₀ ℕ) → RatFunc ℚ)
    (g : ∀ m : Fin l, Module.End (RatFunc ℚ) (IntegrableModule.RootForm C (lam m)))
    (h1 : ∀ m' : Fin l, m' ≤ m → g m' = 1) :
    Commute (canonicalSum C lam m c) (PiTensorProduct.map g : Module.End (RatFunc ℚ)
      (⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m))) := by
  refine LinearMap.ext fun w => ?_
  rw [Module.End.mul_apply, Module.End.mul_apply, canonicalSum_apply, canonicalSum_apply,
    map_finsum _ (finite_support_smul_canonicalAction C lam m c w)]
  refine finsum_congr fun ν => ?_
  have h := LinearMap.congr_fun
    (lowerRaise_commute_map C lam m g h1 (LusztigAlgebraB.canonicalElement C ν)).eq w
  rw [Module.End.mul_apply, Module.End.mul_apply] at h
  rw [map_smul]
  exact congrArg (c ν • ·) h

end IntegrableModule.RootForm

end QuantumGroup
