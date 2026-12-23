/-
The operators of the quasi-R-matrix commute with the torus.
-/
import Canon.Lemmas.QuantumGroup.IntegrableTensor
import Canon.Lemmas.QuantumGroup.TensorMapCommute

/-!
# The operators `∑ b⁻ (b*)⁺` and the operators `K_i`

On `V(λ₁) ⊗ ⋯ ⊗ V(λ_ℓ)` the generator `K_i` acts by `K_i ⊗ ⋯ ⊗ K_i`.  The operators
`∑ b⁻ (b*)⁺` have weight zero, so they commute with it (`lowerRaise_commute_map_opK`), and so
do their combinations `∑_ν c_ν ∑ b⁻ (b*)⁺` (`canonicalSum_commute_map_opK`,
`canonicalSum_commute_map_opKInv`, `canonicalSum_commute_map_of_opKInv`).
-/

open scoped TensorProduct

namespace QuantumGroup

namespace IntegrableModule.RootForm

variable {I : Type*} (C : CartanDatum I) {l : ℕ} (lam : Fin l → I → ℕ)

/-- `F_j K_i = q^(i·j) K_i F_j`, with `F_j` on the first `r` factors and `K_i` on all
factors. -/
theorem lowerGen_mul_map_opK (i j : I) (r : ℕ) :
    lowerGen C lam r j * (PiTensorProduct.map fun m => opK C (lam m) i : Module.End (RatFunc ℚ)
        (⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m))) =
      ((RatFunc.X : RatFunc ℚ) ^ C.pairing i j) •
        ((PiTensorProduct.map fun m => opK C (lam m) i) * lowerGen C lam r j) := by
  have h := map_mul_lowerGen C lam (fun m => opK C (lam m) i)
    ((RatFunc.X : RatFunc ℚ) ^ (-C.pairing i j)) j r
    (fun m' _ => LinearMap.ext fun x => opK_opF_general C (lam m') i j x)
    (fun m' _ => LinearMap.ext fun x => opK_opKInv_comm C (lam m') i j x)
  rw [h, smul_smul, ← zpow_add₀ RatFunc.X_ne_zero, add_neg_cancel, zpow_zero, one_smul]

/-- For `a` in `f_ν`, acting on the first `r` factors through the `F_j`:
`a⁻ K_i = q^(i·ν) K_i a⁻`, with `K_i` on all factors. -/
theorem lowerUpTo_mul_map_opK (i : I) (r : ℕ) {ν : I →₀ ℕ} {a : LusztigAlgebraB C}
    (ha : a ∈ LusztigAlgebraB.weightSpace C ν) :
    lowerUpTo C lam r a * (PiTensorProduct.map fun m => opK C (lam m) i :
        Module.End (RatFunc ℚ) (⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m))) =
      ((RatFunc.X : RatFunc ℚ) ^ (ν.sum fun l k => (k : ℤ) * C.pairing i l)) •
        ((PiTensorProduct.map fun m => opK C (lam m) i) * lowerUpTo C lam r a) := by
  refine Submodule.span_induction (p := fun a _ =>
    lowerUpTo C lam r a * (PiTensorProduct.map fun m => opK C (lam m) i :
        Module.End (RatFunc ℚ) (⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m))) =
      ((RatFunc.X : RatFunc ℚ) ^ (ν.sum fun l k => (k : ℤ) * C.pairing i l)) •
        ((PiTensorProduct.map fun m => opK C (lam m) i) * lowerUpTo C lam r a)) ?_ ?_ ?_ ?_ ha
  · rintro _ ⟨w, hw, rfl⟩
    rw [lowerUpTo_mk, LusztigFree.lift_word_mul C (fun j => lowerGen C lam r j) _ i
      (fun j => lowerGen_mul_map_opK C lam i j r), hw]
  · simp
  · intro a b _ _ ha hb
    rw [map_add, add_mul, ha, hb, mul_add, smul_add]
  · intro c a _ ha
    rw [map_smul, smul_mul_assoc, ha, mul_smul_comm, smul_comm]

/-- For `b` in `f_ν`, acting on the factor `m` through the `E_j`:
`K_i b⁺ = q^(i·ν) b⁺ K_i`, with `K_i` on all factors. -/
theorem map_opK_mul_raiseAt (i : I) (m : Fin l) {ν : I →₀ ℕ} {b : LusztigAlgebraB C}
    (hb : b ∈ LusztigAlgebraB.weightSpace C ν) :
    (PiTensorProduct.map fun m => opK C (lam m) i : Module.End (RatFunc ℚ)
        (⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m))) * raiseAt C lam m b =
      ((RatFunc.X : RatFunc ℚ) ^ (ν.sum fun l k => (k : ℤ) * C.pairing i l)) •
        (raiseAt C lam m b * PiTensorProduct.map fun m => opK C (lam m) i) := by
  rw [raiseAt, LinearMap.comp_apply]
  exact map_mul_factorEnd_of_smul C lam m _ _ _ (opK_mul_raiseHom C (lam m) i hb)

/-- The operators `a⁻ b⁺` of the tensors in `f_ν ⊗ f_ν` commute with `K_i` on all factors. -/
theorem lowerRaise_commute_map_opK (m : Fin l) (i : I) {ν : I →₀ ℕ}
    {t : LusztigAlgebraB C ⊗[RatFunc ℚ] LusztigAlgebraB C}
    (ht : t ∈ LinearMap.range (TensorProduct.map (LusztigAlgebraB.weightSpace C ν).subtype
      (LusztigAlgebraB.weightSpace C ν).subtype)) :
    Commute (lowerRaise C lam m t) (PiTensorProduct.map fun m => opK C (lam m) i :
      Module.End (RatFunc ℚ) (⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m))) := by
  obtain ⟨s, rfl⟩ := ht
  induction s using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]; exact Commute.zero_left _
  | tmul a b =>
    have hL := lowerUpTo_mul_map_opK C lam i m a.2
    have hR := map_opK_mul_raiseAt C lam i m b.2
    have hR' : raiseAt C lam m (b : LusztigAlgebraB C) *
        (PiTensorProduct.map fun m => opK C (lam m) i : Module.End (RatFunc ℚ)
          (⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m))) =
        ((RatFunc.X : RatFunc ℚ) ^ (-(ν.sum fun l k => (k : ℤ) * C.pairing i l))) •
          ((PiTensorProduct.map fun m => opK C (lam m) i) * raiseAt C lam m b) := by
      rw [hR, smul_smul, ← zpow_add₀ RatFunc.X_ne_zero, neg_add_cancel, zpow_zero, one_smul]
    rw [TensorProduct.map_tmul, Submodule.subtype_apply, Submodule.subtype_apply,
      lowerRaise_tmul]
    change _ * _ = _ * _
    rw [mul_assoc, hR', mul_smul_comm, ← mul_assoc, hL, smul_mul_assoc, smul_smul,
      ← zpow_add₀ RatFunc.X_ne_zero, neg_add_cancel, zpow_zero, one_smul, mul_assoc]
  | add s t hs ht => rw [map_add, map_add]; exact hs.add_left ht

/-- An operator that commutes with all the operators `∑ b⁻ (b*)⁺` between the first factors and
the factor `m` commutes with their combinations `∑_ν c_ν ∑ b⁻ (b*)⁺`. -/
theorem canonicalSum_commute (m : Fin l) (c : (I →₀ ℕ) → RatFunc ℚ)
    (M : Module.End (RatFunc ℚ) (⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m)))
    (h : ∀ ν : I →₀ ℕ, Commute (canonicalAction C lam m ν) M) :
    Commute (canonicalSum C lam m c) M := by
  refine LinearMap.ext fun w => ?_
  rw [Module.End.mul_apply, Module.End.mul_apply, canonicalSum_apply, canonicalSum_apply,
    map_finsum _ (finite_support_smul_canonicalAction C lam m c w)]
  refine finsum_congr fun ν => ?_
  have hν := LinearMap.congr_fun (h ν).eq w
  rw [Module.End.mul_apply, Module.End.mul_apply] at hν
  rw [map_smul]
  exact congrArg (c ν • ·) hν

/-- The operators `∑_ν c_ν ∑ b⁻ (b*)⁺` commute with `K_i ⊗ ⋯ ⊗ K_i`. -/
theorem canonicalSum_commute_map_opK (m : Fin l) (c : (I →₀ ℕ) → RatFunc ℚ) (i : I) :
    Commute (canonicalSum C lam m c) (PiTensorProduct.map fun m => opK C (lam m) i :
      Module.End (RatFunc ℚ) (⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m))) :=
  canonicalSum_commute C lam m c _ fun ν =>
    lowerRaise_commute_map_opK C lam m i (LusztigAlgebraB.canonicalElement_mem_range C ν)

/-- The operators `∑_ν c_ν ∑ b⁻ (b*)⁺` commute with `K_i⁻¹ ⊗ ⋯ ⊗ K_i⁻¹`. -/
theorem canonicalSum_commute_map_opKInv (m : Fin l) (c : (I →₀ ℕ) → RatFunc ℚ) (i : I) :
    Commute (canonicalSum C lam m c) (PiTensorProduct.map fun m => opKInv C (lam m) i :
      Module.End (RatFunc ℚ) (⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m))) :=
  (canonicalSum_commute_map_opK C lam m c i).units_inv_right
    (u := ⟨_, _, (map_opK_mul_map_opKInv C lam i).1, (map_opK_mul_map_opKInv C lam i).2⟩)

/-- A factor-wise operator that is `K_i⁻¹` on the factors up to `m` commutes with the operators
`∑_ν c_ν ∑ b⁻ (b*)⁺` between the first factors and the factor `m`. -/
theorem canonicalSum_commute_map_of_opKInv (m : Fin l) (c : (I →₀ ℕ) → RatFunc ℚ) (i : I)
    (g : ∀ m : Fin l, Module.End (RatFunc ℚ) (IntegrableModule.RootForm C (lam m)))
    (h1 : ∀ m' : Fin l, m' ≤ m → g m' = opKInv C (lam m') i) :
    Commute (canonicalSum C lam m c) (PiTensorProduct.map g : Module.End (RatFunc ℚ)
      (⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m))) := by
  have hg : g = fun m' =>
      opKInv C (lam m') i * (if m' ≤ m then 1 else opK C (lam m') i * g m') := by
    funext m'
    by_cases hm : m' ≤ m
    · rw [if_pos hm, mul_one, h1 m' hm]
    · rw [if_neg hm, ← mul_assoc, opKInv_mul_opK_eq_one, one_mul]
  rw [hg, PiTensorProduct.map_mul]
  refine (canonicalSum_commute_map_opKInv C lam m c i).mul_right
    (canonicalSum_commute_map C lam m c _ fun m' hm' => ?_)
  rw [if_pos hm']

end IntegrableModule.RootForm

end QuantumGroup
