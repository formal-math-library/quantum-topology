/-
The commutator of the raising action of `f` with a lowering generator on `V(λ)`.
-/
import Canon.Lemmas.QuantumGroup.CommutatorDer
import Canon.Lemmas.Crystal.Loop.TensorModule
import Canon.Lemmas.Crystal.LusztigString

/-!
# Commutators of the raising action on `V(λ)`

Lusztig's algebra `f` acts on the integrable highest weight module `V(λ)` through the operators
`E_i` (`QuantumGroup.IntegrableModule.RootForm.raiseHom`).  For `x` in `f` of weight `ν`,

* `x⁺ F_i - F_i x⁺ = q^(i·ν - i·i) ((_i r x)⁺ K_i - K_i⁻¹ (r_i x)⁺) / (q_i - q_i⁻¹)`
  (`raiseHom_mul_opF_sub`),
* `K_i x⁺ = q^(i·ν) x⁺ K_i` and `x⁺ K_i⁻¹ = q^(i·ν) K_i⁻¹ x⁺` (`opK_mul_raiseHom`,
  `raiseHom_mul_opKInv`).
-/

open FreeAlgebra

namespace QuantumGroup

namespace IntegrableModule.RootForm

variable {I : Type*} (C : CartanDatum I) (n : I → ℕ)

/-- The raising action of the class of a noncommutative polynomial `P` is `P` evaluated at the
operators `E_i`. -/
theorem raiseHom_mk (P : FreeAlgebra (RatFunc ℚ) I) :
    raiseHom C n (LusztigAlgebraB.mk C P) =
      FreeAlgebra.lift (RatFunc ℚ) (fun i => opE C n i) P := by
  have h : (raiseHom C n).comp (LusztigAlgebraB.mk C) =
      FreeAlgebra.lift (RatFunc ℚ) (fun i => opE C n i) := by
    refine FreeAlgebra.hom_ext (funext fun i => ?_)
    rw [Function.comp_apply, AlgHom.comp_apply, LusztigAlgebraB.mk_ι, raiseHom_theta,
      Function.comp_apply, lift_ι_apply]
  exact AlgHom.congr_fun h P

/-- `K_i⁻¹ K_i = 1` as operators of `V(λ)`. -/
theorem opKInv_mul_opK_eq_one (i : I) : opKInv C n i * opK C n i = 1 :=
  LinearMap.ext fun x => opKInv_opK C n i x

/-- `E_j F_i - F_i E_j = δ_ij (K_i - K_i⁻¹) / (q_i - q_i⁻¹)` as operators of `V(λ)`. -/
theorem opE_mul_opF_sub_pair [DecidableEq I] (i j : I) :
    opE C n j * opF C n i - opF C n i * opE C n j =
      if j = i then
        ((RatFunc.X : RatFunc ℚ) ^ C.d i - ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹)⁻¹ •
          (opK C n i - opKInv C n i)
      else 0 := by
  refine LinearMap.ext fun x => ?_
  by_cases h : j = i
  · subst h
    rw [if_pos rfl]
    exact opE_opF_sub_eq C n j x
  · rw [if_neg h, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply,
      opE_opF_of_ne C n (Ne.symm h), sub_self, LinearMap.zero_apply]

/-- `K_i E_j = q^(i·j) E_j K_i` as operators of `V(λ)`. -/
theorem opK_mul_opE_pair (i j : I) :
    opK C n i * opE C n j =
      ((RatFunc.X : RatFunc ℚ) ^ C.pairing i j) • (opE C n j * opK C n i) :=
  LinearMap.ext fun x => opK_opE_pair C n i j x

/-- `E_j K_i⁻¹ = q^(i·j) K_i⁻¹ E_j` as operators of `V(λ)`. -/
theorem opE_mul_opKInv (i j : I) :
    opE C n j * opKInv C n i =
      ((RatFunc.X : RatFunc ℚ) ^ C.pairing i j) • (opKInv C n i * opE C n j) := by
  refine LinearMap.ext fun x => ?_
  rw [LinearMap.smul_apply, Module.End.mul_apply, Module.End.mul_apply, opKInv_opE_pair,
    smul_smul, ← zpow_add₀ RatFunc.X_ne_zero, add_neg_cancel, zpow_zero, one_smul]

/-- The commutator of the raising action of `x` in `f_ν` with `F_i` on `V(λ)`:
`x⁺ F_i - F_i x⁺ = q^(i·ν - i·i) ((_i r x)⁺ K_i - K_i⁻¹ (r_i x)⁺) / (q_i - q_i⁻¹)`. -/
theorem raiseHom_mul_opF_sub (i : I) {ν : I →₀ ℕ} {x : LusztigAlgebraB C}
    (hx : x ∈ LusztigAlgebraB.weightSpace C ν) :
    raiseHom C n x * opF C n i - opF C n i * raiseHom C n x =
      (((RatFunc.X : RatFunc ℚ) ^ C.d i - ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹)⁻¹ *
          (RatFunc.X : RatFunc ℚ) ^
            ((ν.sum fun l k => (k : ℤ) * C.pairing i l) - C.pairing i i)) •
        (raiseHom C n (LusztigAlgebraB.der C i x) * opK C n i -
          opKInv C n i * raiseHom C n (LusztigAlgebraB.derRight C i x)) := by
  classical
  refine Submodule.span_induction (p := fun x _ =>
    raiseHom C n x * opF C n i - opF C n i * raiseHom C n x =
      (((RatFunc.X : RatFunc ℚ) ^ C.d i - ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹)⁻¹ *
          (RatFunc.X : RatFunc ℚ) ^
            ((ν.sum fun l k => (k : ℤ) * C.pairing i l) - C.pairing i i)) •
        (raiseHom C n (LusztigAlgebraB.der C i x) * opK C n i -
          opKInv C n i * raiseHom C n (LusztigAlgebraB.derRight C i x))) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨w, hw, rfl⟩
    rw [raiseHom_mk, LusztigFree.lift_mul_sub_mul_lift C (fun j => opE C n j) (opF C n i)
      (opK C n i) (opKInv C n i) i (fun j => opE_mul_opF_sub_pair C n i j)
      (fun j => opK_mul_opE_pair C n i j) (fun j => opE_mul_opKInv C n i j),
      LusztigFree.derRightBar_word, LusztigFree.derBar_word, hw, map_smul, map_smul,
      smul_mul_assoc, mul_smul_comm, ← smul_sub, smul_smul, LusztigAlgebraB.der_mk,
      LusztigAlgebraB.derRight_mk, raiseHom_mk, raiseHom_mk]
  · simp
  · intro a b _ _ ha hb
    rw [map_add, add_mul, mul_add, add_sub_add_comm, ha, hb, ← smul_add]
    congr 1
    simp only [map_add, add_mul, mul_add]
    abel
  · intro a b _ hb
    rw [map_smul, smul_mul_assoc, mul_smul_comm, ← smul_sub, hb, map_smul, map_smul, map_smul,
      map_smul, smul_mul_assoc, mul_smul_comm, ← smul_sub, smul_comm]

/-- `K_i x⁺ = q^(i·ν) x⁺ K_i` on `V(λ)`, for `x` in `f_ν`. -/
theorem opK_mul_raiseHom (i : I) {ν : I →₀ ℕ} {x : LusztigAlgebraB C}
    (hx : x ∈ LusztigAlgebraB.weightSpace C ν) :
    opK C n i * raiseHom C n x =
      ((RatFunc.X : RatFunc ℚ) ^ (ν.sum fun l k => (k : ℤ) * C.pairing i l)) •
        (raiseHom C n x * opK C n i) := by
  refine Submodule.span_induction (p := fun x _ => opK C n i * raiseHom C n x =
      ((RatFunc.X : RatFunc ℚ) ^ (ν.sum fun l k => (k : ℤ) * C.pairing i l)) •
        (raiseHom C n x * opK C n i)) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨w, hw, rfl⟩
    rw [raiseHom_mk, LusztigFree.mul_lift_word C (fun j => opE C n j) (opK C n i) i
      (fun j => opK_mul_opE_pair C n i j), hw]
  · simp
  · intro a b _ _ ha hb
    rw [map_add, mul_add, ha, hb, add_mul, smul_add]
  · intro a b _ hb
    rw [map_smul, mul_smul_comm, hb, smul_mul_assoc, smul_comm]

/-- `x⁺ K_i⁻¹ = q^(i·ν) K_i⁻¹ x⁺` on `V(λ)`, for `x` in `f_ν`. -/
theorem raiseHom_mul_opKInv (i : I) {ν : I →₀ ℕ} {x : LusztigAlgebraB C}
    (hx : x ∈ LusztigAlgebraB.weightSpace C ν) :
    raiseHom C n x * opKInv C n i =
      ((RatFunc.X : RatFunc ℚ) ^ (ν.sum fun l k => (k : ℤ) * C.pairing i l)) •
        (opKInv C n i * raiseHom C n x) := by
  refine Submodule.span_induction (p := fun x _ => raiseHom C n x * opKInv C n i =
      ((RatFunc.X : RatFunc ℚ) ^ (ν.sum fun l k => (k : ℤ) * C.pairing i l)) •
        (opKInv C n i * raiseHom C n x)) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨w, hw, rfl⟩
    rw [raiseHom_mk, LusztigFree.lift_word_mul C (fun j => opE C n j) (opKInv C n i) i
      (fun j => opE_mul_opKInv C n i j), hw]
  · simp
  · intro a b _ _ ha hb
    rw [map_add, add_mul, ha, hb, mul_add, smul_add]
  · intro a b _ hb
    rw [map_smul, smul_mul_assoc, hb, mul_smul_comm, smul_comm]

end IntegrableModule.RootForm

end QuantumGroup
