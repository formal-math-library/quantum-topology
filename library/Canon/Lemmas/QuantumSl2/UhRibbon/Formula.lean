/-
The two formulas for the ribbon element of `U_h(sl₂)`.
-/
import Canon.Lemmas.QuantumSl2.UhRibbon.Scalar
import Mathlib.Algebra.Algebra.Opposite

/-!
# The two formulas for the ribbon element of `U_h(sl₂)`

For `R = ∑ α ⊗ β` the ribbon element is defined as `∑ β K S(α)`.  The map that sends `a ⊗ b` to
`y ↦ S(a) y b` reverses products, and it expresses the second formula `∑ S(α) K⁻¹ β` and the
element `u = ∑ S(β) α` without reference to the bimodule action.

## Main definitions

* `QuantumSl2.UhRibbon.reverseAction`: `a ⊗ b ↦ (y ↦ S(a) y b)`.

## Main results

* `QuantumSl2.UhRibbon.ribbonElement_eq_reverse`: `∑ β K S(α) = ∑ S(α) K⁻¹ β`.
* `QuantumSl2.UhRibbon.ribbonGrouplike_eq_reverse`: `κ = (∑ S(β) α) r⁻¹`.
-/

noncomputable section

open PowerSeries

namespace QuantumSl2.UhRibbon

open StructureMaps CartanSeries

variable (S : HopfStructure)

/-- Right multiplication, as an algebra homomorphism on the opposite algebra. -/
def rightMul : Uhᵐᵒᵖ →ₐ[ℚ⟦X⟧] Module.End ℚ⟦X⟧ Uh :=
  Algebra.lsmul ℚ⟦X⟧ ℚ⟦X⟧ Uh

/-- The action of each factor. -/
def legAction (i : Fin 2) : Uh →ₐ[ℚ⟦X⟧] (Module.End ℚ⟦X⟧ Uh)ᵐᵒᵖ :=
  if i = 0 then (AlgHom.op (Algebra.lmul ℚ⟦X⟧ Uh)).comp S.antipode else AlgHom.opComm.symm rightMul

/-- The opposite of the endomorphisms is complete. -/
instance : IsAdicComplete (Ideal.span {(X : ℚ⟦X⟧)}) (Module.End ℚ⟦X⟧ Uh)ᵐᵒᵖ :=
  Hadic.isAdicComplete_mulOpposite (X : ℚ⟦X⟧) (Module.End ℚ⟦X⟧ Uh)

/-- The values of the reversed action respect the relations. -/
theorem evalSeries_legAction : ∀ r ∈ relations 2,
    TensorPower.evalSeries (fun x : Fin 2 × Generator => legAction S x.1 (gen 0 x.2)) r = 0 := by
  refine evalSeries_relations_eq_zero _ (fun i => ?_) (fun i => ?_) (fun i => ?_)
    fun i j hij g g' => ?_
  · simp only [← map_mul, ← map_ofNat (legAction S i) 2, ← map_add, gen_H_mul_gen_E]
  · simp only [← map_mul, ← map_ofNat (legAction S i) 2, gen_H_mul_gen_F]
    exact map_sub (legAction S i) _ _
  · simp only [← map_mul, ← map_sinhQuot, ← map_smul, ← map_add, gen_E_mul_gen_F]
  · fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact Commute.op (LinearMap.commute_mulLeft_right (R := ℚ⟦X⟧) _ (gen 0 g' : Uh))
    · exact Commute.op (LinearMap.commute_mulLeft_right (R := ℚ⟦X⟧) _ (gen 0 g : Uh)).symm
    · exact absurd rfl hij

/-- The action `a ⊗ b ↦ (y ↦ S(a) y b)`, which reverses products. -/
def reverseAction : TensorPower 2 →ₐ[ℚ⟦X⟧] (Module.End ℚ⟦X⟧ Uh)ᵐᵒᵖ :=
  TensorPower.lift _ (evalSeries_legAction S)

/-- The reversed action on a generator. -/
theorem reverseAction_gen (g : Generator) (y : Uh) :
    (reverseAction S (gen 0 g)).unop y = (S.antipode (gen 0 g)).unop * y ∧
      (reverseAction S (gen 1 g)).unop y = y * gen 0 g := by
  rw [reverseAction, TensorPower.lift_gen, TensorPower.lift_gen]
  exact ⟨rfl, rfl⟩

/-- The bimodule action of an element of the left factor. -/
theorem bimod_factorHom_zero (x : Uh) :
    S.bimod (factorHom 0 x) = LinearMap.mulLeft ℚ⟦X⟧ x := by
  have h : S.bimod.comp (factorHom 0) = Algebra.lmul ℚ⟦X⟧ Uh :=
    TensorPower.hom_ext (n := 1) (B := Module.End ℚ⟦X⟧ Uh) fun i g => by
      rw [Subsingleton.elim i 0, AlgHom.comp_apply, factorHom_gen, S.bimod_left]; rfl
  exact AlgHom.congr_fun h x

/-- The bimodule action of an element of the right factor. -/
theorem bimod_factorHom_one (x : Uh) :
    S.bimod (factorHom 1 x) = LinearMap.mulRight ℚ⟦X⟧ (S.antipode x).unop := by
  have h : S.bimod.comp (factorHom 1) = rightMul.comp S.antipode :=
    TensorPower.hom_ext (n := 1) (B := Module.End ℚ⟦X⟧ Uh) fun i g => by
      rw [Subsingleton.elim i 0, AlgHom.comp_apply, factorHom_gen, S.bimod_right]; rfl
  exact AlgHom.congr_fun h x

/-- Right multiplication by `K`, with inverse right multiplication by `K⁻¹`. -/
def mulRightK : Uh ≃ₗ[ℚ⟦X⟧] Uh :=
  LinearEquiv.ofLinearMap (LinearMap.mulRight ℚ⟦X⟧ (K 0 : Uh))
    (LinearMap.mulRight ℚ⟦X⟧ (Kinv 0 : Uh))
    (LinearMap.ext fun y => by simp [mul_assoc, Kinv_mul_K])
    (LinearMap.ext fun y => by simp [mul_assoc, K_mul_Kinv])

/-- The bimodule action of `(S ⊗ S) t` is conjugate to the reversed action of `t`. -/
theorem bimod_antipodePow (t : TensorPower 2) (y : Uh) :
    S.bimod (antipodePow S t).unop y = (reverseAction S t).unop (y * Kinv 0) * K 0 := by
  have h : (AlgHom.op S.bimod).comp (antipodePow (n := 2) S) =
      (AlgHom.op ((mulRightK).conjAlgEquiv ℚ⟦X⟧).toAlgHom).comp (reverseAction S) :=
    TensorPower.hom_ext (n := 2) (B := (Module.End ℚ⟦X⟧ Uh)ᵐᵒᵖ) fun i g => ?_
  · exact congrArg (fun f : (Module.End ℚ⟦X⟧ Uh)ᵐᵒᵖ => f.unop y) (AlgHom.congr_fun h t)
  · refine MulOpposite.unop_injective (LinearMap.ext fun z => ?_)
    show S.bimod (antipodePow S (gen i g : TensorPower 2)).unop z =
      (reverseAction S (gen i g)).unop (z * Kinv 0) * K 0
    rw [antipodePow, TensorPower.lift_gen, factorAntipode, AlgHom.comp_apply]
    show S.bimod (factorHom i (S.antipode (gen 0 g)).unop) z = _
    fin_cases i
    · rw [show (⟨0, _⟩ : Fin 2) = 0 from rfl, bimod_factorHom_zero, (reverseAction_gen S g _).1,
        LinearMap.mulLeft_apply, mul_assoc, mul_assoc, Kinv_mul_K, mul_one]
    · rw [show (⟨1, _⟩ : Fin 2) = 1 from rfl, bimod_factorHom_one, (reverseAction_gen S g _).2,
        LinearMap.mulRight_apply, antipode_antipode_gen]
      simp only [mul_assoc]

/-- `∑ β K S(α) = ∑ S(α) K⁻¹ β`. -/
theorem ribbonElement_eq_reverse :
    S.ribbonElement = (reverseAction S (rMatrix 0 1)).unop (Kinv 0) := by
  have h := bimod_antipodePow S (rMatrix 0 1) 1
  rw [antipodePow_rMatrix S zero_ne_one, MulOpposite.unop_op, one_mul,
    ← K_mul_antipode_ribbonElement, antipode_ribbonElement, ← (commute_ribbonElement S _).eq] at h
  have h' := congrArg (· * (Kinv 0 : Uh)) h
  simpa only [mul_assoc, K_mul_Kinv, mul_one] using h'

/-- `u = ∑ S(β) α` equals `r K⁻¹`, and `κ = u r⁻¹`. -/
theorem ribbonGrouplike_eq_reverse :
    (reverseAction S (rMatrix 1 0)).unop 1 = S.ribbonElement * Kinv 0 ∧
      S.ribbonGrouplike = (reverseAction S (rMatrix 1 0)).unop 1 * S.ribbonElementInv := by
  have h := bimod_antipodePow S (rMatrix 1 0) (K 0)
  rw [antipodePow_rMatrix S zero_ne_one.symm, MulOpposite.unop_op, K_mul_Kinv] at h
  have h' : (reverseAction S (rMatrix 1 0)).unop 1 = S.ribbonElement * Kinv 0 := by
    rw [HopfStructure.ribbonElement, h, mul_assoc, K_mul_Kinv, mul_one]
  refine ⟨h', ?_⟩
  rw [h', ribbonGrouplike_eq_Kinv, (commute_ribbonElement S _).eq, mul_assoc,
    (ribbonElement_mul_inv S).1, mul_one]

/-- The structure maps of `U_h` are unique. -/
theorem hopfStructure_eq (S' : HopfStructure) : S = S' := by
  have hc : S.iterComul = S'.iterComul := funext fun n => TensorPower.hom_ext fun i g => by
    rw [Subsingleton.elim i 0]
    cases g <;> simp only [HopfStructure.iterComul_H, HopfStructure.iterComul_E,
      HopfStructure.iterComul_F]
  have hS : S.antipode = S'.antipode := TensorPower.hom_ext fun i g => by
    rw [Subsingleton.elim i 0]
    cases g <;> simp only [HopfStructure.antipode_H, HopfStructure.antipode_E,
      HopfStructure.antipode_F]
  have hb : S.bimod = S'.bimod :=
    TensorPower.hom_ext (n := 2) (B := Module.End ℚ⟦X⟧ Uh) fun i g => by
    fin_cases i
    · exact (S.bimod_left g).trans (S'.bimod_left g).symm
    · exact (S.bimod_right g).trans (by rw [hS]; exact (S'.bimod_right g).symm)
  cases S; cases S'
  congr

end QuantumSl2.UhRibbon

end
