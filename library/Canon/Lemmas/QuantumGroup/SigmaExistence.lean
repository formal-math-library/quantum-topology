/-
The universal property of the quantum group of `sl₂` at a unit, and the relations for `σ`.
-/
import Canon.Lemmas.QuantumGroup.Uqsl2Relations

/-!
# Algebra maps out of `U_q(sl₂)`

For a unit `q` of a commutative ring `k`, four elements `e`, `f`, `κ`, `κ'` of an algebra that
satisfy the relations of `QuantumGroup.Uqsl2 q` are the values of an algebra map out of it, and
an algebra map is determined by its values on the generators. The generators themselves, read in
the opposite algebra with `K` and `K⁻¹` exchanged, satisfy the relations: this is the algebra
behind the antiautomorphism `σ`.

## Main results

* `QuantumGroup.Uqsl2.Presentation.exists_algHom`: the map with prescribed values.
* `QuantumGroup.Uqsl2.Presentation.algHom_ext`: its uniqueness.
* `QuantumGroup.Uqsl2.Presentation.exists_flip`: the algebra map from `U` to its opposite with
  the values `E`, `F`, `K⁻¹`, `K` on `E`, `F`, `K`, `K⁻¹`.
-/

noncomputable section

universe u

namespace QuantumGroup.Uqsl2.Presentation

open MulOpposite

variable {k : Type u} [CommRing k] (q : kˣ)

/-- Elements with the relations of `U_q(sl₂)` are the values of an algebra map out of it. -/
theorem exists_algHom {B : Type*} [Ring B] [Algebra k B] (e f κ κ' : B) (h1 : κ * κ' = 1)
    (h2 : κ' * κ = 1) (hE : κ * e = ((q ^ 2 : kˣ) : k) • (e * κ))
    (hF : κ * f = (((q ^ 2)⁻¹ : kˣ) : k) • (f * κ))
    (hEF : ((q : k) - ((q⁻¹ : kˣ) : k)) • (e * f - f * e) = κ - κ') :
    ∃ φ : Uqsl2 q →ₐ[k] B, φ (UqAt.gen _ 1 q (.E ())) = e ∧ φ (UqAt.gen _ 1 q (.F ())) = f ∧
      φ (UqAt.gen _ 1 q (.K ())) = κ ∧ φ (UqAt.gen _ 1 q (.Kinv ())) = κ' := by
  let g : Gen Unit → B := fun x => match x with
    | .E _ => e
    | .F _ => f
    | .K _ => κ
    | .Kinv _ => κ'
  let L : FreeAlgebra k (Gen Unit) →ₐ[k] B := FreeAlgebra.lift k g
  have hL : ∀ x, L (FreeAlgebra.ι k x) = g x := fun x => FreeAlgebra.lift_ι_apply _ _
  have hrel : ∀ ⦃x y : FreeAlgebra k (Gen Unit)⦄,
      UqAt.Rel (.of fun _ _ => 2 : Matrix Unit Unit ℤ) 1 q x y → L x = L y := by
    intro x y h
    cases h with
    | K_Kinv i => rw [map_mul, map_one, hL, hL]; exact h1
    | Kinv_K i => rw [map_mul, map_one, hL, hL]; exact h2
    | K_K i j => rfl
    | K_E i j =>
      rw [map_mul, map_smul, map_mul]
      simpa [hL, g] using hE
    | K_F i j =>
      rw [map_mul, map_smul, map_mul]
      simpa [hL, g] using hF
    | E_F i =>
      rw [map_smul]
      simpa [hL, g, map_sub, map_mul] using hEF
    | E_F_ne i j h => exact absurd (Subsingleton.elim i j) h
    | serre_E i j h => exact absurd (Subsingleton.elim i j) h
    | serre_F i j h => exact absurd (Subsingleton.elim i j) h
  refine ⟨RingQuot.liftAlgHom k ⟨L, hrel⟩, ?_, ?_, ?_, ?_⟩ <;>
    exact (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (hL _)

/-- Two algebra maps out of `U_q(sl₂)` that agree on `E`, `F`, `K` and `K⁻¹` are equal. -/
theorem algHom_ext {B : Type*} [Semiring B] [Algebra k B] {S T : Uqsl2 q →ₐ[k] B}
    (h : ∀ g, S (UqAt.gen _ 1 q g) = T (UqAt.gen _ 1 q g)) : S = T :=
  RingQuot.ringQuot_ext' _ S T (FreeAlgebra.hom_ext (funext h))

/-- The values `E`, `F`, `K⁻¹`, `K` on `E`, `F`, `K`, `K⁻¹` extend to an algebra map from
`U_q(sl₂)` to its opposite algebra. -/
theorem exists_flip :
    ∃ φ : Uqsl2 q →ₐ[k] (Uqsl2 q)ᵐᵒᵖ,
      φ (UqAt.gen _ 1 q (.E ())) = op (UqAt.gen _ 1 q (.E ())) ∧
        φ (UqAt.gen _ 1 q (.F ())) = op (UqAt.gen _ 1 q (.F ())) ∧
        φ (UqAt.gen _ 1 q (.K ())) = op (UqAt.gen _ 1 q (.Kinv ())) ∧
        φ (UqAt.gen _ 1 q (.Kinv ())) = op (UqAt.gen _ 1 q (.K ())) := by
  refine exists_algHom q _ _ _ _ ?_ ?_ ?_ ?_ ?_
  · rw [← op_mul, gen_K_mul_gen_Kinv, op_one]
  · rw [← op_mul, gen_Kinv_mul_gen_K, op_one]
  · rw [← op_mul, ← op_mul, ← op_smul, gen_Kinv_mul_gen_E, smul_smul, Units.mul_inv, one_smul]
  · rw [← op_mul, ← op_mul, ← op_smul, gen_Kinv_mul_gen_F, smul_smul, Units.inv_mul, one_smul]
  · rw [← op_mul, ← op_mul, ← op_sub, ← op_smul, ← op_sub, ← neg_sub (_ * _) (_ * _), smul_neg,
      sub_smul_gen_E_mul_gen_F_sub, neg_sub]

/-- An algebra map from `U_q(sl₂)` to its opposite that, applied twice, fixes the generators is
an involution. -/
theorem unop_unop_eq_self (φ : Uqsl2 q →ₐ[k] (Uqsl2 q)ᵐᵒᵖ)
    (h : ∀ g, (φ (φ (UqAt.gen _ 1 q g)).unop).unop = UqAt.gen _ 1 q g) (x : Uqsl2 q) :
    (φ (φ x).unop).unop = x := by
  have h' : ((AlgEquiv.opOp k (Uqsl2 q)).symm.toAlgHom.comp (AlgHom.op φ)).comp φ =
      AlgHom.id k (Uqsl2 q) := algHom_ext q h
  exact DFunLike.congr_fun h' x

end QuantumGroup.Uqsl2.Presentation
