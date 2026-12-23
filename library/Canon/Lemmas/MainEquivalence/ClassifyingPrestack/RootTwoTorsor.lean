import Canon.Lemmas.AffineGroup.Torsor.LiftTrivialisation
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# The torsor of square roots of two

The field `ℚ(√2)` is a torsor over `ℚ` under the group of square roots of unity, which changes the
sign of `√2`.  It has no section.

## Main definitions and results

* `MainEquivalence.rootTwoTorsor`: the torsor.
* `MainEquivalence.isEmpty_trivialisation_rootTwoTorsor`: it is not trivial.
-/

open TensorProduct HopfAlgebra RightComodule QuadraticAlgebra

noncomputable section

namespace MainEquivalence

/-- The functions on the square roots of unity. -/
abbrev signFunctions : Type :=
  AddMonoidAlgebra ℚ (ZMod 2)

/-- The function `-1 ↦ -1` on the square roots of unity. -/
abbrev signFunction : signFunctions :=
  AddMonoidAlgebra.single 1 1

/-- Its square is one. -/
theorem signFunction_mul_self : signFunction * signFunction = 1 := by
  rw [signFunction, AddMonoidAlgebra.single_mul_single, mul_one, show (1 + 1 : ZMod 2) = 0 from rfl,
    AddMonoidAlgebra.one_def]

/-- The field of `√2`. -/
abbrev rootTwoField : Type :=
  QuadraticAlgebra ℚ 2 0

/-- The square roots of unity change the sign of `√2`. -/
def rootTwoCoaction : rootTwoField →ₐ[ℚ] rootTwoField ⊗[ℚ] signFunctions :=
  QuadraticAlgebra.lift ⟨ω ⊗ₜ signFunction, by
    rw [Algebra.TensorProduct.tmul_mul_tmul, signFunction_mul_self, omega_mul_omega_eq_add,
      zero_smul, zero_smul, add_zero, add_zero]
    exact (TensorProduct.smul_tmul' (2 : ℚ) (1 : rootTwoField) (1 : signFunctions)).symm⟩

/-- The root goes to the root times the sign. -/
theorem rootTwoCoaction_omega : rootTwoCoaction ω = ω ⊗ₜ signFunction := by
  simp [rootTwoCoaction]

/-- Two changes of sign are the change by the product. -/
theorem rootTwoCoaction_coassoc :
    TensorProduct.assoc ℚ rootTwoField signFunctions signFunctions ∘ₗ
        rootTwoCoaction.toLinearMap.rTensor signFunctions ∘ₗ rootTwoCoaction.toLinearMap =
      (Coalgebra.comul (R := ℚ) (A := signFunctions)).lTensor rootTwoField ∘ₗ
        rootTwoCoaction.toLinearMap := by
  refine congrArg AlgHom.toLinearMap (QuadraticAlgebra.algHom_ext (f :=
    (Algebra.TensorProduct.assoc ℚ ℚ ℚ rootTwoField signFunctions signFunctions).toAlgHom.comp
      ((Algebra.TensorProduct.map rootTwoCoaction (AlgHom.id ℚ signFunctions)).comp
        rootTwoCoaction)) (g := (Algebra.TensorProduct.map (AlgHom.id ℚ rootTwoField)
          (Bialgebra.comulAlgHom ℚ signFunctions)).comp rootTwoCoaction) ?_)
  simp [rootTwoCoaction_omega]

/-- The root of unity `1` changes nothing. -/
theorem rootTwoCoaction_counit :
    TensorProduct.rid ℚ rootTwoField ∘ₗ
        (Coalgebra.counit (R := ℚ) (A := signFunctions)).lTensor rootTwoField ∘ₗ
          rootTwoCoaction.toLinearMap = LinearMap.id := by
  refine congrArg AlgHom.toLinearMap (QuadraticAlgebra.algHom_ext (f :=
    (Algebra.TensorProduct.rid ℚ ℚ rootTwoField).toAlgHom.comp
      ((Algebra.TensorProduct.map (AlgHom.id ℚ rootTwoField)
        (Bialgebra.counitAlgHom ℚ signFunctions)).comp rootTwoCoaction))
          (g := AlgHom.id ℚ rootTwoField) ?_)
  simp [rootTwoCoaction_omega]

/-- The comodule of functions on the square roots of two. -/
def rootTwoComodule : RightComodule ℚ signFunctions rootTwoField :=
  .ofAlgHom rootTwoCoaction rootTwoCoaction_coassoc rootTwoCoaction_counit

/-- The changes of sign are maps of algebras. -/
theorem isAlgebraCoaction_rootTwo : rootTwoComodule.IsAlgebraCoaction :=
  isAlgebraCoaction_ofAlgHom _ _

/-- They fix the rational numbers. -/
theorem isInvariantOver_rootTwo : rootTwoComodule.IsInvariantOver ℚ := fun r => by
  rw [mem_invariants]
  exact rootTwoCoaction.commutes r

/-- The square roots of unity permute the square roots of two simply transitively. -/
theorem surjective_relShear_rootTwo :
    Function.Surjective (isAlgebraCoaction_rootTwo.relShear isInvariantOver_rootTwo) := by
  intro z
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | add x y hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, map_add _ a b⟩
  | tmul a h =>
    induction h using AddMonoidAlgebra.induction_linear with
    | zero => exact ⟨0, by rw [map_zero, tmul_zero]⟩
    | add x y hx hy =>
      obtain ⟨b, hb⟩ := hx
      obtain ⟨c, hc⟩ := hy
      exact ⟨b + c, by rw [map_add, hb, hc, tmul_add]⟩
    | single i r =>
      have h : i = 0 ∨ i = 1 := by revert i; decide
      obtain rfl | rfl := h
      · refine ⟨(r • a) ⊗ₜ 1, ?_⟩
        rw [IsAlgebraCoaction.relShear_tmul, isAlgebraCoaction_rootTwo.coact_one, mul_one]
        rw [smul_tmul, AddMonoidAlgebra.one_def, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      · refine ⟨((r / 2) • (a * ω)) ⊗ₜ ω, ?_⟩
        rw [IsAlgebraCoaction.relShear_tmul]
        change _ * rootTwoCoaction ω = _
        rw [rootTwoCoaction_omega, Algebra.TensorProduct.tmul_mul_tmul, one_mul, smul_mul_assoc,
          mul_assoc, omega_mul_omega_eq_add, zero_smul, add_zero, mul_smul_comm, mul_one, smul_smul,
          div_mul_cancel₀ r two_ne_zero, smul_tmul, AddMonoidAlgebra.smul_single, smul_eq_mul,
          mul_one]

/-- The square roots of two are a torsor. -/
theorem isTorsor_rootTwo : isAlgebraCoaction_rootTwo.IsTorsor ℚ where
  isInvariantOver := isInvariantOver_rootTwo
  faithfullyFlat := inferInstance
  bijective_relShear := by
    refine ⟨?_, surjective_relShear_rootTwo⟩
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f :=
      (isAlgebraCoaction_rootTwo.relShear isInvariantOver_rootTwo).toLinearMap) ?_).2
        surjective_relShear_rootTwo
    rw [Module.finrank_tensorProduct, Module.finrank_tensorProduct, QuadraticAlgebra.finrank_eq_two]
    exact congrArg (2 * ·) (Module.finrank_eq_card_basis (AddMonoidAlgebra.basis (ZMod 2) ℚ)).symm

/-- **The torsor of square roots of two.** -/
def rootTwoTorsor : AffineTorsor ℚ signFunctions ℚ where
  A := rootTwoField
  coaction := rootTwoComodule
  isAlgebraCoaction := isAlgebraCoaction_rootTwo
  isTorsor := isTorsor_rootTwo

/-- There is no rational square root of two. -/
theorem isEmpty_algHom_rootTwoField : IsEmpty (rootTwoField →ₐ[ℚ] ℚ) := ⟨fun s => by
  have h : s ω * s ω = 2 := by
    rw [← map_mul, omega_mul_omega_eq_add]
    simp
  exact irrational_sqrt_two ⟨|s ω|, by
    rw [Rat.cast_abs, ← Real.sqrt_mul_self_eq_abs, ← Rat.cast_mul, h, Rat.cast_ofNat]⟩⟩

/-- **It is not trivial.** -/
theorem isEmpty_trivialisation_rootTwoTorsor :
    IsEmpty (AffineTorsor.Hom (Algebra.ofId ℚ ℚ) (AffineTorsor.unit ℚ signFunctions)
      rootTwoTorsor) :=
  ⟨fun φ => isEmpty_algHom_rootTwoField.false (AffineTorsor.exists_section_of_hom_unit φ).choose⟩

end MainEquivalence
