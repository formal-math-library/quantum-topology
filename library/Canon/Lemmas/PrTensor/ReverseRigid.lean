/-
Bilinearity and duals for the reversed monoidal structure.
-/
import Canon.Lemmas.PrTensor.ReverseMonoidal

/-!
# Bilinearity and duals for the reversed tensor product

The reversed tensor product of a monoidal category (`PrTensorLemmas.reverseMonoidal`) is additive or
linear in each variable when the tensor product is, and it exchanges left and right duals.
-/

namespace PrTensorLemmas

open CategoryTheory MonoidalCategory

universe w v u

variable {C : Type u} [Category.{v} C] [m : MonoidalCategory C]

/-- Duals for the reversed tensor product are duals on the other side. -/
theorem nonempty_exactPairing_reverseMonoidal {X Y : C} :
    Nonempty (@ExactPairing C _ (reverseMonoidal C) X Y) ↔ Nonempty (ExactPairing Y X) :=
  ⟨fun ⟨P⟩ => ⟨@ExactPairing.mk C _ m Y X P.coevaluation' P.evaluation'
      P.evaluation_coevaluation' P.coevaluation_evaluation'⟩,
    fun ⟨P⟩ => ⟨@ExactPairing.mk C _ (reverseMonoidal C) X Y P.coevaluation' P.evaluation'
      P.evaluation_coevaluation' P.coevaluation_evaluation'⟩⟩

/-- If every object has a right dual, then every object has a left dual for the reversed tensor
product. -/
theorem nonempty_hasLeftDual_reverseMonoidal {X : C} (h : Nonempty (HasRightDual X)) :
    Nonempty (@HasLeftDual C _ (reverseMonoidal C) X) :=
  have ⟨r⟩ := h
  have ⟨P⟩ := nonempty_exactPairing_reverseMonoidal.2 ⟨r.exact⟩
  ⟨@HasLeftDual.mk C _ (reverseMonoidal C) X _ P⟩

/-- If an object has a left dual, then it has a right dual for the reversed tensor product. -/
theorem nonempty_hasRightDual_reverseMonoidal {X : C} (h : Nonempty (HasLeftDual X)) :
    Nonempty (@HasRightDual C _ (reverseMonoidal C) X) :=
  have ⟨r⟩ := h
  have ⟨P⟩ := nonempty_exactPairing_reverseMonoidal.2 ⟨r.exact⟩
  ⟨@HasRightDual.mk C _ (reverseMonoidal C) X _ P⟩

/-- A rigid category is rigid for the reversed tensor product. -/
theorem nonempty_rigidCategory_reverseMonoidal (h : Nonempty (RigidCategory C)) :
    Nonempty (@RigidCategory C _ (reverseMonoidal C)) := by
  obtain ⟨r⟩ := h
  exact ⟨@RigidCategory.mk C _ (reverseMonoidal C)
    (@RightRigidCategory.mk C _ (reverseMonoidal C) fun X =>
      (nonempty_hasRightDual_reverseMonoidal ⟨r.leftDual X⟩).some)
    (@LeftRigidCategory.mk C _ (reverseMonoidal C) fun X =>
      (nonempty_hasLeftDual_reverseMonoidal ⟨r.rightDual X⟩).some)⟩

variable [Preadditive C]

/-- The reversed tensor product is additive in each variable when the tensor product is. -/
theorem monoidalPreadditive_reverseMonoidal (h : MonoidalPreadditive C) :
    @MonoidalPreadditive C _ _ (reverseMonoidal C) :=
  @MonoidalPreadditive.mk C _ _ (reverseMonoidal C) h.zero_whiskerRight h.whiskerLeft_zero
    h.add_whiskerRight h.whiskerLeft_add

/-- The reversed tensor product is linear in each variable when the tensor product is. -/
theorem monoidalLinear_reverseMonoidal (k : Type w) [Semiring k] [Linear k C]
    (hp : MonoidalPreadditive C) (h : MonoidalLinear k C) :
    @MonoidalLinear k _ C _ _ _ (reverseMonoidal C) (monoidalPreadditive_reverseMonoidal hp) :=
  @MonoidalLinear.mk k _ C _ _ _ (reverseMonoidal C) (monoidalPreadditive_reverseMonoidal hp)
    (fun X {_ _} r f => h.smul_whiskerRight r f X) (fun r {_ _} f X => h.whiskerLeft_smul X r f)

end PrTensorLemmas
