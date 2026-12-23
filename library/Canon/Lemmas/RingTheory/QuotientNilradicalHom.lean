/-
Algebra maps from the quotient of a ring by its nilradical to a reduced ring.
-/
import Mathlib.RingTheory.Nilpotent.Lemmas
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Nilpotent.Basic

/-!
# Maps out of the quotient by the nilradical

An algebra map to a reduced ring kills the nilpotent elements, so the algebra maps from `A` to a
reduced algebra `B` are the algebra maps from `A ⧸ nilradical A` to `B`.

* `Ideal.quotientNilradicalAlgHomEquiv`: the bijection.
-/

namespace Ideal

variable (k A B : Type*) [CommRing k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]

/-- The algebra maps from the quotient of `A` by its nilradical to a reduced algebra `B`
correspond to the algebra maps from `A` to `B`, by composition with the quotient map. -/
noncomputable def quotientNilradicalAlgHomEquiv [IsReduced B] :
    ((A ⧸ nilradical A) →ₐ[k] B) ≃ (A →ₐ[k] B) where
  toFun φ := φ.comp (Ideal.Quotient.mkₐ k (nilradical A))
  invFun ψ := Ideal.Quotient.liftₐ (nilradical A) ψ fun a ha =>
    ((mem_nilradical.1 ha).map ψ).eq_zero
  left_inv φ := by
    apply Ideal.Quotient.algHom_ext
    ext a
    rfl
  right_inv ψ := by
    ext a
    rfl

/-- The map corresponding to `φ` is `φ` after the quotient map. -/
theorem quotientNilradicalAlgHomEquiv_apply [IsReduced B] (φ : (A ⧸ nilradical A) →ₐ[k] B)
    (a : A) : quotientNilradicalAlgHomEquiv k A B φ a = φ (Ideal.Quotient.mk _ a) :=
  rfl

end Ideal
