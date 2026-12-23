import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

/-!
# Common extensions of fields

Two extensions of a field have a common algebraically closed extension.

## Main result

* `IsField.exists_common_extension`
-/

universe u

open scoped TensorProduct

/-- **Two extensions of a field** have a common algebraically closed extension. -/
theorem IsField.exists_common_extension {k A B : Type u} [Field k] [CommRing A] [Algebra k A]
    [CommRing B] [Algebra k B] (hA : IsField A) (hB : IsField B) :
    ∃ (Ω : Type u) (_ : Field Ω) (_ : Algebra k Ω) (_ : IsAlgClosed Ω) (_ : A →ₐ[k] Ω)
      (_ : B →ₐ[k] Ω), True := by
  let _ : Field A := hA.toField
  let _ : Field B := hB.toField
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (A ⊗[k] B)
  let _ := Ideal.Quotient.field m
  let g := (IsScalarTower.toAlgHom k (A ⊗[k] B ⧸ m) (AlgebraicClosure (A ⊗[k] B ⧸ m))).comp
    (Ideal.Quotient.mkₐ k m)
  exact ⟨AlgebraicClosure (A ⊗[k] B ⧸ m), inferInstance, inferInstance, inferInstance,
    g.comp Algebra.TensorProduct.includeLeft, g.comp Algebra.TensorProduct.includeRight, trivial⟩
