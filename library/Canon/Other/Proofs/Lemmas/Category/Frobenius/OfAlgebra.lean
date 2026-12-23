/-
Frobenius algebras from algebras with a functional.
-/
import Canon.Other.Proofs.Category.Frobenius.Basic
import Canon.Other.Proofs.Lemmas.Category.Frobenius.Comonoid

/-!
# Frobenius algebras from Frobenius triples

An algebra with a Frobenius triple `(φ, e)` is a Frobenius object in modules, with comultiplication
`a ↦ (a ⊗ 1) e` and counit `φ`.
-/

universe u

open CategoryTheory MonoidalCategory TensorProduct

namespace Canon

variable {k A : Type u} [CommRing k] [Ring A] [Algebra k A]

/-- The Frobenius algebra of a Frobenius triple. -/
noncomputable def FrobeniusAlgebra.ofTriple (h : FrobeniusTriple k A) : FrobeniusAlgebra k :=
  letI := algebraMonObj k A
  letI := h.comonObj_o
  { X := ModuleCat.of k A
    isFrobenius := ⟨h.comul_right_mul_eq, h.comul_left_mul_eq⟩ }

end Canon
