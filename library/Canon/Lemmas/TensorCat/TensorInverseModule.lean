/-
Tensor inverses of modules over a commutative ring are Mathlib's invertible modules.
-/
import Canon.Lemmas.CategoryTheory.TensorInverse
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.RingTheory.PicardGroup

/-!
# Tensor inverses of modules

In Mathlib's terms alone: in the monoidal category of modules over a commutative ring `R`, a
module has a two-sided inverse for the tensor product exactly when it satisfies Mathlib's
`Module.Invertible`, which asks that the contraction `Mᵛ ⊗[R] M → R` be bijective.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory TensorProduct

universe u

/-- A module over a commutative ring has a two-sided inverse for the tensor product, up to
isomorphism, exactly when it is invertible in Mathlib's sense: the contraction of its dual
against it is bijective. -/
theorem moduleCat_exists_tensorInverse_iff (R : Type u) [CommRing R] (M : ModuleCat.{u} R) :
    (∃ N : ModuleCat.{u} R, Nonempty (M ⊗ N ≅ 𝟙_ (ModuleCat.{u} R)) ∧
      Nonempty (N ⊗ M ≅ 𝟙_ (ModuleCat.{u} R))) ↔ Module.Invertible R M := by
  constructor
  · rintro ⟨N, ⟨e⟩, -⟩
    have e' : (M : Type u) ⊗[R] (N : Type u) ≃ₗ[R] R := e.toLinearEquiv
    exact Module.Invertible.left e'
  · intro h
    let e : Module.Dual R M ⊗[R] M ≃ₗ[R] R := Module.Invertible.linearEquiv R M
    refine ⟨ModuleCat.of R (Module.Dual R M), ⟨?_⟩, ⟨?_⟩⟩
    · exact LinearEquiv.toModuleIso (X₁ := (M : Type u) ⊗[R] Module.Dual R M) (X₂ := R)
        (TensorProduct.comm R M (Module.Dual R M) ≪≫ₗ e)
    · exact LinearEquiv.toModuleIso (X₁ := Module.Dual R M ⊗[R] (M : Type u)) (X₂ := R) e

end TensorCat
