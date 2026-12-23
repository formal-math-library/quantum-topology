/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.TriangleModelPresentation
import Canon.Lemmas.QuantumTrace.TriangleStateSum
import Canon.Lemmas.Skein.BigonCounitExists
import Canon.Lemmas.Skein.BigonCounitWord

/-!
# A linear form for the contraction of an ear

A triangle glued to a boundary edge of a surface is contracted, in the stated skein module, by a
linear form on the stated skein module of the triangle.  On Lê's presented algebra of the
triangle there is a linear form which sends the product of a word at the corner `1` and a word
at the corner `2` to `1` if in both words every generator has two equal signs, and to `0`
otherwise: the state sum of the triangle followed by the counit of `O_{q²}(SL(2))` on both
factors.

## Main statements

* `Skein.TriangleAlgebra.exists_linearMap_counit`: the linear form on the presented algebra of
  the triangle.
-/

open scoped TensorProduct
open QuantumGroup

noncomputable section

namespace Skein

namespace TriangleAlgebra

/-- **The counit form of the triangle.**  On Lê's presented algebra of the ideal triangle there
is a linear form which sends the product of the word with the signs `η`, `μ` in the subalgebra
of the corner `1` and the word with the signs `η'`, `μ'` in the subalgebra of the corner `2`,
with the sides exchanged, to `1` if `η = μ` and `η' = μ'`, and to `0` otherwise. -/
theorem exists_linearMap_counit (R : Type*) [CommRing R] (r : Rˣ) :
    ∃ Λ : TriangleAlgebra R r →ₗ[R] R,
      ∀ (n m : ℕ) (η μ : Fin n → ℤˣ) (η' μ' : Fin m → ℤˣ),
        Λ (cornerAlgHom R r 1 (OqSL2.signWord η μ) *
          cornerAlgHomSwap R r 2 (OqSL2.signWord η' μ')) =
        if η = μ ∧ η' = μ' then 1 else 0 := by
  obtain ⟨ε, hε⟩ := Bigon.exists_counit R r
  obtain ⟨ψ, hψ⟩ := BigonTriangle.exists_algHom_triangleAlgebra R r
  obtain ⟨Ψ, hΨ⟩ := BigonTriangle.exists_linearMap_cornerTensor_of_counit R r ε hε ψ hψ
  refine ⟨LinearMap.mul' R R ∘ₗ
    TensorProduct.map (OqSL2.counit (q := r ^ 4)).toLinearMap
      (OqSL2.counit (q := r ^ 4)).toLinearMap ∘ₗ Ψ ∘ₗ ψ.toLinearMap, fun n m η μ η' μ' => ?_⟩
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    hΨ, TensorProduct.map_tmul, LinearMap.mul'_apply, AlgHom.toLinearMap_apply,
    AlgHom.toLinearMap_apply, OqSL2.counit_signWord, OqSL2.counit_signWord]
  by_cases h1 : η = μ <;> by_cases h2 : η' = μ' <;> simp [h1, h2]

end TriangleAlgebra

end Skein
