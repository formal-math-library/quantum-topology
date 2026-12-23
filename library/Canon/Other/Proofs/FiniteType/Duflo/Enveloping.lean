import Canon.Other.Proofs.FiniteType.Duflo.SymmetricAlgebra
import Canon.Other.Proofs.Lemmas.FiniteType.Duflo.PartialDerivatives
import Canon.Other.Proofs.Lemmas.FiniteType.LieSuperalgebra.EnvelopingParity
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.CharZero.Defs

/-!
# Symmetrisation into the enveloping algebra of a Lie superalgebra

The symmetrisation map from the symmetric algebra of a Lie superalgebra into its universal
enveloping algebra.

## Main definitions

* `Canon.FiniteType.LieSuperalgebra.symmetrization`: the map `χ : S(g) → U(g)`.
-/

noncomputable section

namespace Canon.FiniteType.LieSuperalgebra

open Module

variable {K L : Type*} [Field K] [AddCommGroup L] [Module K L] (g : LieSuperalgebra K L)

/-- A product of two generators is the bracket plus the reordered product. -/
theorem toEnvelopingAlgebra_mul {i j : ZMod 2} {x y : L} (hx : x ∈ g.part i) (hy : y ∈ g.part j) :
    g.toEnvelopingAlgebra x * g.toEnvelopingAlgebra y = g.toEnvelopingAlgebra (g.bracket x y) +
      koszulSign K i j • (g.toEnvelopingAlgebra y * g.toEnvelopingAlgebra x) :=
  sub_eq_iff_eq_add.1 (g.toEnvelopingAlgebra_bracket hx hy).symm

variable [FiniteDimensional K L]

/-- The product in `U(g)` of the basis vectors of a word. -/
def wordProduct (w : List (Fin (finrank K (g.part 0)) ⊕ Fin (finrank K (g.part 1)))) :
    g.EnvelopingAlgebra :=
  (w.map fun i ↦ g.toEnvelopingAlgebra (g.homogeneousBasis i)).prod

/-- The summand of the symmetrisation at a word of basis vectors. -/
def symmetrizationTerm (a : g.SymmetricAlgebra)
    (w : List (Fin (finrank K (g.part 0)) ⊕ Fin (finrank K (g.part 1)))) : g.EnvelopingAlgebra :=
  ((w.length.factorial : K)⁻¹ * g.constantTerm (g.wordPartial w a)) • g.wordProduct w

theorem finite_support_symmetrizationTerm (a : g.SymmetricAlgebra) :
    (Function.support (g.symmetrizationTerm a)).Finite :=
  g.finite_support_wordPartial a _ fun w h ↦ by simp [symmetrizationTerm, h]

/-- The Poincaré–Birkhoff–Witt symmetrisation `χ : S(g) → U(g)`, which sends a product of `n`
vectors to the mean, with the signs of reordering, of their products in `U(g)` in all orders. It is
written as the sum over words `i₁ … iₙ` in a homogeneous basis `eᵢ` of
`1/n! (∂ᵢₙ ⋯ ∂ᵢ₁ a)(0) • eᵢ₁ ⋯ eᵢₙ`, the derivative at `i₁` acting first; only finitely many
words contribute.


-/
def symmetrization [CharZero K] : g.SymmetricAlgebra →ₗ[K] g.EnvelopingAlgebra where
  toFun a := ∑ᶠ w, g.symmetrizationTerm a w
  map_add' a b := by
    rw [← finsum_add_distrib (g.finite_support_symmetrizationTerm a)
      (g.finite_support_symmetrizationTerm b)]
    exact finsum_congr fun w ↦ by simp [symmetrizationTerm, mul_add, add_smul]
  map_smul' c a := by
    rw [RingHom.id_apply, smul_finsum' c (g.finite_support_symmetrizationTerm a)]
    exact finsum_congr fun w ↦ by simp [symmetrizationTerm, smul_smul]; ring_nf

end Canon.FiniteType.LieSuperalgebra
