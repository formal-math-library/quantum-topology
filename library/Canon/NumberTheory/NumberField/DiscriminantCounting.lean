import Mathlib.Data.Set.Card
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic

open Module

namespace NumberField

/-- The number field counting function `N_n^{(r₂)}(X)`: the number of number fields `K` of degree
`n` over `ℚ`, counted up to isomorphism, with `|D_K| < X` and with exactly `r₂` complex places
(`r₂(K) = r₂`, so `r₁(K) = n − 2 r₂`).

A field up to isomorphism is the `ℚ`-isomorphism class of a finite-dimensional subfield of
`AlgebraicClosure ℚ`; the value is the `Set.ncard` of the set of these classes, which is finite by
Hermite's theorem. No field has degree `0`, so `countByDiscr 0 r₂ X = 0`; in degree `1` only `ℚ`
(discriminant `1`) is counted, once `X > 1`.

See more: Bhargava, The density of discriminants of quintic rings and fields, arXiv:1005.5578, §1
(N_n(X)) and Theorem 1 (N_5^{(i)}) (after Davenport, Heilbronn, 1971).
Catalogue: nt-def-number-field-counting-function. -/
noncomputable def countByDiscr (n r₂ : ℕ) (X : ℝ) : ℕ :=
  Set.ncard
    ((fun K : {F : IntermediateField ℚ (AlgebraicClosure ℚ) // FiniteDimensional ℚ F} =>
        {L : {F : IntermediateField ℚ (AlgebraicClosure ℚ) // FiniteDimensional ℚ F} |
          Nonempty (K.1 ≃ₐ[ℚ] L.1)}) ''
      {K : {F : IntermediateField ℚ (AlgebraicClosure ℚ) // FiniteDimensional ℚ F} |
        haveI : NumberField K.1 := @NumberField.mk _ _ inferInstance K.2
        finrank ℚ K.1 = n ∧ ((|discr K.1| : ℤ) : ℝ) < X ∧
          InfinitePlace.nrComplexPlaces K.1 = r₂})

/-- The number field counting function with prescribed Galois group, `N_n^{(r₂)}(X; G)`: the
number of number fields `K` of degree `n` over `ℚ`, counted up to isomorphism, with `|D_K| < X`,
exactly `r₂` complex places, and Galois group of the Galois closure `K̃/ℚ` equal to `G` as a
permutation group of degree `n`.

The last condition reads: for some bijection `e` from the `n` embeddings `K →ₐ[ℚ] ℚ̄` to `Fin n`,
the permutations of `Fin n` induced by the automorphisms `σ` of `ℚ̄` (acting on embeddings by
`τ ↦ σ ∘ τ`) form exactly the subgroup `G`; so `G` matters only up to conjugacy in `S_n`. For
`n = 4` and `G = ⊤` these are Bhargava's `S_4`-quartic fields. The finiteness of the counted set
(Hermite) is not claimed here.

See more: Bhargava, The density of discriminants of quintic rings and fields, arXiv:1005.5578, §1
(N_n(X)) and Theorem 1 (N_5^{(i)}) (after Davenport and Heilbronn, 1971).
Catalogue: nt-def-number-field-counting-function. -/
noncomputable def countByDiscrGal (n r₂ : ℕ) (G : Subgroup (Equiv.Perm (Fin n))) (X : ℝ) : ℕ :=
  Set.ncard
    ((fun K : {F : IntermediateField ℚ (AlgebraicClosure ℚ) // FiniteDimensional ℚ F} =>
        {L : {F : IntermediateField ℚ (AlgebraicClosure ℚ) // FiniteDimensional ℚ F} |
          Nonempty (K.1 ≃ₐ[ℚ] L.1)}) ''
      {K : {F : IntermediateField ℚ (AlgebraicClosure ℚ) // FiniteDimensional ℚ F} |
        haveI : NumberField K.1 := @NumberField.mk _ _ inferInstance K.2
        finrank ℚ K.1 = n ∧ ((|discr K.1| : ℤ) : ℝ) < X ∧
          InfinitePlace.nrComplexPlaces K.1 = r₂ ∧
          ∃ e : (K.1 →ₐ[ℚ] AlgebraicClosure ℚ) ≃ Fin n,
            {π : Equiv.Perm (Fin n) |
              ∃ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
                ∀ τ : K.1 →ₐ[ℚ] AlgebraicClosure ℚ, e (σ.toAlgHom.comp τ) = π (e τ)} =
              (G : Set (Equiv.Perm (Fin n)))})

end NumberField
