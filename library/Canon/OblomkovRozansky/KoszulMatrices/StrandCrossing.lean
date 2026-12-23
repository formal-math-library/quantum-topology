/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.OblomkovRozansky.Convolution
import Canon.OblomkovRozansky.KoszulMatrices.KnorrerValue
import Canon.OblomkovRozansky.KoszulMatrices.StrandCrossing.ReducedCrossing

/-!
# The crossings of a braid on several strands

## Main definitions

* `FurtherTheory.strandCrossing i s`: the crossing of a generator or of its inverse.
* `FurtherTheory.crossingProduct w`: the product of the crossings of a word.
-/

noncomputable section

open CategoryTheory MatrixFactorization OblomkovRozansky FurtherNotions.KnorrerMatrix

namespace FurtherTheory

variable {n : ℕ}

/-- The crossings `C_±^(i) = Ind_{i,i+1}(C_±)` of the strands `i` and `i + 1`: `C_+^(i)` for `σ_i`,
at `true`, and `C_-^(i)` for its inverse, at `false`.  The functor `Ind_{i,i+1}` of the full spaces,
made with the direct image, gives the same:
`FurtherNotions.OblomkovRozansky.nonempty_strandCrossing_iso_fullInd`.  Made with any other character
for which the straight strands go to the straight strands, the crossings give the sheaves of braids
as well: `FurtherNotions.OblomkovRozansky.braid_to_sheaf_fullInclusion`.  `C_-^(i)` is the twist of
`C_+^(i)` by `⟨-χ_i, χ_{i+1}⟩` and inverse to it: `FurtherTheory.strandCrossing_twist_inverse`.

They are `Φ_n(Ind(C_±))` for the factorization `C_+` on the reduced space of two strands of the
Koszul matrix `[g₂₁ y₁₂ / Δ | g₁₁ (x₁₁ - x₂₂) + g₂₁ x₁₂]`, and for `C_- = C_+⟨-χ₁, χ₂⟩`.

See more: oblomkov-rozansky-knot-homology-sheaves p.67
See more: oblomkov-rozansky-knot-homology-sheaves p.68
See more: oblomkov-rozansky-knot-homology-sheaves p.20; the crossings at `g = 1`
See more: oblomkov-rozansky-knot-homology-sheaves p.78; the action of `T_sc`
Convention: `T_sc` acts as on p.78 (`\sha` is empty, p.2), whose columns and signs are those of p.67 exchanged (proved). So `1` here is the product of all `θ` there: with the factor `(qt)^(-1)` it has degree `q³t` for n = 2, `q^(n(n-1)+1) t` for n strands. The columns of p.67 factor `-Tr(X Ad_g Y)`. On p.20 `T_sc` acts in another way, with no factor at `g = 1`: that action is the one of `braidSheafComplex`. -/
def strandCrossing (i : Fin (n - 1)) (s : Bool) :
    MixedFactorization (configurationSpace n 2) (potential n) :=
  let K := if s then reducedCrossing else
    (characterTwist ((copyEntry _ 0 0)⁻¹ * copyEntry _ 1 1)
      (mul_mem (copyEntry_inv_mem _ _) (copyEntry_mem _ _))).obj reducedCrossing
  (degreeShift (n * (n - 1) + 1) 1).obj ((knorrerFunctor n).obj
    ((inclusionFunctor (a := i) (r := 2) (by omega)).obj ((Quotient.functor _).obj K))).as

/-- The product `C_{ε₁}^(i₁) ⋆ ⋯ ⋆ C_{ε_ℓ}^(i_ℓ)` of the crossings of a word
`σ_{i₁}^ε₁ ⋯ σ_{i_ℓ}^ε_ℓ`.  It is the factorization `C_β` of the braid `β` of the word: the classes
of these products are the values of a homomorphism of the braid group, by
`OblomkovRozansky.exists_monoidHom_crossingProduct`.

See more: oblomkov-rozansky-knot-homology-sheaves p.68
Convention: The product is bracketed to the right; it is associative up to isomorphism. The empty word has the unit `C_∥` of p.77: the product of all `θ` there, of degree `q²` for n = 2 and `q^(n(n-1))` for n strands, is `1` here. All words of a braid have isomorphic products (proved). -/
def crossingProduct :
    List (Fin (n - 1) × Bool) → MixedFactorization (configurationSpace n 2) (potential n)
  | [] => (degreeShift (n * (n - 1)) 0).obj (straightStrands n)
  | [a] => strandCrossing a.1 a.2
  | a :: b :: w => convolutionObj (strandCrossing a.1 a.2) (crossingProduct (b :: w))

end FurtherTheory

end
