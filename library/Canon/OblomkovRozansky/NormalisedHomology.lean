/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Braid.ExponentSum
import Canon.OblomkovRozansky.BraidComplex
import Canon.OblomkovRozansky.KoszulMatrices.StrandCrossing
import Mathlib.RepresentationTheory.Rep.Basic

/-!
# The homology of a braid normalised by its writhe

Oblomkov and Rozansky index the hypercohomology spaces of a braid again by an integer that depends
on the writhe and the number of strands, and shift the weights of the first scaling.

## Main definitions

* `FurtherTheory.characterShift s V`: the weight spaces `V`, moved by the character `s`.
* `FurtherTheory.braidSheafComplex β`: the complex `S_β` of a braid, with the action of `T_sc`.
* `FurtherTheory.unshiftedHypercohomology β m ε i`: the vectors of weight `i` in `ℍ^m(β)`.
* `FurtherTheory.normalisedBraidHomology β k i j ε`: a part of `𝓗^k(β)`, with the action of `T_sc`.
-/

noncomputable section

open Braid CategoryTheory MatrixFactorization OblomkovRozansky

namespace FurtherTheory

variable {n : ℕ}

/-- The shift `χ^s V` of a space `V` with an action of a torus, given by its weight spaces: `V i`
are the vectors of weight `i`, and the shift multiplies the action by the character `s`.  So the
vectors of weight `i` are those which had the weight `i - s`, as
`FurtherTheory.characterShift_eq_of_smul_character` shows for the source's formula
`(λ, μ) (q^k t^m v) = λ^k μ^m q^k t^m ((λ, μ) v)`.

See more: oblomkov-rozansky-knot-homology-sheaves p.46
See more: oblomkov-rozansky-knot-homology-sheaves p.6 -/
def characterShift {M : Type*} [AddCommGroup M] (s : M) (V : M → ModuleCat ℂ) (i : M) :
    ModuleCat ℂ :=
  V (i - s)

/-- The complex `S_β = j_e^* (C̄_β)` of a braid on the free flag Hilbert scheme, for the product
`C̄_β` of the crossings in a word of the braid on the reduced space.  It is the image under
`closureFunctor n` of `Φ (C̄_β)`, the product `C_β` of the crossings on `𝒳_2` with another action of
`T_sc`.  All words of a braid give the same complex, up to isomorphism in the derived category:
`FurtherNotions.OblomkovRozansky.nonempty_braidSheafComplex_mk`.

Convention: a word is chosen: all words, and the product on the reduced space, give isomorphic complexes; `σ_i`: the crossing of p.67; `T_sc`, open on p.18, acts on `C_β` as on p.78, on `S_β` as on pp.20-21 (`C_+` has no factor at `g = 1`, straight strands weight 0); ratio `λ^(n(n-1)+w) μ^w`, `w` the writhe; `C_-`, the inverse of `C_+`, has the factor `(λ μ)^(-2)`, which p.20 leaves out.

This agrees with the source's definition: the complex is the pullback `j_e^*` of the product of the
crossings formed on the reduced space, where a positive crossing has no factor at `g = 1` and the
straight strands have the weight zero
(`FurtherNotions.OblomkovRozansky.nonempty_braidSheafComplex_reducedWord`), and that of the product on
`𝒳_2`, reduced afterwards (`FurtherTheory.nonempty_braidSheafComplex_sheafFunctor`).  On two strands
the complex of `σ` is the Koszul complex `[x₁₁ - x₂₂, 0]`
(`FurtherNotions.OblomkovRozansky.nonempty_braidSheafComplex_σ`).

See more: oblomkov-rozansky-knot-homology-sheaves p.18
See more: oblomkov-rozansky-knot-homology-sheaves p.68; the product of the crossings
See more: oblomkov-rozansky-knot-homology-sheaves p.20; the action of `T_sc` on the crossings -/
def braidSheafComplex (β : BraidGroup n) : PeriodicComplex n :=
  let w := Multiplicative.toAdd (BraidGroup.exponentSum n β)
  (Localization.Construction.objEquiv (stableQuasiIsos n)).symm
    ((closureFunctor n).obj ((Quotient.functor _).obj
      ((characterTwist
        ((scaleCharacter _ n 2 ^ (n * (n - 1) + w) * muCharacter _ n 2 ^ w).comp (strongProj _ n 2))
        (mul_mem (zpow_mem scaleCharacter_mem _) (zpow_mem muCharacter_mem _)).2.1).obj
          (crossingProduct (exists_braidWord β).choose))))

/-- The doubly graded space `ℍ^m(β) = ℍ(S_β ⊗ Λ^m ℬ)` of a braid `β`, by its weights for the torus
`T_sc`: the part of parity `ε` and weight `q^i.1 t^i.2`, on which `(λ, μ)` acts by `λ^i.1 μ^i.2`.
A kink of `σ_i` keeps the index `m`, and one of `σ_i⁻¹` raises it by one
(`FurtherTheory.nonempty_unshiftedHypercohomology_markov`).

This is the hypercohomology of the source's `S_β`, the pullback of the product of the crossings on
the reduced space, with its action of `T_sc`
(`FurtherNotions.OblomkovRozansky.nonempty_unshiftedHypercohomology_reducedWord`,
`FurtherTheory.nonempty_unshiftedHypercohomology_sheafFunctor`).

See more: oblomkov-rozansky-knot-homology-sheaves p.18
See more: oblomkov-rozansky-knot-homology-sheaves p.21; the weight of `ℬ`
Convention: `ℬ` is dual to the bundle with fibre `V`, as on p.6; the proof on p.18 calls that bundle itself `ℬ`. `T_sc` acts on `ℬ` with the weight `t` (p.21), which is the `m` in the second degree. A weight is minus a degree of `Hypercohomology`. Given by parts, with the parity. -/
def unshiftedHypercohomology (β : BraidGroup n) (m : ℕ) (ε : ZMod 2) (i : ℤ × ℤ) : ModuleCat ℂ :=
  ModuleCat.of ℂ (((braidSheafComplex β).tensorExteriorDual m).Hypercohomology (-i.1) (m - i.2) ε)

/-- The space `V` as a representation of the torus `T_sc` by the weight `q^a t^b`: an element
`(λ, μ)` multiplies all vectors by `λ^a μ^b`. -/
def weightRep (a b : ℤ) (V : ModuleCat.{0} ℂ) : Rep.{0} ℂ (ℂˣ × ℂˣ) :=
  Rep.of ((DistribMulAction.toModuleEnd ℂ V).comp ((zpowGroupHom a).coprod (zpowGroupHom b)))

/-- The vectors of weight `q^i t^j` and parity `ε` in the normalised space
`𝓗^k(β) = q^(-w + n) ℍ^m(β)`, for `m = (k - w + n - 1) / 2`, of a braid `β` on `n` strands of writhe
`w`, as a representation of the torus `T_sc`.  The whole space is the sum of these.  There are none
unless `m` is an integer between `0` and `n`, as `ℍ^m` is zero for `m` above `n`
(`FurtherNotions.OblomkovRozansky.subsingleton_normalisedBraidHomology`).  It is the same for conjugate
braids (`OblomkovRozansky.braidHomology_conj`).

The space `𝓗^k(β)` is the same for all braids with isotopic closures:
`FurtherNotions.OblomkovRozansky.exists_normalisedBraidHomology_iso`.  By this formula the unknot has
the series `(1 + a² t) / (q⁻¹ - q)`, which is `a` times the value on p. 21, and positive crossings
get the powers of `a` that the skein relation on p. 22 gives to negative ones.

See more: oblomkov-rozansky-knot-homology-sheaves p.7
See more: oblomkov-rozansky-knot-homology-sheaves p.20; the crossings without a factor
Convention: Zero where `(k - w + n - 1) / 2` is no integer between `0` and `n`. Given by parts, with the parity. The formula is that of pp.7 and 22; p.18 prints another. The powers of `a` on pp.21 and 22 do not follow from it, which is an inconsistency of the source. -/
def normalisedBraidHomology (β : BraidGroup n) (k i j : ℤ) (ε : ZMod 2) : Rep.{0} ℂ (ℂˣ × ℂˣ) :=
  let w := Multiplicative.toAdd (BraidGroup.exponentSum n β)
  let r := k - w + n - 1
  weightRep i j <|
    if Even r ∧ 0 ≤ r then
      characterShift (-w + n, 0) (unshiftedHypercohomology β (r / 2).toNat ε) (i, j)
    else ModuleCat.of ℂ PUnit

end FurtherTheory

end
