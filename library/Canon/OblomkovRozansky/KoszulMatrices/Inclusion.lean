/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.Block.StrandProduct

/-!
# The inclusion functor

A factorization for some consecutive strands becomes one for all strands, with straight strands on
both sides.

## Main definitions

* `FurtherTheory.parabolicPushForward`: the push-forward from a parabolic subgroup.
* `FurtherTheory.inclusionFunctor`: the inclusion functor.
-/

noncomputable section

open CategoryTheory MatrixFactorization MatrixFactorization.BorelSpace OblomkovRozansky

namespace FurtherTheory

/-- The push-forward along the inclusion of `𝔟 × P × 𝔫` in the reduced space `𝔟 × G × 𝔫`, for a
parabolic subgroup `P` of block upper triangular matrices, `W̄` and its restriction.  It takes `M`
to `M̃ ⊗ K(g₋₋)`, the exterior powers over `M` on a generator `θ_lk` for each entry `g_lk` below the
blocks.  The differential is `D̃ + d + d⁻`: `D̃` extends that of `M`, `d` multiplies with
`∑ g_lk θ_lk`, and `d⁻` lowers the degree.  Every factorization with a differential of this form is
isomorphic to the push-forward: `FurtherTheory.nonempty_pushForward_obj_iso_iff`.

Convention: As in the Koszul matrices of p.14, the `g_lk` multiply and `1` is invariant. So the homology of `d` is in the top degree, not in degree 0 as on p.44: the direct image, right adjoint to the restriction, is the same up to a character and the parity (proved). `F` is a multiple of `W̄`, such as `W̄` or `-W̄`, and `b` numbers the blocks; `P_k` has two (proved). The product is determined up to isomorphism. It is chosen by the formula of p.60; all maps lift uniquely, and every such choice gives the same functor (proved).

The direct image is the same up to a character:
`FurtherNotions.OblomkovRozansky.nonempty_pushForward_iso`.  This one takes the trivial line on the
Borel subgroup to an object that the Knörrer functor carries to the unit (p. 65), up to a character
of the scalings: `FurtherNotions.OblomkovRozansky.exists_convolution_leftAdjoint`.

See more: oblomkov-rozansky-knot-homology-sheaves p.60; the formula
See more: oblomkov-rozansky-knot-homology-sheaves p.59
See more: oblomkov-rozansky-knot-homology-sheaves p.14; the Koszul matrices
See more: oblomkov-rozansky-knot-homology-sheaves p.44; the construction -/
def parabolicPushForward {n : ℕ} {F : (reducedSpace n).Point → ℂ} (hF : F ∈ ℂ ∙ reducedPotential n)
    {b : Fin n → ℕ} (hb : Monotone b) :
    LargeHomotopyCategory (parabolicSpace b hb) (fun z => F ((parabolicInclusion b hb).toFun z))
      (split := false) ⥤ LargeHomotopyCategory (reducedSpace n) F (split := false) where
  obj := pushObj hF hb
  map := pushMap hF
  map_id _ := pushMap_eq _ (by simp)
  map_comp _ _ := pushMap_eq _ (by simp)

variable {a r n : ℕ}

/-- The inclusion functor `Ind_{k…m}(F) = ind_{k,m}(C_∥ ⊠ F ⊠ C_∥)` on the reduced spaces, for the
`r` strands from `k = a + 1` to `m = a + r` of `n`.  Here `ind_{k,m}` is the push-forward from the
parabolic subgroup of the three blocks, and `C_∥` that of the trivial line from the Borel subgroup.

Convention: p.67 gets the functor on the reduced spaces from `Ind_{k…m}` by the Knörrer functor. Here the formula `ind_{k,m}(C_∥ ⊠ F ⊠ C_∥)`, which p.67 has on the full spaces, is the definition, with `𝔟 × P × 𝔫` in place of `𝒳₂(P)`. The potential is `-W̄`, to which `W` restricts, for `W̄ = Tr(X Ad_g Y)` (p.48). `ind_{k,m}` is the left adjoint of the restriction, not the direct image of p.44, which is the right adjoint: so `1` is invariant, as in the rows `[g_lk | β]` of the unit (p.67), the value for no strands, and the homology is in the top degree. The right adjoint differs by a character and the parity (proved).

The Knörrer functors carry it to the functor `Ind_{k…m}` of the full spaces, with the direct image
and the character for which `C_∥` goes to `C_∥`, as on p. 68:
`FurtherNotions.OblomkovRozansky.nonempty_sliceKnorrer_inclusion_iso_fullInd`.  On the reduced spaces,
too, the direct image with this character gives the same functor:
`FurtherNotions.OblomkovRozansky.nonempty_inclusionFunctor_iso_directInd`. Without the character `C_∥`
does not go to `C_∥` if there are other strands:
`FurtherNotions.OblomkovRozansky.isEmpty_push_straight`.  It is `j_* Π^*`, as on p. 70:
`FurtherTheory.nonempty_inclusionFunctor_iso`.

See more: oblomkov-rozansky-knot-homology-sheaves p.67; the formula
See more: oblomkov-rozansky-knot-homology-sheaves p.70
See more: oblomkov-rozansky-knot-homology-sheaves p.59; the push-forward -/
def inclusionFunctor (h : a + r ≤ n) :
    LargeHomotopyCategory (reducedSpace r) (fun z => -reducedPotential r z) (split := false) ⥤
      LargeHomotopyCategory (reducedSpace n) (fun z => -reducedPotential n z) (split := false) :=
  blockProduct h (fun m => (parabolicPushForward neg_reducedPotential_mem_span
      Fin.val_strictMono.monotone).obj ((Quotient.functor _).obj (borelLine m))) ⋙
    parabolicPushForward neg_reducedPotential_mem_span (monotone_threeBlocks a r)

end FurtherTheory
