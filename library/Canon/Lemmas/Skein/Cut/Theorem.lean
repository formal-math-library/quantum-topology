/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Cut.CapMove
import Canon.Lemmas.Skein.Cut.EndExchange
import Canon.Lemmas.Skein.Cut.ExchangeNorm
import Canon.Lemmas.Skein.Cut.Isotopy
import Canon.Lemmas.Skein.Cut.Relations
import Canon.Lemmas.Skein.Wall.Assembly
import Canon.Lemmas.Skein.Cut.CupNorm

/-!
# The cut theorem for stated skein modules

Let `j : S₁ → S` cut the oriented surface `S` along the wall curve `W` into the oriented surface
`S₁` (`Skein.IsWallCut`).  A stated tangle of `S` transverse to the wall has finitely many lifts
to `S₁`, one for every choice of states on its crossings of the wall, and its *state sum* is the
sum of the classes of its lifts in the stated skein module of `S₁`.

The state sum does not change under wall isotopy and satisfies the defining relations of the
stated skein module off the wall (`Canon/Lemmas/Skein/Cut/Isotopy.lean`,
`Canon/Lemmas/Skein/Cut/Relations.lean`).  This file shows that it does not change under the two
moves at the wall either, the cup move through the wall and the height exchange on the wall,
and concludes with the wall presentation of the stated skein module
(`Skein.StatedSkein.existsUnique_linearMap_of_wall_moves`) that the state sum is a linear map
of stated skein modules.  This is the linear map of Lê's splitting theorem, for a cut along any
wall curve.

Both moves are first brought to a normal form by wall isotopies; in the normal form the two
halves of the picture are the standard pictures of the boundary relations of the cut surface.
The cup move then follows from the values of the returning arcs and the state exchange
relation, and the height exchange from the height exchange of two consecutive ends at the
boundary, whose matrix in the states of the two ends is symmetric.

## Main statements

* `Skein.IsWallCut.finsum_lifts_eq_of_isWallCupMove`: the state sum of a cut does not change
  under the cup move through the wall.
* `Skein.IsWallCut.finsum_lifts_eq_of_isWallHeightExchange`: the state sum of a cut does not
  change under the height exchange on the wall.
* `Skein.IsWallCut.existsUnique_linearMap_finsum_lifts`: **the cut theorem**, there is exactly
  one linear map of stated skein modules which sends the class of every stated tangle
  transverse to the wall to its state sum.
-/

open scoped Manifold ContDiff Topology
open Set

universe u

namespace Skein

variable {S₁ S : Type u} [TopologicalSpace S₁] [ChartedSpace (EuclideanHalfSpace 2) S₁]
  [IsManifold (𝓡∂ 2) ∞ S₁] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o₁ : Manifold.Orientation (𝓡∂ 2) S₁}
  {o : Manifold.Orientation (𝓡∂ 2) S} {j : S₁ → S} {W : Set S}
  {R : Type*} [CommRing R] {r : Rˣ}

/-- **The state sum of a cut does not change under the cup move through the wall.**  Let `j` cut
the oriented surface `S` along the wall curve `W`, and let the stated tangle `T'` be the stated
tangle `T` with a finger pushed through the wall, both transverse to the wall.  Then the sums of
the classes of the lifts of `T` and of `T'`, in the stated skein module of the cut surface, are
equal. -/
theorem IsWallCut.finsum_lifts_eq_of_isWallCupMove [T2Space S] [T2Space S₁]
    (h : IsWallCut o₁ o j W) {T T' : StatedSurfaceTangle (𝓡∂ 2) S}
    (hT : T.IsWallTransverse W) (hT' : T'.IsWallTransverse W)
    (hm : StatedTangle.IsWallCupMove o W T T') :
    ∑ᶠ T₁ ∈ IsSplittingHom.lifts j T, StatedSkein.mk o₁ R r T₁ =
      ∑ᶠ T₁ ∈ IsSplittingHom.lifts j T', StatedSkein.mk o₁ R r T₁ := by
  obtain ⟨ε, T₁, T₁', hε, h₁, h₁', hcap⟩ := hm.exists_isWallCapMove h.isWallCurve hT hT'
  rw [h.finsum_lifts_eq_of_isWallIsotopic (R := R) (r := r) h₁,
    h.finsum_lifts_eq_of_isWallIsotopic (R := R) (r := r) h₁']
  exact h.finsum_lifts_eq_of_isWallCapMove hε h₁.isWallTransverse_right
    h₁'.isWallTransverse_right hcap

/-- **The state sum of a cut does not change under the height exchange on the wall.**  Let `j`
cut the oriented surface `S` along the wall curve `W`, and let the stated tangle `T'` be the
stated tangle `T` with the heights of two consecutive crossings of the wall exchanged, both
transverse to the wall.  Then the sums of the classes of the lifts of `T` and of `T'`, in the
stated skein module of the cut surface, are equal. -/
theorem IsWallCut.finsum_lifts_eq_of_isWallHeightExchange [T2Space S] [T2Space S₁]
    (h : IsWallCut o₁ o j W) {T T' : StatedSurfaceTangle (𝓡∂ 2) S}
    (hT : T.IsWallTransverse W) (hT' : T'.IsWallTransverse W)
    (hm : StatedTangle.IsWallHeightExchange o W T T') :
    ∑ᶠ T₁ ∈ IsSplittingHom.lifts j T, StatedSkein.mk o₁ R r T₁ =
      ∑ᶠ T₁ ∈ IsSplittingHom.lifts j T', StatedSkein.mk o₁ R r T₁ := by
  obtain ⟨T₁, T₁', h₁, h₁', hex⟩ := hm.exists_isWallEndExchange hT hT'
  rw [h.finsum_lifts_eq_of_isWallIsotopic (R := R) (r := r) h₁,
    h.finsum_lifts_eq_of_isWallIsotopic (R := R) (r := r) h₁']
  exact h.finsum_lifts_eq_of_isWallEndExchange h₁.isWallTransverse_right
    h₁'.isWallTransverse_right hex

/-- **The cut theorem.**  Let `j` cut the oriented surface `S` along the wall curve `W` into the
oriented surface `S₁`.  Then there is exactly one `R`-linear map from the stated skein module of
`S` to the stated skein module of `S₁` that sends the class of every stated tangle transverse to
`W` to the sum of the classes of its lifts. -/
theorem IsWallCut.existsUnique_linearMap_finsum_lifts [T2Space S] [SecondCountableTopology S]
    [T2Space S₁] (h : IsWallCut o₁ o j W) :
    ∃! θ : StatedSkein o R r →ₗ[R] StatedSkein o₁ R r,
      ∀ T : StatedSurfaceTangle (𝓡∂ 2) S, T.IsWallTransverse W →
        θ (StatedSkein.mk o R r T) =
          ∑ᶠ T₁ ∈ IsSplittingHom.lifts j T, StatedSkein.mk o₁ R r T₁ :=
  StatedSkein.existsUnique_linearMap_of_wall_moves (by simp) o h.isWallCurve R r
    (fun T => ∑ᶠ T₁ ∈ IsSplittingHom.lifts j T, StatedSkein.mk o₁ R r T₁)
    (fun _ _ hTT' => h.finsum_lifts_eq_of_isWallIsotopic hTT')
    (fun _ _ hT hT' hm => h.finsum_lifts_eq_of_isWallCupMove hT hT' hm)
    (fun _ _ hT hT' hm => h.finsum_lifts_eq_of_isWallHeightExchange hT hT' hm)
    (fun _ _ _ hp hA hB ht => h.finsum_lifts_skeinTriple hp hA hB ht)
    (fun _ _ hT hT' ht => h.finsum_lifts_trivialLoop hT hT' ht)
    (fun _ _ hT hT' ht => h.finsum_lifts_trivialArc hT hT' ht)
    (fun _ _ hT hT' ht => h.finsum_lifts_trivialArc_eq_zero hT hT' ht)
    (fun _ _ _ h₁ h₂ h₃ ht => h.finsum_lifts_stateExchange h₁ h₂ h₃ ht)

end Skein
