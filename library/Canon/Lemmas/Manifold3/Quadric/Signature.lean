/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold3.Quadric.CupSquare
import Canon.Lemmas.Manifold3.Quadric.RankOne
import Canon.Lemmas.AlgebraicTopology.RankOneCupForm
import Canon.Lemmas.Manifold.SignaturePointValue
import Canon.Lemmas.Manifold.SignatureExistsUnique
import Canon.Lemmas.Bordism.FundamentalCycleExists

/-!
# The signature of the disc bundle of the quadric

The disc bundle `|b| ≤ 1/8` of the quadric `z₁² + z₂² + z₃² = 1` in `ℂ³`, the disc bundle of the
tangent bundle of the sphere, is a compact 4-manifold bounded by real projective three-space.
Its second homology relative to the boundary has rank one
(`Manifold3.Quadric.exists_zsmul_homologousRel`) and, for the complex orientation, a relative
cocycle has cup square `-2` on a fundamental cycle
(`Manifold3.Quadric.exists_relativeCocycle_cup_eq`), so the intersection form has signature `-1`
(`AlgebraicTopology.sigPos_sub_sigNeg_eq_neg_one`).

With the bordism `Manifold3.Quadric.exists_bordism` and the spin boundary
`Manifold3.Quadric.exists_isBoundaryOf` this gives real projective three-space a Rokhlin
invariant `-1` modulo `16` for its orientation as the boundary.

## Main results

* `Manifold3.Quadric.isSignature`: the signature of the disc bundle is `-1`.
-/

open Module AlgebraicTopology
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold3

namespace Quadric

variable {o : Manifold.Orientation (𝓡 3) (SphereQuotient Quaternion.signSubgroup)}
  (W : BordismB (BordismB.ClosedOrientedManifold.empty 3)
    { carrier := SphereQuotient Quaternion.signSubgroup, orientation := o })
  (j : W.carrier → Space)

/-- **The signature of the disc bundle is `-1`.**  The relative second homology of the disc
bundle has rank one, and a relative cocycle has cup square `-2` on a fundamental cycle. -/
theorem isSignature (hj : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ j)
    (hinj : Function.Injective j)
    (hr : Set.range j = {x : Space | x.val.2 0 ^ 2 + x.val.2 1 ^ 2 + x.val.2 2 ^ 2 ≤ 1 / 64})
    (ho : ∀ w : W.carrier, W.orientation.PreservesAt Space.orientation j w)
    (hint : ∀ w : W.carrier, (𝓡∂ 4).IsInteriorPoint w ↔
      (j w).val.2 0 ^ 2 + (j w).val.2 1 ^ 2 + (j w).val.2 2 ^ 2 < 1 / 64) :
    Manifold.IsSignature 1 W.orientation (-1) := by
  obtain ⟨z, hz⟩ := BordismB.exists_isFundamentalCycle W
  obtain ⟨Q, hQ⟩ := Manifold.IntersectionForm.exists_quadraticForm_of_boundary_mem
    (X := W.carrier) (S := (𝓡∂ 4).boundary W.carrier) (m := 2 * 1) (z := z) hz.2.1
  obtain ⟨g, hg, hgen⟩ := exists_zsmul_homologousRel W j hj.continuous hinj hr
  obtain ⟨κ, hκ⟩ := exists_relativeCocycle_cup_eq W j hj hinj hr ho hint hz
  exact Manifold.isSignature_iff_exists_sigPos_sub_sigNeg.2 ⟨z, Q, hz, hQ,
    (sigPos_sub_sigNeg_eq_neg_one Q hQ g hg hgen κ (hκ.trans_lt (by norm_num))).symm⟩

end Quadric

end Manifold3
