/-
The relative second homology of the disc bundle of the quadric has rank one.
-/
import Canon.Bordism.Empty
import Canon.Lemmas.AlgebraicTopology.RetractRank
import Canon.Lemmas.Bordism.ExtendedThreeManifold
import Canon.Lemmas.Bordism.OutEndEmbedding
import Canon.Lemmas.Manifold.SpherePointCocycle
import Canon.Lemmas.Manifold.SphereTriangulation
import Canon.Lemmas.Manifold3.ProjectiveCycles
import Canon.Lemmas.Manifold3.Quadric.Retraction
import Canon.Lemmas.Manifold3.SphereQuotient

/-!
# The relative second homology of the disc bundle of the quadric has rank one

Let `W` be a bordism from the empty manifold to real projective three-space, and let `j` be an
injective continuous map of `W` to the thickened quadric `Manifold3.Quadric.Space` whose image
is the disc bundle `|b| ≤ 1/8` of the two-sphere `b = 0`.  Then there is a singular `2`-cycle
`g` of `W` such that a nonzero multiple of every singular `2`-chain of `W` with boundary in
the boundary of `W` is homologous, relative to the boundary, to a multiple of `g`.

The cycle `g` is the image of a fundamental cycle of the two-sphere under a section of the
deformation retraction of the disc bundle onto its zero section.  The boundary of `W` is the
image of projective space under the outgoing end, an embedding, and a nonzero multiple of
every `1`-cycle of projective space bounds; every `2`-cycle of the sphere is, up to a boundary
and a nonzero factor, a multiple of the fundamental cycle.

## Main results

* `Manifold3.Quadric.exists_zsmul_homologousRel_zeroSection`: the zero section generates.
* `Manifold3.Quadric.exists_zsmul_homologousRel`: the relative second homology of the disc
  bundle has rank one.
-/

open AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3

namespace Quadric

variable {o : Manifold.Orientation (𝓡 3) (SphereQuotient Quaternion.signSubgroup)}
  (W : BordismB (BordismB.ClosedOrientedManifold.empty 3)
    { carrier := SphereQuotient Quaternion.signSubgroup, orientation := o })
  (j : W.carrier → Space)

/-- A section of the zero section is determined by that. -/
theorem eq_of_zeroSection (hinj : Function.Injective j)
    {s s' : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, W.carrier)}
    (hs : ∀ x, (j (s x)).val = ((x : EuclideanSpace ℝ (Fin 3)), 0))
    (hs' : ∀ x, (j (s' x)).val = ((x : EuclideanSpace ℝ (Fin 3)), 0)) : s = s' :=
  ContinuousMap.ext fun x => hinj (Space.val_injective ((hs x).trans (hs' x).symm))

/-- **The zero section generates.**  For the zero section `s` of the disc bundle a nonzero
multiple of every relative `2`-cycle is homologous, relative to the boundary, to a multiple of
the image of the sphere. -/
theorem exists_zsmul_homologousRel_zeroSection (hj : Continuous j) (hinj : Function.Injective j)
    (hr : Set.range j = {x : Space | x.val.2 0 ^ 2 + x.val.2 1 ^ 2 + x.val.2 2 ^ 2 ≤ 1 / 64})
    {s : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, W.carrier)}
    (hs : ∀ x, (j (s x)).val = ((x : EuclideanSpace ℝ (Fin 3)), 0))
    (c : singularChain W.carrier 2)
    (hc : singularChainBoundary W.carrier 2 c ∈
      singularChainsIn W.carrier ((𝓡∂ 4).boundary W.carrier) 1) :
    ∃ n k : ℤ, n ≠ 0 ∧ HomologousRel ((𝓡∂ 4).boundary W.carrier) (n • c)
      (k • singularChainPush 2 s (Manifold.sphereTriangulationOrientation 2).singularChain) := by
  obtain ⟨r, s', hs', ⟨H⟩⟩ := exists_homotopy_of_range_eq (⟨j, hj⟩ : C(W.carrier, Space)) hinj hr
  obtain rfl : s = s' := eq_of_zeroSection W j hinj hs hs'
  rw [BordismB.boundary_eq_range_outEnd W] at hc ⊢
  exact exists_zsmul_homologousRel_of_retract W.outEnd W.isEmbedding_outEnd
    (fun _ hc' => SphereQuotient.exists_boundary_eq_zsmul_signSubgroup hc') r s H _
    (fun _ he => Manifold.exists_boundary_eq_zsmul_sub_zsmul_sphere
      (Manifold.isFundamentalCycle_sphereTriangulation 2) he) c hc

/-- **The relative second homology of the disc bundle has rank one.**  Let `W` be a bordism
from the empty manifold to real projective three-space and `j` an injective continuous map of
`W` to the thickened quadric whose image is the disc bundle `|b|² ≤ 1/64`.  Then there is a
singular `2`-cycle `g` of `W` such that for every singular `2`-chain `c` of `W` with boundary
carried by the boundary of `W` there are integers `n ≠ 0` and `k` with `n • c` homologous to
`k • g` relative to the boundary of `W`. -/
theorem exists_zsmul_homologousRel (hj : Continuous j) (hinj : Function.Injective j)
    (hr : Set.range j = {x : Space | x.val.2 0 ^ 2 + x.val.2 1 ^ 2 + x.val.2 2 ^ 2 ≤ 1 / 64}) :
    ∃ g : singularChain W.carrier 2, singularChainBoundary W.carrier 2 g = 0 ∧
      ∀ c : singularChain W.carrier 2,
        singularChainBoundary W.carrier 2 c ∈
          singularChainsIn W.carrier ((𝓡∂ 4).boundary W.carrier) 1 →
        ∃ n k : ℤ, n ≠ 0 ∧ HomologousRel ((𝓡∂ 4).boundary W.carrier) (n • c) (k • g) := by
  obtain ⟨r, s, hs, -⟩ := exists_homotopy_of_range_eq (⟨j, hj⟩ : C(W.carrier, Space)) hinj hr
  refine ⟨singularChainPush 2 s (Manifold.sphereTriangulationOrientation 2).singularChain, ?_,
    exists_zsmul_homologousRel_zeroSection W j hj hinj hr hs⟩
  rw [singularChainBoundary_singularChainPush,
    (Manifold.isFundamentalCycle_sphereTriangulation 2).boundary_eq_zero, map_zero]

end Quadric

end Manifold3
