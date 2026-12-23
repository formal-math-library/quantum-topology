/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Kirby.SurgeryMeridian
import Canon.Lemmas.Checks.Proofs.IntegralDehnSurgery

/-!
# The exterior of a link in the result of surgery, and oriented Dehn surgery

`Kirby.IsSurgeryExterior` exhibits an oriented 3-manifold as the boundary of the 4-ball with handles
along a tube of a framed link, by a map of the exterior of the link, and
`Manifold3.IsOrientedDehnSurgery` glues solid tori to the complement of a link.  Along a tube that
preserves orientation the first is the second with all coefficients `0 / 1`, for the framings given
by the parallels of the tube.

## Main results

* `SharedLemmasB.SurgeryExteriors.exists_isSurgeryExterior_iff`: the comparison.
-/

open Metric
open scoped Manifold ContDiff

namespace SharedLemmasB.SurgeryExteriors

variable {n : ℕ} {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- **Surgery along a tube is the oriented Dehn surgery with coefficients `0 / 1`**: a map of the
exterior of the link exhibits an oriented 3-manifold as the result of surgery along the tube `T`
exactly when the parallels of `T` have the framings as linking numbers with the components and the
manifold is obtained by the oriented Dehn surgery along `T` with all coefficients `0 / 1`. -/
theorem exists_isSurgeryExterior_iff {T : Knot.Tube L.toLink}
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3)) :
    (∃ g, Kirby.IsSurgeryExterior L T M o g) ↔
      (∀ i, (T.corePair i).sphereLinkingNumber 0 1 = L.framing i) ∧
        Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => 0) (fun _ => 1)
          o := by
  constructor
  · rintro ⟨g, hlk, ⟨h, hh⟩, h1, h2⟩
    have hs := (Checks.IntegralDehnSurgery.isSurgeryManifold_iff (M := M) (o := o) hT).1
      ⟨inferInstance, T, hlk, h, g, hh, h1, h2⟩
    exact ⟨hlk, by simpa only [hlk, sub_self] using hs⟩
  · rintro ⟨hlk, hs⟩
    obtain ⟨h, g, hh, h1, h2⟩ := Kirby.Trace.exists_homeomorph_boundary_of_isOrientedDehnSurgery hs
    exact ⟨g, hlk, ⟨h, hh⟩, h1, h2⟩

end SharedLemmasB.SurgeryExteriors
