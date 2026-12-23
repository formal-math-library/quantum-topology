import Canon.Bridge.Proofs.QHolonomic.KnotGroup
import Canon.Lemmas.Knot.CircleMap
import Canon.Lemmas.Knot.SpaceComplementGroup
import Canon.Topology.Knot.Invariant.Symmetry.KnotGroup

/-!
# The knot group in space and in the 3-sphere

`ParametrizedKnot.knotGroup` is the fundamental group of the complement of a knot in `ℝ³`, and
`Canon.knotGroup` that of the complement of a subset of the 3-sphere.  The first, for a knot of
`ℝ³`, is the second for the image of the knot in the 3-sphere.

## Main results

* `SharedLemmasB.KnotGroup.nonempty_mulEquiv_knotGroup`: the two groups are isomorphic.
-/

open Knot

namespace SharedLemmasB.KnotGroup

/-- **The group of a knot of `ℝ³` is that of its image in the 3-sphere**, at all base points. -/
theorem nonempty_mulEquiv_knotGroup (k : ParametrizedKnot) (x : k.complement)
    (y : ↥(k.toLink.toPeriodOne.sphereImage)ᶜ) :
    Nonempty (Canon.knotGroup k.toLink.toPeriodOne.sphereImage y ≃* k.knotGroup x) := by
  have hr : Set.range (k.toLink 0) = Set.range k := by
    ext p
    exact ⟨fun ⟨t, h⟩ => ⟨Circle.exp t, h⟩, fun ⟨z, h⟩ => ⟨Complex.arg z, by
      rw [ParametrizedKnot.toLink_apply, Circle.exp_arg, h]⟩⟩
  have := Link.pathConnectedSpace_complement_knot k.toLink.toSphere
  obtain ⟨z⟩ := (inferInstance : Nonempty k.toLink.toSphere.complement)
  obtain ⟨e⟩ := Knot.nonempty_mulEquiv_knotGroup (Link.IsotopicB.refl k.toLink.toSphere) z y
  have := pathConnectedSpace_compl_range k.toLink
  obtain ⟨f⟩ := nonempty_mulEquiv_fundamentalGroup_complement_toSphere k.toLink ⟨x, hr ▸ x.2⟩ z
  obtain ⟨g⟩ := FundamentalGroup.nonempty_mulEquiv_of_homeomorph
    (Homeomorph.setCongr (congrArg compl hr.symm)) x ⟨x, hr ▸ x.2⟩
  exact ⟨(e.trans f).trans g.symm⟩

end SharedLemmasB.KnotGroup
