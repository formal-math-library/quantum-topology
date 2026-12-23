import Canon.CategoryTheory.Sites.SGA4
import Canon.CategoryTheory.Sites.SGA4.Sanity
import Mathlib.Topology.Category.TopCat.Opens
import Mathlib.Topology.UnitInterval

namespace NT.Witnesses.CategoryTheory.Sites.SGA4

open _root_.CategoryTheory _root_.CategoryTheory.Limits TopologicalSpace

universe u

/-- The site of open subsets of the real line `ℝ`, with open coverings (Milne §5, p. 38). -/
def realLineSite : Site (Opens ℝ) :=
  SitesSGA4Sanity.opensSite ℝ

/-- A continuous map `f : X → Y` of spaces gives a continuous map of sites from the site
of open sets of `X` to that of `Y`, the functor being `U ↦ f⁻¹ U` (Milne §5, p. 39). -/
theorem isContinuousMapOfSites_opensMap {X Y : TopCat.{u}} (f : X ⟶ Y) :
    (Opens.map f).IsContinuousMapOfSites (Opens.pretopology Y).toPrecoverage
      (Opens.pretopology X).toPrecoverage where
  map_isPullback := by
    intro U R _ V Z W i _ g p₁ p₂ h
    refine IsPullback.of_isLimit' ⟨Subsingleton.elim _ _⟩ <| PullbackCone.IsLimit.mk _
      (fun s => homOfLE fun x hx =>
        (h.lift (homOfLE inf_le_left) (homOfLE inf_le_right) (Subsingleton.elim _ _)).le
          (show f x ∈ Z ⊓ V from ⟨s.fst.le hx, s.snd.le hx⟩))
      (fun _ => Subsingleton.elim _ _) (fun _ => Subsingleton.elim _ _)
      (fun _ _ _ _ => Subsingleton.elim _ _)
  map_mem := by
    intro U R hR x hx
    obtain ⟨V, g, hg, hxV⟩ := hR (f x) hx
    exact ⟨(Opens.map f).obj V, (Opens.map f).map g, Presieve.map.of hg, hxV⟩

/-- The inclusion of the unit interval `[0, 1]` into the real line, as a map of spaces. -/
def unitIntervalIncl : TopCat.of unitInterval ⟶ TopCat.of ℝ :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

/-- The continuous map of sites from the open sets of `[0, 1]` to the open sets of `ℝ` given by
`U ↦ U ∩ [0, 1]`, the preimage under the inclusion (Milne §5, p. 39). -/
theorem iccSites :
    (Opens.map unitIntervalIncl).IsContinuousMapOfSites
      (Opens.pretopology (TopCat.of ℝ)).toPrecoverage
      (Opens.pretopology (TopCat.of unitInterval)).toPrecoverage :=
  isContinuousMapOfSites_opensMap unitIntervalIncl

end NT.Witnesses.CategoryTheory.Sites.SGA4

