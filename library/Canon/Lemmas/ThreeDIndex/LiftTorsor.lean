/-
The lifts of a tetrahedron are a torsor under the deck transformations.
-/
import Canon.ThreeDIndex.Subordinate
import Canon.Lemmas.Hyperbolic.StructureTransport
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.PathConnected

/-!
# The lifts of a tetrahedron

The tetrahedron less its truncation triangles is convex, so the projection from hyperbolic space
lifts each of its maps into the hyperbolic manifold, and two lifts differ by exactly one deck
transformation.

## Main results

* `TuraevViro.GluedTetrahedra.Lift.existsUnique_deck`: two lifts of one tetrahedron differ by
  exactly one element of the group of the structure.
* `TuraevViro.GluedTetrahedra.Lift.nonempty_of_mem_interior`: a tetrahedron inside the interior
  has a lift through every point over one of its points.
-/

noncomputable section

open scoped Manifold Topology
open Hyperbolic

namespace TuraevViro.GluedTetrahedra

/-- The tetrahedron less its truncation triangles is convex. -/
theorem convex_puncturedTetrahedron : Convex ℝ puncturedTetrahedron := by
  intro x hx y hy s t hs ht hst
  refine ⟨convex_stdSimplex ℝ (Fin 4) hx.1 hy.1 hs ht hst, fun a => ?_⟩
  exact (convex_Iio (2 / 3 : ℝ)) (hx.2 a) (hy.2 a) hs ht hst

/-- It contains the barycentre. -/
theorem barycentre_mem_puncturedTetrahedron : (fun _ => (1 / 4 : ℝ)) ∈ puncturedTetrahedron :=
  ⟨⟨fun _ => by norm_num, by norm_num [Fin.sum_univ_four]⟩, fun _ => by norm_num⟩

/-- It is simply connected. -/
theorem simplyConnectedSpace_puncturedTetrahedron : SimplyConnectedSpace puncturedTetrahedron :=
  have : ContractibleSpace puncturedTetrahedron :=
    convex_puncturedTetrahedron.contractibleSpace ⟨_, barycentre_mem_puncturedTetrahedron⟩
  inferInstance

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  {T : GluedTetrahedra M} {S : CompleteStructure ↥((𝓡∂ 3).interior M)}

namespace Lift

/-- Two lifts of one tetrahedron lie over the same map into the interior. -/
theorem proj_map_eq {L L' : T.Lift S} (h : L'.tet = L.tet) (x : puncturedTetrahedron) :
    S.proj (L'.map x) = S.proj (L.map x) := by
  refine Subtype.ext ?_
  obtain ⟨t, f, hf⟩ := L
  obtain ⟨t', f', hf'⟩ := L'
  obtain rfl : t' = t := h
  exact (hf' x).trans (hf x).symm

/-- Two lifts of one tetrahedron differ by exactly one deck transformation. -/
theorem existsUnique_deck (L L' : T.Lift S) (h : L'.tet = L.tet) :
    ∃! γ : UpperHalfSpace ≃ᵢ UpperHalfSpace, γ ∈ S.Γ ∧ ∀ x, L'.map x = γ (L.map x) := by
  let x₀ : puncturedTetrahedron := ⟨_, barycentre_mem_puncturedTetrahedron⟩
  have hp := S.proj_isQuotientCoveringMap
  obtain ⟨γ, hγ⟩ := hp.apply_eq_iff_mem_orbit.1 (proj_map_eq h x₀)
  have : PreconnectedSpace puncturedTetrahedron :=
    Subtype.preconnectedSpace convex_puncturedTetrahedron.isPreconnected
  have heq : L'.map.toFun = fun x => (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (L.map x) := by
    refine hp.isCoveringMap.eq_of_comp_eq L'.map.continuous
      (γ.1.continuous.comp L.map.continuous) (funext fun x => ?_) x₀ hγ.symm
    refine (proj_map_eq h x).trans ?_
    exact (hp.apply_eq_iff_mem_orbit.2 ⟨γ, rfl⟩).symm
  refine ⟨γ, ⟨γ.2, congrFun heq⟩, fun δ ⟨hδ, hδx⟩ => ?_⟩
  have he : δ (L.map x₀) = γ.1 (L.map x₀) := (hδx x₀).symm.trans (congrFun heq x₀)
  have h1 : γ.1⁻¹ * δ = 1 := S.free _ (S.Γ.mul_mem (S.Γ.inv_mem γ.2) hδ) (L.map x₀) (by
    rw [IsometryEquiv.mul_apply, he, IsometryEquiv.inv_apply_self])
  exact (inv_mul_eq_one.1 h1).symm

/-- A tetrahedron whose points off the truncation triangles lie in the interior has a lift
through every point of hyperbolic space over the image of its barycentre. -/
theorem nonempty_of_mem_interior (t : T.Tet)
    (hint : ∀ x : puncturedTetrahedron,
      T.homeo (Quot.mk _ ⟨t, ⟨x.1, x.2.1, fun a _ => (x.2.2 a).le⟩⟩) ∈ (𝓡∂ 3).interior M)
    (q : UpperHalfSpace) (hq : (S.proj q : M) = T.homeo (Quot.mk _
      ⟨t, ⟨fun _ => 1 / 4, barycentre_mem_puncturedTetrahedron.1,
        fun a _ => (barycentre_mem_puncturedTetrahedron.2 a).le⟩⟩)) :
    ∃ L : T.Lift S, L.tet = t ∧ L.map ⟨_, barycentre_mem_puncturedTetrahedron⟩ = q := by
  have := simplyConnectedSpace_puncturedTetrahedron
  have : LocallyPathConnectedSpace puncturedTetrahedron :=
    convex_puncturedTetrahedron.locallyPathConnectedSpace
  let f : C(puncturedTetrahedron, ↥((𝓡∂ 3).interior M)) :=
    ⟨fun x => ⟨_, hint x⟩, Continuous.subtype_mk
      (T.homeo.continuous.comp (continuous_quot_mk.comp (continuous_sigmaMk.comp
        (Continuous.subtype_mk continuous_subtype_val _)))) _⟩
  obtain ⟨F, ⟨hF0, hF⟩, -⟩ := S.proj_isQuotientCoveringMap.isCoveringMap
    |>.existsUnique_continuousMap_lifts f ⟨_, barycentre_mem_puncturedTetrahedron⟩ q
      (Subtype.ext hq)
  exact ⟨⟨t, F, fun x => congrArg Subtype.val (congrFun hF x)⟩, rfl, hF0⟩

end Lift

end TuraevViro.GluedTetrahedra

end
