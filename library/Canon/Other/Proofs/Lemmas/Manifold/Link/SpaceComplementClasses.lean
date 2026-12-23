import Canon.Other.Proofs.Lemmas.Knot.Wirtinger.PointAtInfinity
import Canon.Other.Proofs.Lemmas.Manifold.Link.LinkingCocycle

/-!
# Cycles of the complement of a link in space

The point at infinity does not change the first homology of the complement of a link, so a cycle
of the complement in space on which every linking cocycle vanishes bounds there.

## Main results

* `Canon.Link.exists_boundary_eq_of_linkingCocycle_complementMap_eq_zero`
-/

noncomputable section

open Set

namespace Canon.Link

variable (L : Link)

local instance : PathConnectedSpace ↥L.complement :=
  isPathConnected_iff_pathConnectedSpace.1 L.isPathConnected_complement

local instance : PathConnectedSpace ↥(L.sphereImage)ᶜ := L.pathConnectedSpace_compl_sphereImage

/-- The inclusion of the complement in space into that in the sphere is injective on first
homology. -/
theorem injective_singularHomologyMap_complementMap :
    Function.Injective (singularHomologyMap 1 L.complementMap) := by
  obtain ⟨x⟩ := L.isPathConnected_complement.nonempty.to_subtype
  refine (injective_iff_map_eq_zero _).2 fun c hc => ?_
  obtain ⟨a, rfl⟩ := (Hurewicz.hurewiczIso x).toLinearEquiv.surjective c
  change singularHomologyMap 1 L.complementMap ((Hurewicz.toHomology x).hom a) = 0 at hc
  rw [Hurewicz.toHomology_naturality] at hc
  have h0 : AbelianizedFundamentalGroup.map L.complementMap x a = 0 :=
    (Hurewicz.hurewiczIso (L.complementMap x)).toLinearEquiv.map_eq_zero_iff.1 hc
  let e := (MulEquiv.ofBijective _ (L.bijective_map_complementMap x)).abelianizationCongr
  have ha : a = 0 := (MulEquiv.toAdditive e).map_eq_zero_iff.1 h0
  rw [ha]
  exact map_zero _

/-- A cycle of the complement in space on which every linking cocycle vanishes bounds there. -/
theorem exists_boundary_eq_of_linkingCocycle_complementMap_eq_zero
    {z : singularChains ↥L.complement 1} (hz : singularBoundary _ 0 z = 0)
    (h : ∀ i, evalChain (L.linkingCocycle i) (pushChain L.complementMap 1 z) = 0) :
    ∃ w, singularBoundary _ 1 w = z := by
  obtain ⟨w, hw⟩ := L.exists_boundary_eq_of_linkingCocycle_eq_zero
    ⟨_, pushChain_mem_reducedCycles L.complementMap (n := 1) hz⟩ h
  refine (cycleClass_eq_zero_iff ⟨z, hz⟩).1
    (L.injective_singularHomologyMap_complementMap ?_)
  rw [map_zero, singularHomologyMap_cycleClass L.complementMap ⟨z, hz⟩
    (pushChain_mem_reducedCycles L.complementMap (n := 1) hz)]
  exact (cycleClass_eq_zero_iff _).2 ⟨w, hw⟩

end Canon.Link

end
