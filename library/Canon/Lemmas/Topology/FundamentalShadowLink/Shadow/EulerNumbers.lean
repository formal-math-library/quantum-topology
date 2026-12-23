/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Bordism.EulerContractible
import Canon.Lemmas.Manifold.CircleProdEuler
import Canon.Lemmas.FurtherNotions.BranchedCover.Circles
import Canon.Lemmas.SingularHomology.RationalRank
import Canon.Lemmas.Topology.FundamentalShadowLink.Shadow.LinkArcs

/-!
# Euler characteristics of regions

The Euler characteristic of a region of a simple polyhedron depends only on its homotopy type.  It
is `1` for a disc or an open arc and `0` for an annulus.  The components of a fundamental shadow
link are circles, so the annuli along them have the Euler characteristic `0`.

## Main results

* `SimplePolyhedron.eulerChar_congr`: homotopy equivalent spaces.
* `SimplePolyhedron.eulerChar_of_contractible`: contractible spaces.
* `FundamentalShadowLink.nonempty_homeomorph_circle`: the components of the link.
* `FundamentalShadowLink.eulerChar_component_prod`: the annuli along them.
-/

open AlgebraicTopology Set Topology

open scoped ContinuousMap

namespace SimplePolyhedron

/-- The Euler characteristic is that of integral homology. -/
theorem eulerChar_eq (Y : Type) [TopologicalSpace Y] : eulerChar Y = eulerCharacteristic Y := by
  refine finsum_congr fun k => congrArg₂ _ (by simp) (congrArg _ ?_)
  rw [← finrank_homology_rat_eq_bettiNumber]
  exact (((singularHomologyFunctor (ModuleCat.{0} ℚ) k).mapIso
    (ULift.moduleEquiv (R := ℚ) (M := ℚ)).toModuleIso).app
      (TopCat.of Y)).toLinearEquiv.finrank_eq.symm

variable {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]

/-- Homotopy equivalent spaces have the same Euler characteristic. -/
theorem eulerChar_congr (e : Y ≃ₕ Z) : eulerChar Y = eulerChar Z := by
  rw [eulerChar_eq, eulerChar_eq, eulerCharacteristic_eq_of_homotopyEquiv e]

/-- The Euler characteristic of a contractible space is `1`. -/
theorem eulerChar_of_contractible [ContractibleSpace Y] : eulerChar Y = 1 :=
  (eulerChar_eq Y).trans (BordismB.eulerCharacteristic_eq_one_of_contractibleSpace Y)

/-- The Euler characteristic of an annulus is `0`. -/
theorem eulerChar_prod_of_circle [ContractibleSpace Z] (e : Y ≃ₜ Circle) :
    eulerChar (Y × Z) = 0 := by
  rw [eulerChar_congr (e.prodCongr (Homeomorph.refl Z)).toHomotopyEquiv, eulerChar_eq]
  exact (Manifold.eulerCharacteristic_circle_prod_eq_zero isHomologyFinite_of_contractibleSpace).2

end SimplePolyhedron

namespace FundamentalShadowLink

variable {g : ℕ} (D : FundamentalShadowLink g)

/-- **The components of the link are circles.** -/
theorem nonempty_homeomorph_circle (l : ConnectedComponents D.link) :
    Nonempty ((ConnectedComponents.mk ⁻¹' {l} : Set D.link) ≃ₜ Circle) := by
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe l
  rw [connectedComponents_preimage_singleton]
  have := D.t2Space_space
  have := D.compactSpace_link
  have : CompactSpace (connectedComponent x) :=
    isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
  have : ConnectedSpace (connectedComponent x) :=
    isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  obtain ⟨m, ⟨e⟩⟩ := FurtherNotions.exists_homeomorph_fin_prod_circle (Y := connectedComponent x)
    fun y => by
      obtain ⟨G, hG, hy⟩ := D.exists_isOpenEmbedding_link y
      have h : ∀ t, G t ∈ connectedComponent x := fun t => connectedComponent_eq y.2 ▸
        (isPreconnected_range hG.continuous).subset_connectedComponent hy (mem_range_self t)
      refine ⟨codRestrict G _ h, ⟨hG.isEmbedding.codRestrict _ h, ?_⟩, ?_⟩
      · rw [range_codRestrict]
        exact hG.isOpen_range.preimage continuous_subtype_val
      · rwa [range_codRestrict]
  have : Subsingleton (Fin m) := ⟨fun i j => by
    simpa using PreconnectedSpace.constant inferInstance
      (continuous_fst.comp e.symm.continuous) (x := e (i, 1)) (y := e (j, 1))⟩
  have := uniqueOfSubsingleton (e.symm ⟨x, mem_connectedComponent⟩).1
  exact ⟨e.symm.trans (Homeomorph.uniqueProd _ _)⟩

/-- The annulus along a component of the link has the Euler characteristic `0`. -/
theorem eulerChar_component_prod (l : ConnectedComponents D.link) :
    SimplePolyhedron.eulerChar ((ConnectedComponents.mk ⁻¹' {l} : Set D.link) × Ioo (0 : ℝ) 1) =
      0 := by
  obtain ⟨e⟩ := D.nonempty_homeomorph_circle l
  have : ContractibleSpace (Ioo (0 : ℝ) 1) :=
    (convex_Ioo 0 1).contractibleSpace (nonempty_Ioo.2 one_pos)
  exact SimplePolyhedron.eulerChar_prod_of_circle e

end FundamentalShadowLink
