import Canon.Bridge.Proofs.Manifold3.TwoSided
import Canon.Bridge.Proofs.Surface.Submanifold

/-!
# Properly embedded surfaces in the two parts of the library

`Canon.IsProperlyEmbeddedSurface` describes a surface in a 3-manifold by local bicollars and
`TopManifold.IsProperSubmanifold 3 2` by flat charts of the ambient space.  The first notion also
asks that the surface be Hausdorff and second countable; with this the two agree in every space,
and in a Hausdorff second countable space, such as a 3-manifold, they agree as they stand.

## Main results

* `Published3.Links.isProperlyEmbeddedSurface_iff_and`: the comparison in an arbitrary space.
* `Published3.Links.isProperlyEmbeddedSurface_iff`: the comparison in a 3-manifold.
-/

open Set Topology TopologicalSpace

namespace Published3.Links

variable {M : Type*} [TopologicalSpace M] {S : Set M}

/-- A subset that is the middle level of a chart to `H² × ℝ` near each of its points has local
bicollars. -/
theorem isLocallyBicollared_of_isProperSubmanifold (hS : TopManifold.IsProperSubmanifold 3 2 S) :
    Canon.IsLocallyBicollared S := by
  intro x
  obtain ⟨c, hc, hcS⟩ := hS.exists_middleLevelChart x.2
  let U : Opens M := ⟨c.source, c.open_source⟩
  have : SecondCountableTopology (EuclideanHalfSpace 2) :=
    IsEmbedding.subtypeVal.isInducing.secondCountableTopology
  have : T2Space (EuclideanHalfSpace 2) := IsEmbedding.subtypeVal.t2Space
  have : T2Space U := c.isOpenEmbedding_restrict.isEmbedding.t2Space
  have : SecondCountableTopology U := c.secondCountableTopology_source
  let T : Set U := Subtype.val ⁻¹' S
  have hT : Canon.IsProperlyEmbeddedSurface T := by
    refine Canon.isProperlyEmbeddedSurface_of_charts (hS.2.1.preimage continuous_subtype_val)
      fun p hp => ?_
    exact ⟨(U.openPartialHomeomorphSubtypeCoe ⟨p⟩).trans c, ⟨mem_univ p, p.2⟩,
      fun y hy => hcS y hy.2⟩
  obtain ⟨V, hV, hxV, k, hk, hk0⟩ := hT.isLocallyBicollared ⟨⟨x, hc⟩, x.2⟩
  let j : T → S := fun y => ⟨y.1.1, y.2⟩
  have hj : IsOpenEmbedding j := by
    refine ⟨⟨⟨?_⟩, fun y z h => Subtype.ext (Subtype.ext (congrArg (fun s : S => (s : M)) h))⟩, ?_⟩
    · rw [instTopologicalSpaceSubtype, instTopologicalSpaceSubtype, induced_compose,
        instTopologicalSpaceSubtype, induced_compose]
      rfl
    · have : range j = Subtype.val ⁻¹' c.source := by
        ext s
        exact ⟨fun ⟨y, hy⟩ => hy ▸ y.1.2, fun hs => ⟨⟨⟨s, hs⟩, s.2⟩, rfl⟩⟩
      exact this ▸ c.open_source.preimage continuous_subtype_val
  let e : V ≃ₜ j '' V := (hj.isEmbedding.homeomorphImage V)
  refine ⟨j '' V, hj.isOpenMap V hV, ⟨_, hxV, rfl⟩, fun p => (k (e.symm p.1, p.2)).1,
    U.isOpen.isOpenEmbedding_subtypeVal.comp
      (hk.comp (e.symm.prodCongr (Homeomorph.refl _)).isOpenEmbedding), fun u => ?_⟩
  show (k (e.symm u, _)).1 = _
  rw [hk0]
  exact congrArg (fun p : j '' V => ((p : S) : M)) (e.apply_symm_apply u)

/-- **Properly embedded surfaces in any space.** The properly embedded surfaces are the proper
`2`-dimensional submanifolds that are Hausdorff and second countable. -/
theorem isProperlyEmbeddedSurface_iff_and :
    Canon.IsProperlyEmbeddedSurface S ↔
      TopManifold.IsProperSubmanifold 3 2 S ∧ T2Space S ∧ SecondCountableTopology S := by
  refine ⟨fun h => ⟨h.isProperSubmanifold, h.isSurface.t2Space, h.isSurface.secondCountable⟩,
    fun ⟨h, hT, hC⟩ => ?_⟩
  have hb := isLocallyBicollared_of_isProperSubmanifold h
  have hs : Canon.IsTopologicalManifoldWithBoundary 2 S := ⟨hT, hC, h.exists_surfaceChart⟩
  exact ⟨h.2.1, hs, hb.image_manifoldBoundary_eq hs, hb⟩

/-- **Properly embedded surfaces in a 3-manifold.** In a Hausdorff second countable space the
properly embedded surfaces are the proper `2`-dimensional submanifolds. -/
theorem isProperlyEmbeddedSurface_iff [T2Space M] [SecondCountableTopology M] :
    Canon.IsProperlyEmbeddedSurface S ↔ TopManifold.IsProperSubmanifold 3 2 S :=
  isProperlyEmbeddedSurface_iff_and.trans
    ⟨fun h => h.1, fun h => ⟨h, inferInstance, inferInstance⟩⟩

end Published3.Links
