/-
The order of the boundary edges under embeddings and isotopies of surfaces.
-/
import Canon.Lemmas.Published5.StatedSkeinMap.HeightFunction
import Canon.Lemmas.Surface.PuncturedBoundary
import Canon.Surface.PuncturedBordered

/-!
# The order of the boundary edges under embeddings

An orientation-preserving embedding of surfaces with boundary keeps the order of two points of one
boundary edge.  An isotopy of embeddings keeps the order in which the boundary edges of the first
surface lie on the boundary edges of the second one, so a height function of one embedding of the
family is a height function of all of them.

## Main results

* `Published5.precedes_map`, `Published5.precedes_of_precedes_map`: an embedding keeps the order of
  two points of a boundary edge.
* `Published5.IsHeightFunction.of_isotopy`: the height functions of isotopic embeddings.
* `Published5.not_isCompact_boundaryEdge`: no boundary edge of a punctured bordered surface is
  compact.
-/

open scoped Manifold ContDiff Topology
open Set Skein

universe u

namespace Published5

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]
  {S' : Type*} [TopologicalSpace S'] [ChartedSpace (EuclideanHalfSpace 2) S']
  [IsManifold (𝓡∂ 2) ∞ S']
  {o : Manifold.Orientation (𝓡∂ 2) S} {o' : Manifold.Orientation (𝓡∂ 2) S'} {f : S → S'} {x y : S}

/-- Of two different points of a boundary edge one comes before the other. -/
theorem precedes_or_of_mem_edge [T2Space S] [SecondCountableTopology S]
    (o : Manifold.Orientation (𝓡∂ 2) S) (hx : x ∈ (𝓡∂ 2).boundary S)
    (hc : ¬ IsCompact (connectedComponentIn ((𝓡∂ 2).boundary S) x))
    (hy : y ∈ connectedComponentIn ((𝓡∂ 2).boundary S) x) (hxy : x ≠ y) :
    BoundaryPrecedes o x y ∨ BoundaryPrecedes o y x := by
  obtain ⟨e, he⟩ := exists_homeomorph_real_precedes_iff o hx hc
  rcases lt_trichotomy (e ⟨x, mem_connectedComponentIn hx⟩) (e ⟨y, hy⟩) with h | h | h
  · exact Or.inl ((he _ _).2 h)
  · exact absurd (congrArg Subtype.val (e.injective h)) hxy
  · exact Or.inr ((he _ _).2 h)

/-- An embedding keeps the order of two boundary points. -/
theorem precedes_map (h : IsMarkedEmbedding o o' ∅ ∅ f) (hxy : BoundaryPrecedes o x y) :
    BoundaryPrecedes o' (f x) (f y) := by
  obtain ⟨ψ, hψ, v, hv, w, hw, hv0, hw0, hwv, rfl, rfl⟩ := hxy
  exact ⟨f ∘ ψ, hψ.mapEmbedding h, v, hv, w, hw, hv0, hw0, hwv, rfl, rfl⟩

/-- If the images of two points of a boundary edge come one before the other on a boundary edge,
then so do the two points. -/
theorem precedes_of_precedes_map [T2Space S] [SecondCountableTopology S] [T2Space S']
    (h : IsMarkedEmbedding o o' ∅ ∅ f) (hx : x ∈ (𝓡∂ 2).boundary S)
    (hc : ¬ IsCompact (connectedComponentIn ((𝓡∂ 2).boundary S) x))
    (hc' : ¬ IsCompact (connectedComponentIn ((𝓡∂ 2).boundary S') (f x)))
    (hy : y ∈ connectedComponentIn ((𝓡∂ 2).boundary S) x)
    (hxy : BoundaryPrecedes o' (f x) (f y)) : BoundaryPrecedes o x y := by
  have hanti := BoundaryDirection.not_boundaryPrecedes_symm hc' hxy
  refine (precedes_or_of_mem_edge o hx hc hy ?_).resolve_right fun h1 => hanti (precedes_map h h1)
  rintro rfl
  exact hanti hxy

/-- No boundary edge of a punctured bordered surface is compact. -/
theorem not_isCompact_boundaryEdge {S : Type u} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    {o : Manifold.Orientation (𝓡∂ 2) S} (h : Surface.IsPuncturedBordered o) {x : S}
    (hx : x ∈ (𝓡∂ 2).boundary S) :
    ¬ IsCompact (connectedComponentIn ((𝓡∂ 2).boundary S) x) := by
  obtain ⟨K, _, _, _, oK, P, U, e, _, _, hP, -, hb, hU, -⟩ := h
  refine (Surface.forall_not_isCompact_connectedComponentIn_boundary_iff hP
    (U.isOpenEmbedding'.comp e.toHomeomorph.isOpenEmbedding) ?_).2 hb x hx
  rw [range_comp, e.toHomeomorph.surjective.range_eq, image_univ, Subtype.range_coe, hU]

/-- **Height functions of isotopic embeddings.**  A height function of the embedding at the start of
an isotopy is a height function of every embedding of the family. -/
theorem IsHeightFunction.of_isotopy [T2Space S'] [SecondCountableTopology S'] {F : ℝ → S → S'}
    (hF : Continuous fun z : ℝ × S => F z.1 z.2)
    (h : ∀ u ∈ Icc (0 : ℝ) 1, IsMarkedEmbedding o o' ∅ ∅ (F u))
    (hcirc : ∀ x ∈ (𝓡∂ 2).boundary S, ∀ y ∈ (𝓡∂ 2).boundary S,
      IsCompact (connectedComponentIn ((𝓡∂ 2).boundary S') (F 0 x)) →
        connectedComponentIn ((𝓡∂ 2).boundary S') (F 0 x) =
          connectedComponentIn ((𝓡∂ 2).boundary S') (F 0 y) →
        connectedComponentIn ((𝓡∂ 2).boundary S) x = connectedComponentIn ((𝓡∂ 2).boundary S) y)
    {φ : S × ℝ → ℝ} (hφ : IsHeightFunction o' (F 0) φ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    IsHeightFunction o' (F u) φ := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hcont : ∀ x, Continuous fun u => F u x := fun x => hF.comp (Continuous.prodMk_left x)
  -- the image of a boundary point stays on its boundary component
  have hstay : ∀ x ∈ (𝓡∂ 2).boundary S, ∀ u ∈ Icc (0 : ℝ) 1,
      F u x ∈ connectedComponentIn ((𝓡∂ 2).boundary S') (F 0 x) := fun x hx u hu =>
    (isPreconnected_Icc.image _ (hcont x).continuousOn).subset_connectedComponentIn
      ⟨0, h0, rfl⟩ (by rintro _ ⟨v, hv, rfl⟩; exact (h v hv).boundary x hx) ⟨u, hu, rfl⟩
  -- the order of the images of two points of different edges does not change
  have hord : ∀ x ∈ (𝓡∂ 2).boundary S, ∀ y ∈ (𝓡∂ 2).boundary S,
      connectedComponentIn ((𝓡∂ 2).boundary S) x ≠ connectedComponentIn ((𝓡∂ 2).boundary S) y →
      BoundaryPrecedes o' (F u x) (F u y) → BoundaryPrecedes o' (F 0 x) (F 0 y) := by
    intro x hx y hy hne hxy
    have hC : connectedComponentIn ((𝓡∂ 2).boundary S') (F 0 x) =
        connectedComponentIn ((𝓡∂ 2).boundary S') (F 0 y) := by
      rw [connectedComponentIn_eq (hstay x hx u hu), connectedComponentIn_eq (hstay y hy u hu)]
      exact connectedComponentIn_eq (mem_connectedComponentIn_of_precedes hxy).2
    obtain ⟨e, he⟩ := exists_homeomorph_real_precedes_iff o' ((h 0 h0).boundary x hx)
      fun hc => hne (hcirc x hx y hy hc hC)
    have hy' : ∀ v ∈ Icc (0 : ℝ) 1, F v y ∈ connectedComponentIn ((𝓡∂ 2).boundary S') (F 0 x) :=
      fun v hv => hC ▸ hstay y hy v hv
    have hd : Continuous fun v : Icc (0 : ℝ) 1 =>
        e ⟨F v x, hstay x hx v v.2⟩ - e ⟨F v y, hy' v v.2⟩ :=
      (e.continuous.comp (((hcont x).comp continuous_subtype_val).subtype_mk _)).sub
        (e.continuous.comp (((hcont y).comp continuous_subtype_val).subtype_mk _))
    have hnz : ∀ v : Icc (0 : ℝ) 1,
        e ⟨F v x, hstay x hx v v.2⟩ - e ⟨F v y, hy' v v.2⟩ ≠ 0 := fun v hv =>
      hne (congrArg _ ((h v v.2).injective (congrArg Subtype.val (e.injective (sub_eq_zero.1 hv)))))
    have hneg := sub_neg.2 ((he ⟨F u x, hstay x hx u hu⟩ ⟨F u y, hy' u hu⟩).1 hxy)
    refine (he ⟨F 0 x, hstay x hx 0 h0⟩ ⟨F 0 y, hy' 0 h0⟩).2
      (sub_neg.1 (lt_of_not_ge fun hge => ?_))
    obtain ⟨v, hv⟩ := mem_range_of_exists_le_of_exists_ge hd
      ⟨⟨u, hu⟩, hneg.le⟩ ⟨⟨0, h0⟩, hge⟩
    exact hnz v hv
  refine ⟨hφ.1, hφ.2.1, fun x hx y hy => ⟨(hφ.2.2 x hx y hy).1, fun hne =>
    ⟨fun hC => ?_, fun hxy => ((hφ.2.2 x hx y hy).2 hne).2 (hord x hx y hy hne hxy)⟩⟩⟩
  refine precedes_or (h u hu) hx hy hne hC fun hc => hne (hcirc x hx y hy ?_ ?_)
  · rwa [connectedComponentIn_eq (hstay x hx u hu)]
  · rw [connectedComponentIn_eq (hstay x hx u hu), connectedComponentIn_eq (hstay y hy u hu), hC]

end Published5
