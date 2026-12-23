/-
Maps of the vertices of simplicial complexes and of their polyhedra.
-/
import Canon.Lemmas.GarsideBaxter.Polyhedron.Contiguity
import Canon.Lemmas.GarsideBaxter.Polyhedron.Covering
import Canon.Lemmas.Links2.SimplicialRealization
import Canon.Published3.SimplicialComplex.Contiguous

/-!
# Vertex maps of polyhedra

The proofs on Artin groups use maps of the vertices of complexes that need not be finite, and a
finite subcomplex has a polyhedron of weights on all those vertices. This polyhedron is the
geometric realisation, and a vertex map pushes weights forward as the map of realisations does.

## Main results

* `Published3.Links.PolyhedronMaps.coords`: the polyhedron of a finite complex.
* `Published3.Links.PolyhedronMaps.coords_map`: the map of polyhedra of a vertex map.
* `Published3.Links.PolyhedronMaps.isContiguous_eq`: contiguous vertex maps.
* `Published3.Links.PolyhedronMaps.isInvariant_iff`: actions by simplicial maps.
-/

open GarsideBaxter.Polyhedron Published2

namespace Published3.Links.PolyhedronMaps

variable {V W : Type*} {L : PreAbstractSimplicialComplex V}

/-- The weights of a point of the geometric realisation are a point of the polyhedron. -/
theorem weights_mem (x : SimplicialRealization L) : (x.1.weights : V → ℝ) ∈ carrier L :=
  mem_carrier.2 ⟨_, x.2, x.1.nonneg, fun _ => Finsupp.notMem_support_iff.1, x.1.total⟩

/-- The points of the polyhedron are the points of the geometric realisation. -/
noncomputable def coordsEquiv (L : PreAbstractSimplicialComplex V) :
    SimplicialRealization L ≃ carrier L :=
  Equiv.ofBijective (fun x => ⟨_, weights_mem x⟩) <| by
    refine ⟨fun x y h => Subtype.ext (Convexity.StdSimplex.ext
      (DFunLike.coe_injective (congrArg Subtype.val h))), fun z => ?_⟩
    obtain ⟨σ, hσ, h⟩ := mem_carrier.1 z.2
    have h0 (v : V) (hv : z.1 v ≠ 0) : v ∈ σ := by_contra fun h' => hv (h.2.1 v h')
    let x : Convexity.StdSimplex ℝ V := ⟨Finsupp.onFinset σ z.1 h0, h.1,
      (Finsupp.onFinset_sum _ fun _ => rfl).trans h.2.2⟩
    exact ⟨⟨x, (L.isRelLowerSet_faces hσ).2 (Finsupp.support_onFinset_subset (hf := h0))
      x.support_weights_nonempty⟩, rfl⟩

/-- **The polyhedron** of a finite complex is its geometric realisation, with the same weights. -/
noncomputable def coords (hL : L.faces.Finite) : SimplicialRealization L ≃ₜ carrier L :=
  have := SimplicialRealization.compactSpace hL
  Continuous.homeoOfEquivCompactToT2 (f := coordsEquiv L)
    (Continuous.subtype_mk (continuous_pi SimplicialRealization.continuous_weights) _)

section VertexMap

variable [DecidableEq W] {K : PreAbstractSimplicialComplex W} {f : V → W}

/-- **The map of polyhedra** of a vertex map is the official map of realisations. -/
theorem coords_map (hL : L.faces.Finite) (hK : K.faces.Finite) (s : Finset V)
    (hs : ∀ σ ∈ L.faces, σ ⊆ s) (hf : L.IsCombinatorial K f) (x : SimplicialRealization L) :
    coords hK (SimplicialRealization.map f hf x) = pushMap s hs f hf (coords hL x) :=
  Subtype.ext (funext fun w => SimplicialRealization.weights_map hf x (hs _ x.2) w)

/-- **Contiguity** of vertex maps is the official one. -/
theorem isContiguous_eq :
    (IsContiguous L K : (V → W) → (V → W) → Prop) = SimplicialComplex.IsContiguous L K :=
  rfl

end VertexMap

/-- **Actions.** A group action carries faces to faces when every element acts as a simplicial
map. -/
theorem isInvariant_iff {G : Type*} [Group G] [MulAction G V] [DecidableEq V] :
    IsInvariant G L ↔ ∀ g : G, L.IsCombinatorial L (g • ·) := by
  have h (g : G) (σ : Finset V) : σ.map (MulAction.toPerm g).toEmbedding = σ.image (g • ·) :=
    Finset.map_eq_image _ _
  exact ⟨fun H g σ hσ => h g σ ▸ H.map_mem g σ hσ, fun H => ⟨fun g σ hσ => h g σ ▸ H g σ hσ⟩⟩

end Published3.Links.PolyhedronMaps
