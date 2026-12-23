/-
The levels of a tower of polyhedral cuts.
-/
import Canon.Bridge.Proofs.Manifold3.Pattern.BoundaryLeft
import Canon.Bridge.Proofs.Manifold3.Pattern.ComponentMarking
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.BandCut

/-!
# Levels of polyhedral cuts

A level is a polyhedral 3-manifold with a polyhedral cusp part, its sides and the graph of the rims
of earlier cuts. It has towers if, over every fine enough triangulation and every graph of traces
that adds nothing essential in the cusps to a given one, the marked complex has a tower of cuts.

## Main definitions

* `Manifold3.Hyperbolisation.IsTowerLevel A C L P`: cusp part `C`, sides `L`, old rims `P`.
* `Manifold3.Hyperbolisation.IsNormalCut A C L S`: the surface meets lifted cusps as cuts ask.
* `Manifold3.Hyperbolisation.IsBandCut A S A'`: the projection cuts `A` along `S`.
* `Manifold3.Hyperbolisation.HasTowers A C L P`.
-/

open Set Function Topology Geometry Geometry.SimplicialComplex TopManifold Canon
open scoped Pointwise

namespace Manifold3.Hyperbolisation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
/-- The boundary of a subset of a vector space, in the vector space. -/
def setBoundary (A : Set E) : Set E := Subtype.val '' boundary 3 A

omit [NormedSpace ℝ E] in
/-- The closure of the boundary outside the cusp part. -/
def outerBoundary (A C : Set E) : Set E := closure (setBoundary A \ C)

omit [NormedSpace ℝ E] in
/-- The sides after a cut: the old ones and the pieces of the rim in the cusps that miss them. -/
def newSides (C L S : Set E) : Set E :=
  L ∪ {x ∈ S ∩ C | Disjoint (connectedComponentIn (S ∩ C) x) L}

/-- A polyhedral manifold with cusp part `C`, sides `L` and old rims `P`. -/
structure IsTowerLevel (A C L P : Set E) : Prop where
  isCompactPolyhedron : IsCompactPolyhedron A
  isManifold : IsTopologicalManifold 3 A
  cusp : IsCompactPolyhedron C
  cusp_subset : C ⊆ setBoundary A
  sides : IsCompactPolyhedron L
  sides_subset : L ⊆ C
  graph : IsPolyhedralGraph P
  graph_subset : P ⊆ setBoundary A
  sides_subset_graph : L ⊆ P
  frontier_subset : C ∩ outerBoundary A C ⊆ P

omit [NormedSpace ℝ E] in
/-- The surface `S` meets the lifts of the cusp part as a cut of a marked manifold does, and no
piece beside it is a product. -/
structure IsNormalCut (A C L S : Set E) : Prop where
  rim_frontier : S ∩ C ∩ outerBoundary A C ⊆ L
  once : ∀ (W : Type) [TopologicalSpace W] (p : W → A), Canon.IsUniversalCover p →
    ∀ u v : W, IsPreconnected (connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' S)) u ∩
      connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' C)) v)
  span : ∀ (W : Type) [TopologicalSpace W] (p : W → A), Canon.IsUniversalCover p →
    ∀ w ∈ p ⁻¹' (Subtype.val ⁻¹' S ∩ Subtype.val ⁻¹' C),
      Disjoint (connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' S ∩ Subtype.val ⁻¹' C)) w)
          (p ⁻¹' (Subtype.val ⁻¹' L ∪ closure (boundary 3 A \ Subtype.val ⁻¹' C))) ∨
        ∃ a b, connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' S ∩ Subtype.val ⁻¹' C)) w ∩
              p ⁻¹' (Subtype.val ⁻¹' L) = {a, b} ∧
          connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' L)) a ≠
            connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' L)) b
  noAnnulus : ∀ (W : Type) [TopologicalSpace W] (p : W → A), Canon.IsUniversalCover p →
    ∀ g : Canon.deckTransformations p, g ≠ 1 → ∀ e v : W, (p e : E) ∈ S → (p v : E) ∈ C →
      g • connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' S)) e =
        connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' S)) e →
      g • connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' C)) v =
        connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' C)) v →
      (connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' S)) e ∩
        connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' C)) v).Nonempty
  /-- An arc of the rim in the cusps stays one without the sides; if it misses them it lies over
  a new side and is not compact. -/
  rim_arc : ∀ (W : Type) [TopologicalSpace W] (p : W → A), Canon.IsUniversalCover p →
    ∀ w ∈ p ⁻¹' (Subtype.val ⁻¹' S ∩ Subtype.val ⁻¹' C),
      let Z := connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' S ∩ Subtype.val ⁻¹' C)) w
      IsPreconnected (Z \ p ⁻¹' (Subtype.val ⁻¹' L)) ∧
        (Disjoint Z (p ⁻¹' (Subtype.val ⁻¹' L)) →
          Disjoint (connectedComponentIn (Subtype.val ⁻¹' S ∩ Subtype.val ⁻¹' C) (p w))
            (Subtype.val ⁻¹' L) ∧ ¬ IsCompact Z)
  /-- What a lifted cusp component leaves in a piece is connected off the patterned part.  If it is
  crossed there, it is a rectangle: compact, with at most two crossing arcs and two sides, and with
  an end in the patterned part if it has just one crossing arc. -/
  crossing : ∀ (W : Type) [TopologicalSpace W] (p : W → A), Canon.IsUniversalCover p →
    ∀ u w : W, (p u : E) ∉ S → (p w : E) ∈ C →
      let P := connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' C)) w
      let R := connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' S)ᶜ) u
      let Q := (P ∩ R) \ p ⁻¹' (closure (boundary 3 A \ Subtype.val ⁻¹' C))
      let E' := P ∩ closure R ∩ p ⁻¹' (Subtype.val ⁻¹' S)
      let T := P ∩ closure R ∩ p ⁻¹' (Subtype.val ⁻¹' L)
      IsPreconnected Q ∧
        ((T ∩ p ⁻¹' (Subtype.val ⁻¹' S)).Nonempty →
          IsCompact (P ∩ closure R) ∧
          (∀ z ∈ E', ¬ Disjoint
            (connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' S ∩ Subtype.val ⁻¹' C)) z)
            (p ⁻¹' (Subtype.val ⁻¹' L))) ∧
          (∀ a ∈ E', ∀ b ∈ E', ∀ z ∈ E', b ∈ connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' S)) a ∨
            z ∈ connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' S)) a ∨
              z ∈ connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' S)) b) ∧
          (∀ a ∈ E', E' ⊆ connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' S)) a →
            (closure Q ∩ p ⁻¹' (closure (boundary 3 A \ Subtype.val ⁻¹' C) \
              (Subtype.val ⁻¹' L ∪ Subtype.val ⁻¹' S))).Nonempty) ∧
          ∀ a ∈ T, ∀ b ∈ T, ∀ z ∈ T, b ∈ connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' L)) a ∨
            z ∈ connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' L)) a ∨
              z ∈ connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' L)) b)
  /-- The cusp part is a subsurface: near a point of its frontier what is outside is connected. -/
  outside_connected :
    ∀ x ∈ (Subtype.val ⁻¹' C ∩ closure (boundary 3 A \ Subtype.val ⁻¹' C) : Set A),
      ∀ U ∈ 𝓝 x, ∃ N ∈ 𝓝 x, N ⊆ U ∧
        IsPreconnected (N ∩ (boundary 3 A \ Subtype.val ⁻¹' C))
  /-- A non-compact lifted cusp component meets the patterned part only in sides. -/
  cusp_sides : ∀ (W : Type) [TopologicalSpace W] (p : W → A), Canon.IsUniversalCover p →
    ∀ w ∈ p ⁻¹' (Subtype.val ⁻¹' C),
      ¬ IsCompact (connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' C)) w) →
      connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' C)) w ∩
          p ⁻¹' (closure (boundary 3 A \ Subtype.val ⁻¹' C)) ⊆
        p ⁻¹' (Subtype.val ⁻¹' L)
  strips : ∀ (W : Type) [TopologicalSpace W] (p : W → A), Canon.IsUniversalCover p →
    ∀ g : Canon.deckTransformations p, g ≠ 1 → ∀ v w : W, (p v : E) ∉ S → (p w : E) ∈ C →
      w ∈ closure (connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' S)ᶜ) v) →
      g • connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' S)ᶜ) v =
        connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' S)ᶜ) v →
      g • connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' C)) w =
        connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' C)) w →
      let Q := connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' C)) w
      let R := connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' S)ᶜ) v
      let s := Q ∩ closure R ∩ p ⁻¹' (Subtype.val ⁻¹' newSides C L S)
      (s = ∅ ∧ Q ⊆ closure R) ∨
        ∃ a ∈ s, ∃ b ∈ s, connectedComponentIn s a ≠ connectedComponentIn s b ∧
          s = connectedComponentIn s a ∪ connectedComponentIn s b ∧
          MulAction.stabilizer (Canon.deckTransformations p) R ⊓
              MulAction.stabilizer (Canon.deckTransformations p) Q ≤
            MulAction.stabilizer (Canon.deckTransformations p) (connectedComponentIn s a) ⊓
              MulAction.stabilizer (Canon.deckTransformations p) (connectedComponentIn s b) ∧
          IsCyclic ↥(MulAction.stabilizer (Canon.deckTransformations p) R ⊓
              MulAction.stabilizer (Canon.deckTransformations p) Q)
  hyperbolic : ∃ V : Set E, V.Finite ∧ V ⊆ S ∩ outerBoundary A C ∧
    ∀ (W : Type) [TopologicalSpace W] (p : W → A), Canon.IsUniversalCover p →
      ∀ e : W, (p e : E) ∈ S →
        let Q := connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' S)) e
        (∃ a b : Canon.deckTransformations p, a • Q = Q ∧ b • Q = Q ∧
          ∀ m n : ℕ, m ≠ 0 → n ≠ 0 → ¬ Commute (a ^ m) (b ^ n)) ∨
        3 ≤ (Q ∩ p ⁻¹' (Subtype.val ⁻¹' V)).encard
  noProduct : ∀ (W : Type) [TopologicalSpace W] (p : W → A), Canon.IsUniversalCover p →
    ∀ e v : W, (p e : E) ∈ S → (p v : E) ∉ S →
      (closure (connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' S)ᶜ) v) ∩
        connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' S)) e).Nonempty →
      (MulAction.stabilizer (Canon.deckTransformations p)
          (connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' S)) e)).relIndex
          (MulAction.stabilizer (Canon.deckTransformations p)
            (connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' S)ᶜ) v)) = 0 ∨
        (connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' S)ᶜ) v ∩
          p ⁻¹' (boundary 3 A \ Subtype.val ⁻¹' C)).Nonempty

/-- The projection of a polyhedron in one dimension more cuts `A` along `S`. -/
structure IsBandCut (A S : Set E) (A' : Set (E × ℝ)) : Prop where
  isCompactPolyhedron : IsCompactPolyhedron A'
  isManifold : IsTopologicalManifold 3 A'
  injOn : ∀ C ⊆ A', Convex ℝ C → InjOn Prod.fst C
  preimage_graph : ∀ P, IsPolyhedralGraph P → IsPolyhedralGraph (A' ∩ Prod.fst ⁻¹' P)
  preimage_polyhedron : ∀ C, IsCompactPolyhedron C → IsCompactPolyhedron (A' ∩ Prod.fst ⁻¹' C)
  mapsTo : MapsTo Prod.fst A' A
  surface_subset : S ⊆ A
  isSplitting : IsSplitting mapsTo.restrict (Subtype.val ⁻¹' S)
    {p | p.1.1 ∈ S ∧ p.1.2 = 0} {p | p.1.1 ∈ S ∧ p.1.2 = 1}

/-- Over every fine enough triangulation of `A`, every union of edges that contains a given
graph and adds to it in the cusps only points of the sides, and the left sides of every orientation
of the tetrahedra, there is a tower of cuts. -/
def HasTowers (A C L P : Set E) : Prop :=
  ∃ (ℬ : Set (Set E)) (G₀ : Set E), ℬ.Finite ∧ (∀ B ∈ ℬ, IsCompactPolyhedron B ∧ B ⊆ A) ∧
    IsPolyhedralGraph G₀ ∧ G₀ ⊆ setBoundary A ∧
    (∀ z ∈ G₀, z ∈ closure (G₀ \ (P ∪ {z}))) ∧ G₀ ∩ C ∩ outerBoundary A C ⊆ L ∧
    ∀ K : SimplicialComplex ℝ E, K.faces.Finite → K.space = A → (∀ B ∈ ℬ, IsFullIn K B) →
      ∀ G, IsEdgeUnion K G → G₀ ⊆ G → G ⊆ setBoundary A → G ∩ C ⊆ G₀ ∪ L →
        ∀ Ω, Pattern.IsOrientedBy K Ω →
          Pattern.HasCutTower K.space
            (Pattern.complexMarking K C L G (Pattern.boundaryLeft K Ω))

omit [NormedSpace ℝ E] in
/-- The boundary lies in the set. -/
theorem setBoundary_subset (A : Set E) : setBoundary A ⊆ A := Subtype.coe_image_subset _ _

omit [NormedSpace ℝ E] in
/-- The boundary of an open and closed part. -/
theorem setBoundary_of_isClopen {A U : Set E} (hU : IsClopen (Subtype.val ⁻¹' U : Set A))
    (hUA : U ⊆ A) : setBoundary U = U ∩ setBoundary A := by
  have hi : IsOpenEmbedding (inclusion hUA) := by
    refine ⟨IsEmbedding.inclusion hUA, ?_⟩
    rw [range_inclusion]
    exact hU.2
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w.2, inclusion hUA w, (mem_boundary_iff_of_isOpenEmbedding hi w).2 hw, rfl⟩
  · rintro ⟨hz, w, hw, rfl⟩
    exact ⟨⟨w, hz⟩, (mem_boundary_iff_of_isOpenEmbedding hi ⟨w, hz⟩).1 hw, rfl⟩

omit [NormedSpace ℝ E] in
/-- The outer boundary of an open and closed part. -/
theorem outerBoundary_inter {A U C : Set E} (hU : IsClopen (Subtype.val ⁻¹' U : Set A))
    (hUA : U ⊆ A) (hA : IsClosed A) :
    outerBoundary U (U ∩ C) = U ∩ outerBoundary A C := by
  have hUc : IsClosed U := by
    have h := (IsClosed.isClosedEmbedding_subtypeVal hA).isClosedMap _ hU.1
    rwa [Subtype.image_preimage_coe, inter_eq_right.2 hUA] at h
  rw [outerBoundary, setBoundary_of_isClopen hU hUA]
  refine Subset.antisymm (subset_inter (closure_minimal (sdiff_subset.trans inter_subset_left) hUc)
    (closure_mono fun z hz => ⟨hz.1.2, fun h => hz.2 ⟨hz.1.1, h⟩⟩)) fun z hz => ?_
  obtain ⟨O, hO, hOU⟩ := isOpen_induced_iff.1 hU.2
  have hzO : z ∈ O := (Set.ext_iff.1 hOU ⟨z, hUA hz.1⟩).2 hz.1
  refine closure_mono ?_ (hO.inter_closure ⟨hzO, hz.2⟩)
  rintro w ⟨hwO, hwb, hwC⟩
  have hwU : w ∈ U := (Set.ext_iff.1 hOU ⟨w, setBoundary_subset A hwb⟩).1 hwO
  exact ⟨⟨hwU, hwb⟩, fun h => hwC h.2⟩

/-- An open and closed part of a level is a level. -/
theorem IsTowerLevel.inter [FiniteDimensional ℝ E] {A U C L P : Set E}
    (h : IsTowerLevel A C L P) (hU : IsClopen (Subtype.val ⁻¹' U : Set A)) (hUA : U ⊆ A) :
    IsTowerLevel U (U ∩ C) (U ∩ L) (U ∩ P) := by
  have hA : IsClosed A := (GluingSpines.isCompact_of_isCompactPolyhedron
    h.isCompactPolyhedron).isClosed
  have hUp : IsCompactPolyhedron U := by
    have := isCompactPolyhedron_of_isClopen h.isCompactPolyhedron hU
    rwa [Subtype.image_preimage_coe, inter_eq_right.2 hUA] at this
  have hi : IsOpenEmbedding (inclusion hUA) := by
    refine ⟨IsEmbedding.inclusion hUA, ?_⟩
    rw [range_inclusion]
    exact hU.2
  have hb := setBoundary_of_isClopen hU hUA
  exact
    { isCompactPolyhedron := hUp
      isManifold := h.isManifold.of_isOpenEmbedding hi
      cusp := CommonTriangulation.isCompactPolyhedron_inter hUp h.cusp
      cusp_subset := hb ▸ inter_subset_inter_right _ h.cusp_subset
      sides := CommonTriangulation.isCompactPolyhedron_inter hUp h.sides
      sides_subset := inter_subset_inter_right _ h.sides_subset
      graph := h.graph.mono (CommonTriangulation.isCompactPolyhedron_inter hUp h.graph.1)
        inter_subset_right
      graph_subset := hb ▸ inter_subset_inter_right _ h.graph_subset
      sides_subset_graph := inter_subset_inter_right _ h.sides_subset_graph
      frontier_subset := by
        rw [outerBoundary_inter hU hUA hA]
        exact fun z hz => ⟨hz.1.1, h.frontier_subset ⟨hz.1.2, hz.2.2⟩⟩ }

end Manifold3.Hyperbolisation
