/-
Adding a bordism to the members of a component.
-/
import Canon.Lemmas.Bordism.CompactSurface
import Canon.Lemmas.StableMappingClass.HomSpaces.Proofs.EulerParts
import Canon.Lemmas.StableMappingClass.HomSpaces.Proofs.PartHomology
import Canon.Lemmas.StableMappingClass.HomSpaces.Proofs.SubmemberEmbedding

/-!
# Adding a bordism to the members of a component

The union of a member with a fixed bordism before or after it is a member between outer vertices,
with a connected surface if it has positive boundary and its outgoing end is connected.  Adding
the bordism maps the component into that of the union, an isomorphism in rational homology in
the stable range, and the Euler characteristics add.

## Main results

* `StableMappingClass.HomSpaces.exists_marking_connected`
* `StableMappingClass.HomSpaces.exists_step`
* `StableMappingClass.HomSpaces.exists_step_left`
* `StableMappingClass.HomSpaces.exists_step_right`
-/

open Bundle Set Filter Topology Function HigherBord CobordismProgram CategoryTheory Opposite
open AlgebraicTopology (eulerCharacteristic)
open StableMappingClass.PositiveBoundary (slice mem_slice_iff IsPositiveBordism slice_preimage_map
  slice_union)
open StableMappingClass.Classifying
  (toInfinity toInfinity_injective continuous_toInfinity Marking homSSet)
open scoped Manifold ContDiff Simplicial

noncomputable section

namespace StableMappingClass.HomSpaces

/-- **The surface of a member with positive boundary and connected outgoing end**: connected, of
finite type with boundary, oriented by the structure. -/
theorem exists_marking_connected {A B : CobObj ComplexModel ComplexFibre 2 0} (W : Bordism A B)
    (hW : IsPositiveBordism W)
    (hB : ∀ s, IsConnected (slice B.cylinder s ∩ {p | p.2 = B.time s})) :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace (EuclideanHalfSpace 2) S)
      (_ : IsManifold (𝓡∂ 2) ∞ S) (_ : T2Space S) (_ : CompactSpace S) (K : Marking A B S)
      (o : Manifold.Orientation (𝓡∂ 2) S) (g r : ℕ),
      K.base = W ∧ IsStructureOriented W.graph K.emb o ∧ Surface.IsOfType S g r 0 ∧ 1 ≤ r := by
  obtain ⟨S, i₁, i₂, i₃, i₄, i₅, K, o, hK, ho⟩ := exists_marking W
  have := preconnectedSpace_of_marking K (hK ▸ hW) hB
  obtain ⟨q, hq⟩ := (hB (ExtSimplex.vertex 0)).nonempty
  rw [← slice_inter_right W, ← hK, K.slice_base] at hq
  obtain ⟨⟨p, -⟩, hp⟩ := hq
  have : ConnectedSpace S := { toNonempty := ⟨p⟩ }
  obtain ⟨M, W', ⟨e⟩⟩ := BordismB.exists_bordism_of_compact o
  have : ConnectedSpace W'.carrier := e.symm.surjective.connectedSpace e.symm.continuous
  have hc : (ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk (e.symm p)} : Set W'.carrier) =
      univ := eq_univ_of_forall fun _ => Subsingleton.elim _ _
  obtain ⟨g, r, hS⟩ : ∃ g r, Surface.IsOfType S g r 0 :=
    ⟨_, _, (BordismB.isTyped W' _).of_homeomorph
      (((Homeomorph.setCongr hc).trans (Homeomorph.Set.univ _)).trans e)⟩
  refine ⟨S, i₁, i₂, i₃, i₄, i₅, K, o, g, r, hK, ho, hS, Nat.one_le_iff_ne_zero.2 fun hr => ?_⟩
  subst hr
  obtain ⟨e'⟩ := nonempty_homeomorph_boundary K
  obtain ⟨q, hq⟩ := (hB (ExtSimplex.vertex 0)).nonempty
  obtain ⟨c, -, -, hc⟩ := hS.exists_boundary_curves_cover
  have hmem : ((e'.symm ⟨q, Or.inr hq⟩ : ↥((𝓡∂ 2).boundary S)) : S) ∈ ⋃ i, range (c i) := by
    rw [hc, ← Surface.boundary_eq_setOf_not_isPlanarAt (𝓡∂ 2) finrank_euclideanSpace_fin]
    exact Subtype.coe_prop _
  obtain ⟨i, -⟩ := mem_iUnion.1 hmem
  exact i.elim0

variable {A B A' B' : CobObj ComplexModel ComplexFibre 2 0}
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [CompactSpace S]
  {o : Manifold.Orientation (𝓡∂ 2) S}

/-- **Adding a part.**  If a member with connected surface lies in one with positive boundary and
connected outgoing end, the rest of which is outside its levels, adding the rest maps the
component to that of the larger member, an isomorphism in rational homology in the stable
range. -/
theorem exists_step (K : Marking A B S) (ho : IsStructureOriented K.base.graph K.emb o) {g r : ℕ}
    (hS : Surface.IsOfType S g r 0) (hr : 1 ≤ r) (W' : Bordism A' B') (hW' : IsPositiveBordism W')
    (hB' : ∀ s, IsConnected (slice B'.cylinder s ∩ {p | p.2 = B'.time s}))
    (P : Set (GraphInf ComplexModel ComplexFibre 1 0)) (hgr : W'.graph = P ∪ K.base.graph)
    (hP : ∀ z ∈ P, graphTime z ∉ Ioo (A.time (ExtSimplex.vertex 0)) (B.time (ExtSimplex.vertex 0)))
    (hA : A'.time (ExtSimplex.vertex 0) ≤ A.time (ExtSimplex.vertex 0))
    (hB : B.time (ExtSimplex.vertex 0) ≤ B'.time (ExtSimplex.vertex 0))
    (v : homSSet A B ⟶ homSSet A' B')
    (hv : ∀ (D : SimplexCategoryᵒᵖ) (G : (homSSet A B).obj D) s,
      slice (v.app D G).1 s = slice P (ExtSimplex.vertex 0) ∪ slice G.1 s) :
    ∃ (S' : Type) (_ : TopologicalSpace S') (_ : ChartedSpace (EuclideanHalfSpace 2) S')
      (_ : IsManifold (𝓡∂ 2) ∞ S') (_ : T2Space S') (_ : CompactSpace S')
      (K' : Marking A' B' S') (o' : Manifold.Orientation (𝓡∂ 2) S') (g' r' : ℕ),
      K'.base = W' ∧ IsStructureOriented W'.graph K'.emb o' ∧ Surface.IsOfType S' g' r' 0 ∧
      1 ≤ r' ∧ ∀ n, 3 * n + 3 ≤ g → ∃ vc : (K.component : SSet.{0}) ⟶ K'.component,
        vc ≫ K'.component.ι = K.component.ι ≫ v ∧ IsHomologyIsoIn ℚ n vc := by
  obtain ⟨S', i₁, i₂, i₃, i₄, i₅, K', o', g', r', hK', ho', hS', hr'⟩ :=
    exists_marking_connected W' hW' hB'
  refine ⟨S', i₁, i₂, i₃, i₄, i₅, K', o', g', r', hK', ho', hS', hr', fun n hn => ?_⟩
  obtain ⟨e, hes, hei, -, heo, hee⟩ := exists_embedding_of_graph_subset K K' ho (hK'.symm ▸ ho')
    (by rw [hK', hgr]; exact subset_union_right)
  have hs' : slice K'.base.graph (ExtSimplex.vertex 0) =
      slice P (ExtSimplex.vertex 0) ∪ slice K.base.graph (ExtSimplex.vertex 0) := by
    rw [hK', hgr, slice_union]
  have h : IsAdded K K' o o' e v (slice P (ExtSimplex.vertex 0)) :=
    { contMDiff := hes
      injective := hei
      preserves := heo
      emb_eq := hee
      notMem_Ioo := fun y hy => by
        obtain ⟨z, hz, -, h2, -⟩ := mem_slice_iff.1 hy
        rw [K.lower_eq, K.upper_eq, ← h2]
        exact hP z hz
      subset_range := by
        rw [← K'.slice_base (ExtSimplex.vertex 0), hs']
        exact subset_union_left
      mem_of_notMem := fun p hp => by
        have hmem : toInfinity (K'.emb.toFun p) ∈ slice K'.base.graph (ExtSimplex.vertex 0) := by
          rw [K'.slice_base]
          exact mem_range_self p
        rw [hs', K.slice_base] at hmem
        refine hmem.resolve_right ?_
        rintro ⟨q, hq⟩
        exact hp ⟨q, K'.emb.injective (toInfinity_injective ((hee q).trans hq))⟩
      lower_le := K'.lower_eq.trans_le (hA.trans_eq K.lower_eq.symm)
      le_upper := K.upper_eq.trans_le (hB.trans_eq K'.upper_eq.symm)
      slice_eq := hv }
  exact h.exists_isHomologyIsoIn hS hr hS' hr' hn

variable {C : CobObj ComplexModel ComplexFibre 2 0}

/-- The constant pullback of a graph has the slices of the graph. -/
theorem slice_preimage_const (G : Set (GraphInf ComplexModel ComplexFibre 1 0)) {l : ℕ}
    (s : ExtSimplex l) :
    slice (GraphInf.map (fun _ : Fin (l + 1) => (0 : Fin 1)) ⁻¹' G) s =
      slice G (ExtSimplex.vertex 0) := by
  rw [slice_preimage_map, ExtSimplex.eq_vertex_zero (ExtSimplex.map _ s)]

/-- **Adding a bordism at the beginning.** -/
theorem exists_step_left (W : Bordism A B) (hW : IsPositiveBordism W) (K : Marking B C S)
    (hK : IsPositiveBordism K.base) (ho : IsStructureOriented K.base.graph K.emb o) {g r : ℕ}
    (hS : Surface.IsOfType S g r 0) (hr : 1 ≤ r)
    (hC : ∀ s, IsConnected (slice C.cylinder s ∩ {p | p.2 = C.time s})) :
    ∃ (S' : Type) (_ : TopologicalSpace S') (_ : ChartedSpace (EuclideanHalfSpace 2) S')
      (_ : IsManifold (𝓡∂ 2) ∞ S') (_ : T2Space S') (_ : CompactSpace S')
      (K' : Marking A C S') (o' : Manifold.Orientation (𝓡∂ 2) S') (g' r' : ℕ),
      K'.base = W.comp K.base ∧ IsStructureOriented (W.comp K.base).graph K'.emb o' ∧
      Surface.IsOfType S' g' r' 0 ∧ 1 ≤ r' ∧
      eulerCharacteristic S' =
        eulerCharacteristic ↥(slice W.graph (ExtSimplex.vertex 0)) + eulerCharacteristic S ∧
      ∀ n, 3 * n + 3 ≤ g → ∃ vc : (K.component : SSet.{0}) ⟶ K'.component,
        vc ≫ K'.component.ι = K.component.ι ≫ unionLeft W C ∧ IsHomologyIsoIn ℚ n vc := by
  obtain ⟨S', i₁, i₂, i₃, i₄, i₅, K', o', g', r', hK', ho', hS', hr', hstep⟩ :=
    exists_step K ho hS hr (W.comp K.base) (hW.comp hK) hC W.graph rfl
      (fun z hz hI => absurd (W.graphTime_le_time z hz) (not_le.2 (by
        rw [ExtSimplex.eq_vertex_zero (graphParam z)]; exact hI.1)))
      (W.time_lt _).le le_rfl (unionLeft W C) fun D G s => by
        show slice (GraphInf.map (fun _ => 0) ⁻¹' W.graph ∪ G.1) s = _
        rw [slice_union, slice_preimage_const]
  refine ⟨S', i₁, i₂, i₃, i₄, i₅, K', o', g', r', hK', ho', hS', hr', ?_, hstep⟩
  obtain ⟨Sw, j₁, j₂, j₃, j₄, j₅, Kw, ow, hKw, -⟩ := exists_marking W
  rw [show eulerCharacteristic ↥(slice W.graph (ExtSimplex.vertex 0)) = eulerCharacteristic Sw by
    rw [eulerCharacteristic_eq_bordismEuler Kw, bordismEuler, hKw]]
  rw [← eulerCharacteristic_slice_union Kw K ow o hS, hKw]
  rw [eulerCharacteristic_eq_bordismEuler K', bordismEuler, hK', show (W.comp K.base).graph =
    W.graph ∪ K.base.graph from rfl, slice_union]

/-- **Adding a bordism at the end.** -/
theorem exists_step_right (K : Marking A B S) (hK : IsPositiveBordism K.base)
    (ho : IsStructureOriented K.base.graph K.emb o) {g r : ℕ}
    (hS : Surface.IsOfType S g r 0) (hr : 1 ≤ r) (W : Bordism B C) (hW : IsPositiveBordism W)
    (hC : ∀ s, IsConnected (slice C.cylinder s ∩ {p | p.2 = C.time s})) :
    ∃ (S' : Type) (_ : TopologicalSpace S') (_ : ChartedSpace (EuclideanHalfSpace 2) S')
      (_ : IsManifold (𝓡∂ 2) ∞ S') (_ : T2Space S') (_ : CompactSpace S')
      (K' : Marking A C S') (o' : Manifold.Orientation (𝓡∂ 2) S') (g' r' : ℕ),
      K'.base = K.base.comp W ∧ IsStructureOriented (K.base.comp W).graph K'.emb o' ∧
      Surface.IsOfType S' g' r' 0 ∧ 1 ≤ r' ∧
      eulerCharacteristic S' =
        eulerCharacteristic S + eulerCharacteristic ↥(slice W.graph (ExtSimplex.vertex 0)) ∧
      ∀ n, 3 * n + 3 ≤ g → ∃ vc : (K.component : SSet.{0}) ⟶ K'.component,
        vc ≫ K'.component.ι = K.component.ι ≫ unionRight A W ∧ IsHomologyIsoIn ℚ n vc := by
  obtain ⟨S', i₁, i₂, i₃, i₄, i₅, K', o', g', r', hK', ho', hS', hr', hstep⟩ :=
    exists_step K ho hS hr (K.base.comp W) (hK.comp hW) hC W.graph (union_comm _ _)
      (fun z hz hI => absurd (W.time_le_graphTime z hz) (not_le.2 (by
        rw [ExtSimplex.eq_vertex_zero (graphParam z)]; exact hI.2)))
      le_rfl (W.time_lt _).le (unionRight A W) fun D G s => by
        show slice (G.1 ∪ GraphInf.map (fun _ => 0) ⁻¹' W.graph) s = _
        rw [slice_union, slice_preimage_const, union_comm]
  refine ⟨S', i₁, i₂, i₃, i₄, i₅, K', o', g', r', hK', ho', hS', hr', ?_, hstep⟩
  obtain ⟨Sw, j₁, j₂, j₃, j₄, j₅, Kw, ow, gw, rw', hKw, -, hSw, -⟩ :=
    exists_marking_connected W hW hC
  rw [show eulerCharacteristic ↥(slice W.graph (ExtSimplex.vertex 0)) = eulerCharacteristic Sw by
    rw [eulerCharacteristic_eq_bordismEuler Kw, bordismEuler, hKw]]
  rw [← eulerCharacteristic_slice_union K Kw o ow hSw, hKw]
  rw [eulerCharacteristic_eq_bordismEuler K', bordismEuler, hK', show (K.base.comp W).graph =
    K.base.graph ∪ W.graph from rfl, slice_union]

end StableMappingClass.HomSpaces
