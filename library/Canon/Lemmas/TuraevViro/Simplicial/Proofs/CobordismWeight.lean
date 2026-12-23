/-
The weights of the vertices and edges of a triangulated cobordism.
-/
import Canon.Lemmas.TuraevViro.CylinderCells.Gluing.CompositeWeights
import Canon.Lemmas.TuraevViro.CylinderCells.OperatorCongr
import Canon.Lemmas.TuraevViro.Simplicial.Proofs.CobordismEnds

/-!
# The weights of the vertices and edges of a triangulated cobordism

The factors of the vertices and edges in the state sum of a triangulated cobordism without discs are
those of its cell decomposition.

## Main definitions

* `TuraevViro.RelativeComplex.vertexEquiv`: the vertices of the cell decomposition are those of the
  complex.

## Main results

* `TuraevViro.RelativeComplex.finprod_cellFactor_vertices`: the factors of the vertices.
* `TuraevViro.RelativeComplex.finprod_cellFactor_edges`: the factors of the edges.
-/

universe w v u

open PreAbstractSimplicialComplex CategoryTheory MonoidalCategory TensorCat

namespace TuraevViro.RelativeComplex

variable {n n' m : ℕ} {ι : Type} {K : PreAbstractSimplicialComplex (Fin n)}
  {P : Set (Fin 3 → Fin n)} {v : ι → Fin n} {K' : PreAbstractSimplicialComplex (Fin n')}
  {P' : Set (Fin 3 → Fin n')} {v' : ι → Fin n'} {S : DiscClosure K P v} {S' : DiscClosure K' P' v'}
  {L : PreAbstractSimplicialComplex (Fin m)} {Q : Set (Fin 4 → Fin m)}
  (W : RelativeComplex S S' L Q)

/-- The vertices of the cell decomposition are those of the complex. -/
noncomputable def vertexEquiv : W.manifold.toCellGluing.MVertex ≃ Fin m :=
  Equiv.ofBijective (cellVertex W.isOrientation) <| by
    have h := bijOn_cellVertex W.isOrientation fun a ha =>
      hasConnectedLink W.isOrientation.2.2.2.1 W.isManifold ha
    exact ⟨Set.injOn_univ.1 h.injOn, fun x => (h.surjOn (W.singleton_mem x)).imp fun _ h => h.2⟩

variable [IsEmpty ι]

/-- The vertices on the boundary are those of the two surfaces. -/
theorem isBoundaryVertex_iff_mem_range {x : W.manifold.toCellGluing.MVertex} :
    W.manifold.toCellGluing.IsBoundaryVertex x ↔
      W.vertexEquiv x ∈ Set.range W.source ∨ W.vertexEquiv x ∈ Set.range W.target := by
  have hv : ∀ d, W.vertexEquiv (W.manifold.toCellGluing.vertexOf (W.dartSide d)) =
      (W.dartEnds d).1 := fun d =>
    (cellVertex_vertexOf W.isOrientation _).trans (congrArg Prod.fst (W.isSideOf_dartSide d).1)
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨d, hd⟩ := W.side.surjective ⟨y, hy⟩
    obtain rfl : W.dartSide d = y := congrArg Subtype.val hd
    rw [hv]
    obtain d | d := d
    exacts [.inl ⟨_, rfl⟩, .inr ⟨_, rfl⟩]
  · rintro (⟨a, ha⟩ | ⟨a, ha⟩)
    · obtain ⟨d, rfl⟩ := S.vert_surjective a
      exact ⟨_, (W.side (.inl d)).2, W.vertexEquiv.injective ((hv _).trans ha)⟩
    · obtain ⟨d, rfl⟩ := S'.vert_surjective a
      exact ⟨_, (W.side (.inr d)).2, W.vertexEquiv.injective ((hv _).trans ha)⟩

/-- The two surfaces have no simplices in common. -/
theorem image_source_ne {a : Finset (Fin n)} (ha : a ∈ K.faces) {a' : Finset (Fin n')}
    (ha' : a' ∈ K'.faces) : a.image W.source ≠ a'.image W.target := fun h =>
  isEmptyElim (W.common_faces a ha a' ha' h).choose

/-- The two surfaces have no vertices in common. -/
theorem not_mem_range_and {x : Fin m} : ¬ (x ∈ Set.range W.source ∧ x ∈ Set.range W.target) := by
  rintro ⟨⟨a, rfl⟩, b, hb⟩
  obtain ⟨d, rfl⟩ := S.vert_surjective a
  obtain ⟨d', rfl⟩ := S'.vert_surjective b
  refine W.image_source_ne (mem_faces_of_subset d.2.2 (Finset.singleton_subset_iff.2 <|
    Finset.mem_insert_self _ _) (Finset.singleton_nonempty _)) (mem_faces_of_subset d'.2.2
    (Finset.singleton_subset_iff.2 <| Finset.mem_insert_self _ _) (Finset.singleton_nonempty _)) ?_
  rw [Finset.image_singleton, Finset.image_singleton, hb]

section Weights

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

open Classical in
/-- The factors of the vertices. -/
theorem finprod_cellFactor_vertices (D : {D : k // TensorCat.IsGlobalDimension k C D}) :
    ∏ᶠ x : Fin m, cellFactor k (x ∈ Set.range W.source) (x ∈ Set.range W.target)
      (PivotalCategoryB.categoryDim k fun i : SimpleClass C => i.out)⁻¹ D.1⁻¹ =
      D.1⁻¹ ^ W.manifold.twiceVertexNumber := by
  have := Finite.of_equiv _ W.vertexEquiv.symm
  have := Fintype.ofFinite W.manifold.toCellGluing.MVertex
  rw [← finprod_comp_equiv W.vertexEquiv, finprod_eq_prod_of_fintype,
    CombinatorialThreeManifold.twiceVertexNumber_eq_sum, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun x _ => ?_
  rw [cellFactor, if_neg W.not_mem_range_and]
  by_cases hx : W.manifold.toCellGluing.IsBoundaryVertex x
  · rw [if_pos hx, if_pos (W.isBoundaryVertex_iff_mem_range.1 hx), pow_one]
  · rw [if_neg hx, if_neg (mt W.isBoundaryVertex_iff_mem_range.2 hx), inv_pow]
    exact congrArg _ D.2.symm

open Classical in
omit [IsSpherical C] [IsFusion k C] in
/-- The factors of the edges. -/
theorem finprod_cellFactor_edges (r : SimpleClass C → k) (ℓ : L.OrdEdge → SimpleClass C) :
    ∏ᶠ e : L.OrdEdge, cellFactor k (e ∈ Set.range W.sourceEdge) (e ∈ Set.range W.targetEdge)
      (PivotalCategoryB.scalarDim k (ℓ e).out) (r (ℓ e)) =
      ∏ᶠ e, W.manifold.edgeWeight k r (ℓ ∘ W.edgeEquiv) e := by
  rw [← finprod_comp_equiv W.edgeEquiv]
  refine finprod_congr fun e => ?_
  have hne : ¬ (W.edgeEquiv e ∈ Set.range W.sourceEdge ∧
      W.edgeEquiv e ∈ Set.range W.targetEdge) := by
    rintro ⟨⟨a, ha⟩, b, hb⟩
    refine W.image_source_ne a.verts_mem b.verts_mem ?_
    have h := congrArg OrdEdge.verts (ha.trans hb.symm)
    rwa [verts_mapEdge, verts_mapEdge] at h
  have hiff : W.manifold.toCellGluing.IsBoundaryEdge e ↔
      W.edgeEquiv e ∈ Set.range W.sourceEdge ∨ W.edgeEquiv e ∈ Set.range W.targetEdge := by
    refine (W.toCobordism.isBoundaryEdge_iff).trans
      (or_congr (exists_congr fun a => ?_) (exists_congr fun a => ?_))
    · rw [← W.edgeEquiv_source]
      exact W.edgeEquiv.injective.eq_iff.symm
    · rw [← W.edgeEquiv_target]
      exact W.edgeEquiv.injective.eq_iff.symm
  rw [cellFactor, if_neg hne]
  exact if_congr hiff.symm rfl rfl

end Weights

end TuraevViro.RelativeComplex
