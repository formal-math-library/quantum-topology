import Canon.Geometry.Manifold.StructuredManifold.OpenEmbedding
import Canon.Lemmas.Manifold.StructuredPlane

/-!
# The smooth manifolds as a site of structured manifolds

The smooth manifolds with the identity functors form a site of structured manifolds. In every
site of structured manifolds the isomorphisms are open embeddings, the embedded point is a
terminal object, an embedded manifold is its product with the embedded point, every object is the
product of the embedded point with itself, and the reduction of the projection of a product with
an embedded nonempty manifold is surjective. The embedding of a cartesian space is a structured
cartesian space.
-/

open CategoryTheory Limits
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

open SmallSmoothManifoldCat.Sanity

/-- An isomorphism of manifolds is an open embedding of manifolds. -/
theorem isSmoothOpenEmbedding_of_iso {M N : SmallSmoothManifoldCat} (g : M ⟶ N) [IsIso g] :
    IsSmoothOpenEmbedding g := by
  let e : Diffeomorph (𝓡 M.dim) (𝓡 N.dim) M N ∞ :=
    { toFun := g, invFun := inv g
      left_inv := fun x => congrArg (fun k : M ⟶ M => k x) (IsIso.hom_inv_id g)
      right_inv := fun y => congrArg (fun k : N ⟶ N => k y) (IsIso.inv_hom_id g)
      contMDiff_toFun := g.2
      contMDiff_invFun := (inv g).2 }
  refine ⟨?_, e.isLocalDiffeomorph⟩
  exact e.toHomeomorph.isOpenEmbedding

/-- An isomorphism is an open embedding, whatever the reduction functor. -/
theorem isStructuredOpenEmbedding_of_iso {C : Type*} [Category C]
    (ℜ : C ⥤ SmallSmoothManifoldCat) {X Y : C} (f : X ⟶ Y) [IsIso f] :
    IsStructuredOpenEmbedding ℜ f :=
  ⟨inferInstance, isSmoothOpenEmbedding_of_iso (ℜ.map f)⟩

namespace StructuredSite

/-- The smooth manifolds, with the identity as reduction and as embedding, are a site of
structured manifolds. -/
def manifolds : StructuredSite where
  Obj := SmallSmoothManifoldCat
  topology := openCoverTopology
  subcanonical := inferInstanceAs SmallSmoothManifoldCat.grothendieckTopology.Subcanonical
  reduction := 𝟭 _
  generate_mem_topology_iff R := by rw [Presieve.map_id]; rfl
  exists_isStronglyCartesian _ V f _ := ⟨V, f,
    { toIsHomLift := IsHomLift.map (𝟭 _) f
      universal_property' := fun {_} k ψ _ =>
        ⟨k, ⟨IsHomLift.map (𝟭 _) k, IsHomLift.eq_of_isHomLift (𝟭 _) (k ≫ f) ψ⟩,
          fun ξ ⟨_, _⟩ => (IsHomLift.eq_of_isHomLift (𝟭 _) k ξ).symm⟩ }⟩
  embedding := 𝟭 _
  embedding_comp_reduction := rfl
  cartesian M := ∃ n, IsEuclidean M n
  cartesian_iff _ := Iff.rfl

/-- The reduction of an embedded manifold is the manifold. -/
theorem reduction_embedding_obj (S : StructuredSite) (M : SmallSmoothManifoldCat) :
    S.reduction.obj (S.embedding.obj M) = M :=
  Functor.congr_obj S.embedding_comp_reduction M

/-- The embedding of the point is a terminal object. -/
def isTerminalEmbeddingPoint (S : StructuredSite) : IsTerminal (S.embedding.obj point) :=
  IsTerminal.isTerminalObj S.embedding point isTerminalPoint

/-- An embedded manifold is its product with the embedded point. -/
def prodEmbeddingPoint (S : StructuredSite) (D : SmallSmoothManifoldCat) :
    S.embedding.obj D ≅ S.embedding.obj D ⨯ S.embedding.obj point where
  hom := prod.lift (𝟙 _) (S.embedding.map (isTerminalPoint.from D))
  inv := prod.fst
  hom_inv_id := prod.lift_fst _ _
  inv_hom_id := prod.hom_ext
    (by rw [Category.assoc, prod.lift_fst, Category.comp_id, Category.id_comp])
    (S.isTerminalEmbeddingPoint.hom_ext _ _)

/-- The projection of an embedded manifold, seen as its product with the embedded point, is the
embedding of the map to the point. -/
theorem prodEmbeddingPoint_hom_snd (S : StructuredSite) (D : SmallSmoothManifoldCat) :
    (S.prodEmbeddingPoint D).hom ≫ prod.snd = S.embedding.map (isTerminalPoint.from D) :=
  prod.lift_snd _ _

/-- Every object is the product of the embedded point with itself. -/
def embeddingPointProd (S : StructuredSite) (U : S.Obj) : U ≅ S.embedding.obj point ⨯ U where
  hom := prod.lift (S.isTerminalEmbeddingPoint.from U) (𝟙 U)
  inv := prod.snd
  hom_inv_id := prod.lift_snd _ _
  inv_hom_id := prod.hom_ext (S.isTerminalEmbeddingPoint.hom_ext _ _)
    (by rw [Category.assoc, prod.lift_snd, Category.comp_id, Category.id_comp])

/-- The projection of an object, seen as the product of the embedded point with itself, is the
identity. -/
theorem embeddingPointProd_hom_snd (S : StructuredSite) (U : S.Obj) :
    (S.embeddingPointProd U).hom ≫ prod.snd = 𝟙 U :=
  prod.lift_snd _ _

/-- The embedding of a cartesian space is a structured cartesian space. -/
theorem cartesian_embedding_obj (S : StructuredSite) {M : SmallSmoothManifoldCat} {n : ℕ}
    (h : IsEuclidean M n) : S.cartesian (S.embedding.obj M) := by
  refine (S.cartesian_iff _).2 ⟨n, ?_⟩
  rw [S.reduction_embedding_obj]
  exact h

/-- The reduction of the projection of a product with an embedded nonempty manifold is
surjective. -/
theorem surjective_reduction_map_prod_snd (S : StructuredSite) (D : SmallSmoothManifoldCat)
    [Nonempty D] (U : S.Obj) :
    Function.Surjective (S.reduction.map (prod.snd : S.embedding.obj D ⨯ U ⟶ U)) := by
  intro u
  have hne : Nonempty (S.reduction.obj (S.embedding.obj D)) := by
    rw [S.reduction_embedding_obj]
    infer_instance
  obtain ⟨a₀⟩ := hne
  let z : point ⟶ S.reduction.obj (S.embedding.obj D ⨯ U) :=
    prod.lift (pt a₀) (pt u) ≫ inv (prodComparison S.reduction (S.embedding.obj D) U)
  have hz : z ≫ S.reduction.map prod.snd = pt u := by
    rw [Category.assoc, inv_prodComparison_map_snd, prod.lift_snd]
  exact ⟨z default, congrArg (fun φ : point ⟶ S.reduction.obj U => φ default) hz⟩

end StructuredSite

end Manifold

end
