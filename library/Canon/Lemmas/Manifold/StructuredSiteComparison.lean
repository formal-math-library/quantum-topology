import Canon.Lemmas.Manifold.StructuredSquare
import Canon.Lemmas.Manifold.FamilyTangent

/-!
# The two presentations of a site of structured manifolds

A `StructuredManifoldSite` is a `Manifold.StructuredSite` with the same category, topology and
functors: open embeddings, submersions, families and fibrewise open embeddings agree. So vertical
tangent vectors lift along morphisms of families.
-/

open CategoryTheory Limits
open scoped Manifold ContDiff

noncomputable section

namespace StructuredManifoldSite

open StructuredManifoldSite.Sanity SmallSmoothManifoldCat.Sanity

/-- A site of structured manifolds as a `Manifold.StructuredSite`. -/
abbrev toStructuredSite (S : StructuredManifoldSite) : Manifold.StructuredSite where
  Obj := S.C
  topology := S.topology
  subcanonical := S.subcanonical
  hasFiniteProducts := S.hasFiniteProducts
  reduction := S.reduction
  generate_mem_topology_iff R := by
    rw [S.mem_topology_iff, ← Sieve.generate_map_eq_functorPushforward]
    rfl
  preservesFiniteProducts_reduction := S.preservesFiniteProducts_reduction
  exists_isStronglyCartesian X _ g hg := S.exists_isFiberedPullback X _ g hg
  embedding := S.embedding
  preservesFiniteProducts_embedding := S.preservesFiniteProducts_embedding
  embedding_comp_reduction := S.embedding_comp_reduction
  cartesian := S.cartesian
  cartesian_iff _ := Iff.rfl

variable {S : StructuredManifoldSite} {d : ℕ}

/-- A submersion with `d`-dimensional fibres is one of the other presentation. -/
theorem isSubmersion_iff_toStructuredSite {X Y : S.C} (f : X ⟶ Y) :
    IsSubmersion d f ↔ S.toStructuredSite.IsSubmersion d f := by
  refine (generate_mem_topology_iff _ (fun _ _ h => h.1)).trans (forall_congr' fun x => ?_)
  constructor
  · rintro ⟨V, a, ⟨ha, D, U, b, e, hD, hU, hb, h⟩, hx⟩
    exact ⟨V, a, U, b, D, e, ha, hx, hb, hD, hU, h⟩
  · rintro ⟨V, a, U, b, D, e, ha, hx, hb, hD, hU, h⟩
    exact ⟨V, a, ⟨ha, D, U, b, e, hD, hU, hb, h⟩, hx⟩

/-- A square is fibrewise an open embedding in both presentations at once. -/
theorem openEmbeddingSquare_iff_toStructuredSite {X Y : Arrow S.C} (φ : X ⟶ Y) :
    S.openEmbeddingSquare φ ↔
      S.toStructuredSite.IsFiberwiseOpenEmbedding X.hom Y.hom φ.left φ.right :=
  ⟨fun h => ⟨Arrow.w φ, h⟩, fun h => h.2⟩

/-- A family as one of the other presentation. -/
abbrev toFamily (X : (S.fembObj d).FullSubcategory) : S.toStructuredSite.FEmb d where
  total := X.obj.left
  base := X.obj.right
  proj := X.obj.hom
  isSubmersion := (isSubmersion_iff_toStructuredSite _).1 X.property.1
  cartesian_base := X.property.2

/-- A tangent vector of the reduced target that the reduced submersion kills is the image of a
tangent vector of the source killed likewise, under a fibrewise open embedding. -/
theorem exists_vertical_lift {A B : (S.fembObj d).FullSubcategory} (ψ : A ⟶ B)
    (hψ : S.pullbackOpenEmbedding d ψ) (x : S.reduction.obj A.obj.left)
    (v : TangentSpace (𝓡 (S.reduction.obj B.obj.left).dim) (S.reduction.map ψ.hom.left x))
    (hv : mfderiv (𝓡 (S.reduction.obj B.obj.left).dim) (𝓡 (S.reduction.obj B.obj.right).dim)
      (S.reduction.map B.obj.hom) (S.reduction.map ψ.hom.left x) v = 0) :
    ∃ u : TangentSpace (𝓡 (S.reduction.obj A.obj.left).dim) x,
      mfderiv (𝓡 (S.reduction.obj A.obj.left).dim) (𝓡 (S.reduction.obj A.obj.right).dim)
        (S.reduction.map A.obj.hom) x u = 0 ∧
      mfderiv (𝓡 (S.reduction.obj A.obj.left).dim) (𝓡 (S.reduction.obj B.obj.left).dim)
        (S.reduction.map ψ.hom.left) x u = v :=
  Manifold.StructuredSite.FEmb.exists_vertical_lift
    (X := toFamily A) (Y := toFamily B)
    ({ total := ψ.hom.left, base := ψ.hom.right,
       isFiberwiseOpenEmbedding := (openEmbeddingSquare_iff_toStructuredSite _).1 hψ } :
      toFamily A ⟶ toFamily B) x v hv

end StructuredManifoldSite
