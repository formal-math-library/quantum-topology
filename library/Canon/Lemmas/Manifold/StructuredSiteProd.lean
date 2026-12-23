/-
Products of open embeddings with identities in a site of structured manifolds.
-/
import Canon.Geometry.Manifold.StructuredManifold.Site
import Canon.Lemmas.Manifold.StructuredProduct
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts

/-!
# Open embeddings are stable under products with an object

In a site of structured manifolds the product of an open embedding with the identity of an
object is an open embedding: it is cartesian by the universal property of the product, and its
reduction is, up to the comparison of products, the product of an open embedding of manifolds
with an identity.

## Main results

* `StructuredManifoldSite.isOpenEmbedding_prodMap`: the product is an open embedding.
-/

open CategoryTheory Limits

noncomputable section

namespace StructuredManifoldSite

variable {S : StructuredManifoldSite}

/-- The product of a morphism cartesian over its reduction with an identity is cartesian over
its reduction. -/
theorem isStronglyCartesian_prodMap {A B : S.C} (f : A ⟶ B) (T : S.C)
    (hf : S.reduction.IsStronglyCartesian (S.reduction.map f) f) :
    S.reduction.IsStronglyCartesian (S.reduction.map (prod.map f (𝟙 T))) (prod.map f (𝟙 T)) where
  universal_property' {Z} w h hh := by
    have hw : S.reduction.map h = w ≫ S.reduction.map (prod.map f (𝟙 T)) :=
      (IsHomLift.eq_of_isHomLift S.reduction _ h).symm
    have hl : S.reduction.IsHomLift
        ((w ≫ S.reduction.map prod.fst) ≫ S.reduction.map f) (h ≫ prod.fst) := by
      have e : (w ≫ S.reduction.map prod.fst) ≫ S.reduction.map f =
          S.reduction.map (h ≫ prod.fst) := by
        rw [S.reduction.map_comp, hw, Category.assoc, Category.assoc, ← S.reduction.map_comp,
          ← S.reduction.map_comp, prod.map_fst]
      rw [e]
      exact IsHomLift.map S.reduction _
    obtain ⟨a, ⟨ha, haf⟩, hau⟩ := Functor.IsStronglyCartesian.universal_property
      S.reduction (S.reduction.map f) f (w ≫ S.reduction.map prod.fst)
      ((w ≫ S.reduction.map prod.fst) ≫ S.reduction.map f) rfl (h ≫ prod.fst)
    have hχ : S.reduction.map (prod.lift a (h ≫ prod.snd)) = w := by
      refine Limits.BinaryFan.IsLimit.hom_ext
        (isLimitOfHasBinaryProductOfPreservesLimit S.reduction A T) ?_ ?_
      · change S.reduction.map _ ≫ S.reduction.map prod.fst = w ≫ S.reduction.map prod.fst
        rw [← S.reduction.map_comp, prod.lift_fst]
        exact (IsHomLift.eq_of_isHomLift S.reduction _ a).symm
      · change S.reduction.map _ ≫ S.reduction.map prod.snd = w ≫ S.reduction.map prod.snd
        rw [← S.reduction.map_comp, prod.lift_snd, S.reduction.map_comp, hw, Category.assoc,
          ← S.reduction.map_comp, prod.map_snd, Category.comp_id]
    refine ⟨prod.lift a (h ≫ prod.snd), ⟨?_, ?_⟩, fun χ hc => ?_⟩
    · rw [← hχ]
      exact IsHomLift.map S.reduction _
    · apply prod.hom_ext
      · rw [Category.assoc, prod.map_fst, prod.lift_fst_assoc, haf]
      · rw [Category.assoc, prod.map_snd, Category.comp_id, prod.lift_snd]
    · obtain ⟨hcl, hcf⟩ := hc
      have he : S.reduction.map χ = w := (IsHomLift.eq_of_isHomLift S.reduction _ χ).symm
      apply prod.hom_ext
      · rw [prod.lift_fst]
        refine hau _ ⟨?_, by rw [← hcf, Category.assoc, Category.assoc, prod.map_fst]⟩
        rw [← he, ← S.reduction.map_comp]
        exact IsHomLift.map S.reduction _
      · rw [prod.lift_snd, ← hcf, Category.assoc, prod.map_snd, Category.comp_id]

/-- The product of an open embedding with an identity is an open embedding. -/
theorem isOpenEmbedding_prodMap {A B : S.C} (f : A ⟶ B) (T : S.C)
    (hf : StructuredManifoldSite.IsOpenEmbedding f) :
    StructuredManifoldSite.IsOpenEmbedding (prod.map f (𝟙 T)) := by
  refine ⟨isStronglyCartesian_prodMap f T hf.1, ?_⟩
  let M := Manifold.StructuredSite.manifolds
  have : ∀ X Y : S.C, IsIso (prodComparison S.reduction X Y) := fun X Y =>
    PreservesLimitPair.iso_hom S.reduction X Y ▸ inferInstance
  let g : S.reduction.obj A ⟶ S.reduction.obj B := S.reduction.map f
  have hg : Manifold.IsStructuredOpenEmbedding M.reduction g :=
    ⟨isStronglyCartesian_id g, hf.2⟩
  have hp : Manifold.IsStructuredOpenEmbedding M.reduction
      (prod.map g (𝟙 (S.reduction.obj T))) :=
    Manifold.StructuredSite.openEmbedding_prod_map_id hg _
  have he : S.reduction.map (prod.map f (𝟙 T)) =
      (prodComparison S.reduction A T ≫ prod.map g (𝟙 (S.reduction.obj T))) ≫
        inv (prodComparison S.reduction B T) := by
    rw [IsIso.eq_comp_inv, prodComparison_natural, S.reduction.map_id]
  have h1 := Manifold.isSmoothOpenEmbedding_of_iso (prodComparison S.reduction A T)
  have h2 := Manifold.isSmoothOpenEmbedding_of_iso (inv (prodComparison S.reduction B T))
  rw [he]
  exact (Manifold.StructuredSite.openEmbedding_comp (S := M)
    (Manifold.StructuredSite.openEmbedding_comp (S := M)
      ⟨isStronglyCartesian_id _, h1⟩ hp) ⟨isStronglyCartesian_id _, h2⟩).2

end StructuredManifoldSite
