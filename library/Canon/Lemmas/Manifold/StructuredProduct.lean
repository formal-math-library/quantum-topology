import Canon.Geometry.Manifold.StructuredManifold.Submersion
import Canon.Lemmas.Manifold.BallChart
import Canon.Lemmas.Manifold.StructuredOpenLift

/-!
# Products with an embedded manifold in a site of structured manifolds

The projection of the product of an embedded `d`-dimensional manifold with a structured cartesian
space is a submersion with `d`-dimensional fibres, in every site of structured manifolds. The
reduction of such a product is the product of the reductions, as a topological space.
-/

open CategoryTheory Limits Topology TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

open SmallSmoothManifoldCat.Sanity

/-- Every point of a manifold lies in the range of an open embedding of a manifold diffeomorphic
to the Euclidean space of the same dimension. -/
theorem exists_euclidean_openEmbedding (M : SmallSmoothManifoldCat) (x : M) :
    ∃ (D : SmallSmoothManifoldCat) (a : D ⟶ M), IsEuclidean D M.dim ∧ IsSmoothOpenEmbedding a ∧
      x ∈ Set.range a := by
  obtain ⟨i, hi, hinj, hix⟩ := Manifold.exists_ballChart (E := EuclideanSpace ℝ (Fin M.dim)) x
  let ι : EuclideanSpace ℝ (Fin M.dim) → ℝ := fun e => (i e : M.set).1
  have hι : Function.Injective ι := Subtype.val_injective.comp hinj
  let Φ := ofEmbedding.diffeo (𝓡 M.dim) M.dim (ContinuousLinearEquiv.refl ℝ _) ι hι
  have hl : IsLocalDiffeomorph (𝓡 M.dim) (𝓡 M.dim) ∞ (i ∘ Φ) := fun p =>
    IsLocalDiffeomorphAt.comp (hf := Φ.isLocalDiffeomorph p) (hg := hi (Φ p))
  refine ⟨_, ⟨i ∘ Φ, hl.contMDiff⟩, ⟨Φ⟩, ⟨?_, hl⟩, ?_⟩
  · exact IsOpenEmbedding.of_continuous_injective_isOpenMap hl.contMDiff.continuous
      (hinj.comp Φ.injective) hl.isLocalHomeomorph.isOpenMap
  · exact ⟨Φ.symm 0, (congrArg i (Φ.apply_symm_apply 0)).trans hix⟩

namespace StructuredSite

variable {S : StructuredSite}

/-- The product with an identity of a morphism is the base change of it along the projection. -/
theorem isPullback_prod_map_id {A B : S.Obj} (a : A ⟶ B) (U : S.Obj) :
    IsPullback (prod.fst : A ⨯ U ⟶ A) (prod.map a (𝟙 U)) a (prod.fst : B ⨯ U ⟶ B) :=
  IsPullback.of_isLimit' ⟨(prod.map_fst a (𝟙 U)).symm⟩
    (PullbackCone.IsLimit.mk _ (fun s => prod.lift s.fst (s.snd ≫ prod.snd))
      (fun s => prod.lift_fst _ _)
      (fun s => prod.hom_ext (by rw [Category.assoc, prod.map_fst, prod.lift_fst_assoc, s.condition])
        (by rw [Category.assoc, prod.map_snd, Category.comp_id, prod.lift_snd]))
      fun s m h1 h2 => prod.hom_ext (by rw [h1, prod.lift_fst])
        (by rw [prod.lift_snd, ← h2, Category.assoc, prod.map_snd, Category.comp_id]))

/-- The product of an open embedding with an identity is an open embedding. -/
theorem openEmbedding_prod_map_id {A B : S.Obj} {a : A ⟶ B}
    (ha : IsStructuredOpenEmbedding S.reduction a) (U : S.Obj) :
    IsStructuredOpenEmbedding S.reduction (prod.map a (𝟙 U)) :=
  openEmbedding_of_isPullback (isPullback_prod_map_id a U) ha

/-- The projection of the product of an embedded manifold of dimension `d` with a structured
cartesian space is a submersion with `d`-dimensional fibres. -/
theorem isSubmersion_embedding_prod_snd {M : SmallSmoothManifoldCat} {d : ℕ} (hM : M.dim = d)
    {U : S.Obj} (hU : S.cartesian U) :
    S.IsSubmersion d (prod.snd : S.embedding.obj M ⨯ U ⟶ U) := by
  subst hM
  intro z
  obtain ⟨D, a, hD, ha, y, hy⟩ := exists_euclidean_openEmbedding M
    ((unit S M).hom (S.reduction.map prod.fst z))
  have hA := openEmbedding_embedding_map (S := S) ha
  refine ⟨_, prod.map (S.embedding.map a) (𝟙 U), U, 𝟙 U, D, Iso.refl _,
    openEmbedding_prod_map_id hA U, ?_, openEmbedding_id U, hD, hU, by simp⟩
  rw [range_of_isPullback (isPullback_prod_map_id (S.embedding.map a) U) hA]
  obtain ⟨y', rfl⟩ := unit_surjective (S := S) D y
  exact ⟨y', unit_injective M (by rw [unit_map_apply]; exact hy)⟩

/-- The reduction of the product of an embedded manifold with an object is the product of the
manifold with the reduction, as a manifold. -/
def prodReduction (S : StructuredSite) (M : SmallSmoothManifoldCat) (U : S.Obj) :
    S.reduction.obj (S.embedding.obj M ⨯ U) ≅ prodObj M (S.reduction.obj U) :=
  PreservesLimitPair.iso S.reduction _ _ ≪≫ prod.mapIso (unit S M) (Iso.refl _) ≪≫
    (prodIsProd M (S.reduction.obj U)).conePointUniqueUpToIso
      (prodFanIsLimit M (S.reduction.obj U))

/-- The reduction of the product of an embedded manifold with an object, as a topological space. -/
def prodHomeomorph (S : StructuredSite) (M : SmallSmoothManifoldCat) (U : S.Obj) :
    S.reduction.obj (S.embedding.obj M ⨯ U) ≃ₜ M × S.reduction.obj U :=
  ({ toFun := (prodReduction S M U).hom
     invFun := (prodReduction S M U).inv
     left_inv := fun x => congrArg (fun k : S.reduction.obj (S.embedding.obj M ⨯ U) ⟶
       S.reduction.obj (S.embedding.obj M ⨯ U) => k x) (prodReduction S M U).hom_inv_id
     right_inv := fun y => congrArg (fun k : prodObj M (S.reduction.obj U) ⟶ prodObj M _ => k y)
       (prodReduction S M U).inv_hom_id
     continuous_toFun := (prodReduction S M U).hom.contMDiff.continuous
     continuous_invFun := (prodReduction S M U).inv.contMDiff.continuous } :
    S.reduction.obj (S.embedding.obj M ⨯ U) ≃ₜ prodObj M (S.reduction.obj U)).trans
    (prodDiffeo M (S.reduction.obj U)).toHomeomorph

/-- The second coordinate of a point of the reduced product is its projection. -/
theorem prodHomeomorph_snd (M : SmallSmoothManifoldCat) (U : S.Obj)
    (x : S.reduction.obj (S.embedding.obj M ⨯ U)) :
    (prodHomeomorph S M U x).2 = S.reduction.map prod.snd x := by
  have h : (prodReduction S M U).hom ≫ (prodFan M (S.reduction.obj U)).snd =
      S.reduction.map prod.snd := by
    have hj := (prodIsProd M (S.reduction.obj U)).conePointUniqueUpToIso_hom_comp
      (prodFanIsLimit M (S.reduction.obj U)) ⟨WalkingPair.right⟩
    change (_ ≫ _ ≫ _) ≫ (prodFan M (S.reduction.obj U)).π.app ⟨WalkingPair.right⟩ = _
    erw [Category.assoc, Category.assoc, hj]
    simp [PreservesLimitPair.iso_hom]
  exact congrArg (fun k : S.reduction.obj (S.embedding.obj M ⨯ U) ⟶ S.reduction.obj U => k x) h

/-- The first coordinate of a point of the reduced product is its first projection. -/
theorem prodHomeomorph_fst (M : SmallSmoothManifoldCat) (U : S.Obj)
    (x : S.reduction.obj (S.embedding.obj M ⨯ U)) :
    (prodHomeomorph S M U x).1 = (unit S M).hom (S.reduction.map prod.fst x) := by
  have h : (prodReduction S M U).hom ≫ (prodFan M (S.reduction.obj U)).fst =
      S.reduction.map prod.fst ≫ (unit S M).hom := by
    have hj := (prodIsProd M (S.reduction.obj U)).conePointUniqueUpToIso_hom_comp
      (prodFanIsLimit M (S.reduction.obj U)) ⟨WalkingPair.left⟩
    change (_ ≫ _ ≫ _) ≫ (prodFan M (S.reduction.obj U)).π.app ⟨WalkingPair.left⟩ = _
    erw [Category.assoc, Category.assoc, hj]
    simp [PreservesLimitPair.iso_hom]
  exact congrArg (fun k : S.reduction.obj (S.embedding.obj M ⨯ U) ⟶ M => k x) h

end StructuredSite

end Manifold

end
