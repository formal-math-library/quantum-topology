import Canon.Lemmas.Published5.StringNet.BoundaryClass
import Canon.Lemmas.Published5.StringNet.CircleRetract

/-!
# Products of objects on the single circles

## Main definitions and results

* `Published5.StringNet.boxProduct`: the product `⊠ Y a` of objects `Y a` on the single circles.
* `Published5.StringNet.boxIn`, `Published5.StringNet.boxOut`: families of morphisms from a boundary
  value, and to one, as morphisms from and to the product.
* `Published5.StringNet.boxIn_comp_boxOut`, `Published5.StringNet.boxOut_comp_boxIn`: they are
  composed circle by circle.
-/

open CategoryTheory MonoidalCategory TensorCat Idempotents PiTensorProduct
open BordismPresentation.StringNet
open scoped Manifold

universe w v u

namespace Published5.StringNet

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsFusion k C] {A : Type} [Fintype A]

open scoped Classical in
/-- Matrices on the single circles are multiplied circle by circle. -/
theorem sum_tprod_comp {ι : A → Type} [∀ a, Fintype (ι a)] {V W : A → CircleValue C}
    {U : ∀ a, ι a → CircleValue C}
    (f : ∀ a j, CircleCat.obj k (V a) ⟶ CircleCat.obj k (U a j))
    (g : ∀ a j, CircleCat.obj k (U a j) ⟶ CircleCat.obj k (W a)) :
    ∑ j : ∀ a, ι a, CategoryStruct.comp (X := CirclesCat.obj k V)
        (Y := CirclesCat.obj k fun a => U a (j a)) (Z := CirclesCat.obj k W)
        (tprod k fun a => f a (j a)) (tprod k fun a => g a (j a)) =
      tprod k fun a => ∑ j, f a j ≫ g a j :=
  (Finset.sum_congr rfl fun _ _ => map₂_tprod_tprod ..).trans
    (MultilinearMap.map_sum (tprod k) fun a j => f a j ≫ g a j).symm

variable (Y : A → Karoubi (Mat_ (CircleCat k C)))

open scoped Classical in
/-- The product `⊠ Y a` of objects `Y a` on the single circles. -/
noncomputable def boxProduct : Karoubi (Mat_ (CirclesCat k C A)) where
  X := { ι := ∀ a, (Y a).X.ι
         X := fun i => CirclesCat.obj k fun a => (Y a).X.X (i a) }
  p := fun i j => tprod k fun a => (Y a).p (i a) (j a)
  idem := by
    ext i j
    refine (sum_tprod_comp k (fun a => (Y a).p (i a)) fun a l => (Y a).p l (j a)).trans ?_
    exact congrArg _ (funext fun a => congrFun (congrFun (Y a).idem (i a)) (j a))

variable {Y}

/-- A family of morphisms from a boundary value as a morphism to the product. -/
noncomputable def boxIn {V : A → CircleValue C}
    (φ : ∀ a, (circleEmbedding k C).obj (CircleCat.obj k (V a)) ⟶ Y a) :
    (circlesEmbedding k C A).obj (CirclesCat.obj k V) ⟶ boxProduct k Y where
  f := fun _ j => tprod k fun a => (φ a).f ⟨⟩ (j a)
  comm := by
    refine (Category.id_comp _).trans ?_
    ext i j
    refine (sum_tprod_comp k (fun a => (φ a).f ⟨⟩) fun a l => (Y a).p l (j a)).trans ?_
    exact congrArg _ (funext fun a => congrFun (congrFun (Karoubi.comp_p (φ a)) ⟨⟩) (j a))

/-- Morphisms of the completion of the category of boundary values on the circle have multiples. -/
noncomputable instance : Linear k (Karoubi (Mat_ (CircleCat k C))) :=
  letI := matCompletionLinear k (CircleCat k C)
  Karoubi.linear k

variable (Y) in
/-- The morphism to the product is linear in each morphism of the family. -/
noncomputable def boxInMap (V : A → CircleValue C) :
    MultilinearMap k (fun a => (circleEmbedding k C).obj (CircleCat.obj k (V a)) ⟶ Y a)
      ((circlesEmbedding k C A).obj (CirclesCat.obj k V) ⟶ boxProduct k Y) :=
  let ev (a : A) (j : (Y a).X.ι) : ((circleEmbedding k C).obj (CircleCat.obj k (V a)) ⟶ Y a) →ₗ[k]
      (CircleCat.obj k (V a) ⟶ (Y a).X.X j) :=
    { toFun φ := φ.f ⟨⟩ j
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  { toFun := boxIn k
    map_update_add' φ a x y := by
      ext i j
      exact ((PiTensorProduct.tprod k).compLinearMap fun a => ev a (j a)).map_update_add φ a x y
    map_update_smul' φ a r x := by
      ext i j
      exact ((PiTensorProduct.tprod k).compLinearMap fun a => ev a (j a)).map_update_smul φ a r x }

theorem map_comp_boxIn {V W : A → CircleValue C}
    (f : ∀ a, CircleCat.obj k (V a) ⟶ CircleCat.obj k (W a))
    (φ : ∀ a, (circleEmbedding k C).obj (CircleCat.obj k (W a)) ⟶ Y a) :
    (circlesEmbedding k C A).map (X := CirclesCat.obj k V) (Y := CirclesCat.obj k W) (tprod k f) ≫
        boxIn k φ = boxIn k fun a => (circleEmbedding k C).map (f a) ≫ φ a := by
  ext i j
  refine (Fintype.sum_unique fun _ : PUnit => _).trans ((map₂_tprod_tprod ..).trans ?_)
  exact congrArg _ (funext fun a =>
    (Fintype.sum_unique fun _ : PUnit => f a ≫ (φ a).f ⟨⟩ (j a)).symm)

/-- A family of morphisms to a boundary value as a morphism from the product. -/
noncomputable def boxOut {W : A → CircleValue C}
    (ψ : ∀ a, Y a ⟶ (circleEmbedding k C).obj (CircleCat.obj k (W a))) :
    boxProduct k Y ⟶ (circlesEmbedding k C A).obj (CirclesCat.obj k W) where
  f := fun i _ => tprod k fun a => (ψ a).f (i a) ⟨⟩
  comm := by
    refine (congrArg _ (Category.comp_id _)).trans ?_
    ext i j
    refine (sum_tprod_comp k (fun a => (Y a).p (i a)) fun a l => (ψ a).f l ⟨⟩).trans ?_
    exact congrArg _ (funext fun a => congrFun (congrFun (Karoubi.p_comp (ψ a)) (i a)) ⟨⟩)

theorem boxIn_comp_boxOut {V W : A → CircleValue C}
    {φ : ∀ a, (circleEmbedding k C).obj (CircleCat.obj k (V a)) ⟶ Y a}
    {ψ : ∀ a, Y a ⟶ (circleEmbedding k C).obj (CircleCat.obj k (W a))}
    {f : ∀ a, CircleCat.obj k (V a) ⟶ CircleCat.obj k (W a)}
    (h : ∀ a, φ a ≫ ψ a = (circleEmbedding k C).map (f a)) :
    boxIn k φ ≫ boxOut k ψ = (circlesEmbedding k C A).map (X := CirclesCat.obj k V)
      (Y := CirclesCat.obj k W) (tprod k f) := by
  ext i j
  refine (sum_tprod_comp k (fun a => (φ a).f ⟨⟩) fun a l => (ψ a).f l ⟨⟩).trans ?_
  exact congrArg _ (funext fun a =>
    congrFun (congrFun (congrArg Karoubi.Hom.f (h a)) ⟨⟩) ⟨⟩)

theorem boxOut_comp_boxIn {V : A → CircleValue C}
    {φ : ∀ a, (circleEmbedding k C).obj (CircleCat.obj k (V a)) ⟶ Y a}
    {ψ : ∀ a, Y a ⟶ (circleEmbedding k C).obj (CircleCat.obj k (V a))}
    (h : ∀ a, ψ a ≫ φ a = 𝟙 (Y a)) : boxOut k ψ ≫ boxIn k φ = 𝟙 (boxProduct k Y) := by
  ext i j
  refine (Fintype.sum_unique fun _ : PUnit => _).trans ((map₂_tprod_tprod ..).trans ?_)
  refine congrArg _ (funext fun a => Eq.trans ?_
    (congrFun (congrFun (congrArg Karoubi.Hom.f (h a)) (i a)) (j a)))
  exact (Fintype.sum_unique fun _ : PUnit => (ψ a).f (i a) ⟨⟩ ≫ (φ a).f ⟨⟩ (j a)).symm

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {c : Collars σ A}

/-- String nets on annuli pass from the string net to the family of morphisms. -/
theorem pair_boxIn_insertSpace {V W : A → CircleValue C}
    (φ : ∀ a, (circleEmbedding k C).obj (CircleCat.obj k (W a)) ⟶ Y a)
    (f : ∀ a, CircleCat.obj k (V a) ⟶ CircleCat.obj k (W a))
    (z : SpaceWithLegs k σ c.interior (c.value V)) :
    BoundarySpace.pair k W (boxIn k φ) (c.insertSpace k f z) =
      BoundarySpace.pair k V (boxIn k fun a => (circleEmbedding k C).map (f a) ≫ φ a) z :=
  (congrArg (BoundarySpace.pair k W _) (LinearMap.congr_fun (c.act_tprod k f).symm z)).trans
    ((BoundarySpace.pair_act k _ _ z).trans
      (congrArg (fun ψ => BoundarySpace.pair k V ψ z) (map_comp_boxIn k f φ)))

end Published5.StringNet
