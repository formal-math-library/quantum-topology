import Canon.Lemmas.Published5.StringNet.BoxProduct

/-!
# Isomorphic objects on the boundary circles

The string-net space of a surface with an object of the completed category of boundary values on
each boundary circle depends only on the isomorphism classes of these objects.

## Main definitions

* `RefinedNotions.StringNet.boundarySpaceCongr`: isomorphic objects on the boundary give isomorphic
  spaces.
* `RefinedNotions.StringNet.boxMatrix`, `RefinedNotions.StringNet.boxMap`: a family of morphisms as a
  matrix on all circles, and as a morphism of the products.

## Main results

* `RefinedNotions.StringNet.nonempty_boundarySpace_congr`: isomorphic objects on the single circles
  give isomorphic spaces.
-/

namespace RefinedNotions.StringNet

open CategoryTheory MonoidalCategory TensorCat Idempotents PiTensorProduct
open BordismPresentation.StringNet Published5.StringNet
open scoped Manifold

universe w s v u

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsFusion k C] {A : Type} [Fintype A] {S : Type s} [TopologicalSpace S]
  [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}
  (c : Collars σ A)

/-- The isomorphism of string-net spaces given by an isomorphism of the objects on the boundary. -/
noncomputable def boundarySpaceCongr {Z Z' : Karoubi (Mat_ (CirclesCat k C A))} (e : Z ≅ Z') :
    BoundarySpace k c Z ≃ₗ[k] BoundarySpace k c Z' :=
  .ofLinearMap (BoundarySpace.map k e.hom) (BoundarySpace.map k e.inv)
    (LinearMap.ext fun z => (BoundarySpace.map_map k _ _ z).trans
      ((congrArg (fun g => BoundarySpace.map k g z) e.inv_hom_id).trans (BoundarySpace.map_id k z)))
    (LinearMap.ext fun z => (BoundarySpace.map_map k _ _ z).trans
      ((congrArg (fun g => BoundarySpace.map k g z) e.hom_inv_id).trans (BoundarySpace.map_id k z)))

variable {Y Y' Y'' : A → Karoubi (Mat_ (CircleCat k C))}

/-- A family of morphisms of objects on the single circles as a matrix on all circles. -/
noncomputable def boxMatrix (φ : ∀ a, Y a ⟶ Y' a) : (boxProduct k Y).X ⟶ (boxProduct k Y').X :=
  fun (i : ∀ a, (Y a).X.ι) (j : ∀ a, (Y' a).X.ι) => tprod k fun a => (φ a).f (i a) (j a)

open scoped Classical in
theorem boxMatrix_comp (φ : ∀ a, Y a ⟶ Y' a) (ψ : ∀ a, Y' a ⟶ Y'' a) :
    boxMatrix k φ ≫ boxMatrix k ψ = boxMatrix k fun a => φ a ≫ ψ a := by
  ext i j
  exact sum_tprod_comp k (fun a => (φ a).f (i a)) fun a l => (ψ a).f l (j a)

/-- A family of morphisms of objects on the single circles as a morphism of their products. -/
noncomputable def boxMap (φ : ∀ a, Y a ⟶ Y' a) : boxProduct k Y ⟶ boxProduct k Y' where
  f := boxMatrix k φ
  comm := (congrArg (boxMatrix k (fun a => 𝟙 (Y a)) ≫ ·)
    ((boxMatrix_comp k φ fun a => 𝟙 (Y' a)).trans
      (congrArg (boxMatrix k) (funext fun a => Category.comp_id (φ a))))).trans
    ((boxMatrix_comp k _ φ).trans (congrArg (boxMatrix k) (funext fun a => Category.id_comp (φ a))))

/-- **Isomorphic objects on the boundary circles give isomorphic string-net spaces.** -/
theorem nonempty_boundarySpace_congr (e : ∀ a, Nonempty (Y a ≅ Y' a)) :
    Nonempty (BoundarySpace k c (boxProduct k Y) ≃ₗ[k] BoundarySpace k c (boxProduct k Y')) :=
  ⟨boundarySpaceCongr k c
    { hom := boxMap k fun a => (e a).some.hom
      inv := boxMap k fun a => (e a).some.inv
      hom_inv_id := Karoubi.hom_ext _ _ ((boxMatrix_comp k _ _).trans
        (congrArg (boxMatrix k) (funext fun a => (e a).some.hom_inv_id)))
      inv_hom_id := Karoubi.hom_ext _ _ ((boxMatrix_comp k _ _).trans
        (congrArg (boxMatrix k) (funext fun a => (e a).some.inv_hom_id))) }⟩

end RefinedNotions.StringNet
