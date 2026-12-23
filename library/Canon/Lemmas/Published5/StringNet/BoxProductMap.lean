import Canon.Lemmas.Published5.StringNet.BoxProduct

/-!
# Products of morphisms on the single circles

The product of objects on the single circles is functorial, so the string nets of a surface with
boundary depend on the objects at the circles up to isomorphism only.

## Main definitions and results

* `Published5.StringNet.boxProductMap`: the product of a family of morphisms on the single circles.
* `Published5.StringNet.boxMap`: another name for `Published5.StringNet.boxProductMap`.
* `Published5.StringNet.nonempty_boundarySpace_boxProduct_equiv`: isomorphic objects at the circles
  give the same string nets.
-/

open CategoryTheory MonoidalCategory TensorCat Idempotents PiTensorProduct
open BordismPresentation.StringNet
open scoped Manifold

universe w v u

namespace Published5.StringNet

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsFusion k C] {A : Type} [Fintype A]
  {Y Y' Y'' : A → Karoubi (Mat_ (CircleCat k C))}

/-- The product of a family of morphisms on the single circles. -/
noncomputable def boxProductMap (g : ∀ a, Y a ⟶ Y' a) : boxProduct k Y ⟶ boxProduct k Y' where
  f := fun i j => tprod k fun a => (g a).f (i a) (j a)
  comm := by
    refine (congrArg (CategoryStruct.comp (boxProduct k Y).p) (?_ : _ = _)).trans
      (?_ : _ ≫ (fun i j => tprod k fun a => (g a).f (i a) (j a) :
        (boxProduct k Y).X ⟶ (boxProduct k Y').X) = _)
    · ext i j
      refine (sum_tprod_comp k (fun a => (g a).f (i a)) fun a l => (Y' a).p l (j a)).trans ?_
      exact congrArg _ (funext fun a => congrFun (congrFun (Karoubi.comp_p (g a)) (i a)) (j a))
    · ext i j
      refine (sum_tprod_comp k (fun a => (Y a).p (i a)) fun a l => (g a).f l (j a)).trans ?_
      exact congrArg _ (funext fun a => congrFun (congrFun (Karoubi.p_comp (g a)) (i a)) (j a))

theorem boxProductMap_comp (g : ∀ a, Y a ⟶ Y' a) (g' : ∀ a, Y' a ⟶ Y'' a) :
    boxProductMap k g ≫ boxProductMap k g' = boxProductMap k fun a => g a ≫ g' a := by
  ext i j
  exact sum_tprod_comp k (fun a => (g a).f (i a)) fun a l => (g' a).f l (j a)

/-- A morphism on each circle as a morphism of the products. -/
noncomputable abbrev boxMap (φ : ∀ a, Y a ⟶ Y' a) : boxProduct k Y ⟶ boxProduct k Y' :=
  boxProductMap k φ

theorem boxMap_comp (φ : ∀ a, Y a ⟶ Y' a) (ψ : ∀ a, Y' a ⟶ Y'' a) :
    boxMap k φ ≫ boxMap k ψ = boxMap k fun a => φ a ≫ ψ a :=
  boxProductMap_comp k φ ψ

theorem boxMap_id : boxMap k (fun a => 𝟙 (Y a)) = 𝟙 (boxProduct k Y) :=
  rfl

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}

/-- **Isomorphic objects on the circles of a surface** have isomorphic spaces of string nets. -/
theorem nonempty_boundarySpace_boxProduct_equiv (c : Collars σ A)
    (h : ∀ a, Nonempty (Y a ≅ Y' a)) :
    Nonempty (BoundarySpace k c (boxProduct k Y) ≃ₗ[k] BoundarySpace k c (boxProduct k Y')) := by
  have e : ∀ a, Y a ≅ Y' a := fun a => (h a).some
  refine ⟨.ofLinearMap (BoundarySpace.map k (boxProductMap k fun a => (e a).hom))
    (BoundarySpace.map k (boxProductMap k fun a => (e a).inv)) ?_ ?_⟩ <;>
  · refine LinearMap.ext fun z => ?_
    rw [LinearMap.comp_apply, BoundarySpace.map_map, boxProductMap_comp]
    simp only [Iso.hom_inv_id, Iso.inv_hom_id]
    exact BoundarySpace.map_id k z

end Published5.StringNet
