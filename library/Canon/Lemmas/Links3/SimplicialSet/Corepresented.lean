/-
Natural families of maps out of a corepresented diagram of simplicial sets.
-/
import Canon.Lemmas.SimplicialPresheaf.MappingSpaceInvariance

/-!
# Natural maps out of a corepresented diagram

The diagram corepresented by an object `j` has the value `Hom(j, i)`, as a constant simplicial set,
at the object `i`.  A natural family of maps from it to a diagram `Y` is the same as a family of
points of `Y j`, the values at the identity of `j`.

## Main results

* `Published3.corepresentedAction`: the natural family of maps given by points of `Y j`.
* `Published3.corepresentedAction_comp`: every natural family is given by its values at the
  identity.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite SimplicialPresheaf

noncomputable section

namespace Published3

variable {J : Type u} [SmallCategory J] (j : J) (Y : J ⥤ SSet.{u}) {K : SSet.{u}}

/-- The natural family of maps out of the diagram corepresented by `j` that is given by the points
of `Y j`: a morphism `g` from `j` sends a point to its image under `Y g`. -/
def corepresentedAction :
    (coyoneda.obj (op j) ⋙ Functor.const SimplexCategoryᵒᵖ) ⋙ tensorRight (Y.obj j) ⟶ Y where
  app i :=
    { app := fun U ↦ ↾fun p ↦ (Y.map p.1).app U p.2
      naturality := fun U V f ↦ by
        ext ⟨g, y⟩
        exact NatTrans.naturality_apply (Y.map g) f y }
  naturality i i' g := by
    ext U ⟨f, y⟩
    exact ConcreteCategory.congr_hom (congr_app (Y.map_comp f g) U) y

variable {j Y}

/-- Every natural family of maps is given by its values at the identity of `j`. -/
theorem corepresentedAction_comp
    (φ : (coyoneda.obj (op j) ⋙ Functor.const SimplexCategoryᵒᵖ) ⋙ tensorRight K ⟶ Y) :
    Functor.whiskerLeft (coyoneda.obj (op j) ⋙ Functor.const SimplexCategoryᵒᵖ)
      ((tensoringRight SSet.{u}).map (lift (SSet.const (𝟙 j)) (𝟙 K) ≫ φ.app j)) ≫
        corepresentedAction j Y = φ := by
  ext i U ⟨g, k⟩
  let x : (((coyoneda.obj (op j) ⋙ Functor.const SimplexCategoryᵒᵖ) ⋙ tensorRight K).obj j).obj U :=
    (𝟙 j, k)
  exact (congrArg (fun ψ ↦ ψ.app U x) (φ.naturality (X := j) (Y := i) g)).symm.trans
    (congrArg (fun f : j ⟶ i ↦ (φ.app i).app U (f, k)) (Category.id_comp g))

/-- The value at the identity of `j` of the family given by the points of `Y j` is the identity. -/
theorem lift_comp_corepresentedAction :
    lift (SSet.const (𝟙 j)) (𝟙 (Y.obj j)) ≫ (corepresentedAction j Y).app j = 𝟙 (Y.obj j) := by
  ext U y
  exact ConcreteCategory.congr_hom (congr_app (Y.map_id j) U) y

/-- The value at the identity of a natural family of maps. -/
theorem comp_lift_app (i : K ⟶ mappingSpace (coyoneda.obj (op j) ⋙ Functor.const _) Y) :
    i ≫ lift (SSet.const (𝟙 j)) (𝟙 _) ≫ (homEquiv (𝟙 (mappingSpace
      (coyoneda.obj (op j) ⋙ Functor.const SimplexCategoryᵒᵖ) Y))).app j =
        lift (SSet.const (𝟙 j)) (𝟙 K) ≫ (homEquiv i).app j := by
  have h := homEquiv_comp i (𝟙 (mappingSpace (coyoneda.obj (op j) ⋙ Functor.const _) Y))
  rw [Category.comp_id] at h
  rw [h]
  ext U k
  rfl

/-- A natural family of maps is the action on its value at the identity. -/
theorem lift_app_comp_homEquiv_symm :
    (lift (SSet.const (𝟙 j)) (𝟙 _) ≫ (homEquiv (𝟙 (mappingSpace
      (coyoneda.obj (op j) ⋙ Functor.const SimplexCategoryᵒᵖ) Y))).app j) ≫
        homEquiv.symm (corepresentedAction j Y) = 𝟙 _ := by
  apply homEquiv.injective
  rw [homEquiv_comp, Equiv.apply_symm_apply]
  exact corepresentedAction_comp _

/-- The value at the identity of the action on a point is this point. -/
theorem homEquiv_symm_comp_lift_app :
    homEquiv.symm (corepresentedAction j Y) ≫ lift (SSet.const (𝟙 j)) (𝟙 _) ≫
      (homEquiv (𝟙 (mappingSpace
        (coyoneda.obj (op j) ⋙ Functor.const SimplexCategoryᵒᵖ) Y))).app j = 𝟙 _ := by
  rw [comp_lift_app, Equiv.apply_symm_apply]
  exact lift_comp_corepresentedAction

end Published3

end
