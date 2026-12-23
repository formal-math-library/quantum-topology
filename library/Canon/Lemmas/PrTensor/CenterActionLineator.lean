/-
Lineators of an endofunctor of a monoidal category, for the regular actions, against the
tensor constraint of the action of the Drinfeld centre.
-/
import Canon.Lemmas.PrTensor.CenterAction
import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor

/-!
# Lineators and the action of the Drinfeld centre

Let `F` be an endofunctor of a monoidal category `M` that commutes with the action of `M` on
itself from the left and from the right, with lineators `δₗ F c m : F (c ⊗ m) ⟶ c ⊗ F m` and
`δᵣ F m d : F (m ⊗ d) ⟶ F m ⊗ d`. The tensor constraint
`(m ⊗ m') ⊗ (z ⊗ z') ⟶ (m ⊗ z) ⊗ (m' ⊗ z')` of the action of the Drinfeld centre
(`PrTensorLemmas.actCenterδ`) moves the central object `z` across `m'`.

* `PrTensorLemmas.map_associator_whiskerLeft_comp_δᵣ`: the right lineator against an
  associator followed by a morphism of the acting objects.
* `PrTensorLemmas.map_actCenterδ_comp_δᵣ`, `PrTensorLemmas.map_whiskerLeft_actCenterδ_comp_δᵣ`:
  the right lineators against the tensor constraint, when the central object moves across an
  acting object.
* `PrTensorLemmas.map_actCenterδ_comp_δₗ`, `PrTensorLemmas.map_whiskerLeft_actCenterδ_comp_δₗ`:
  the two lineators against the tensor constraint, when the central object `z` moves across
  the object `m` to which `F` is applied; this needs that the lineators are compatible with
  the associator and that `F` carries the half-braiding of `z` with `m` to that with `F m`.
-/

namespace PrTensorLemmas

open CategoryTheory MonoidalCategory

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe v₁ u₁

variable {M : Type u₁} [Category.{v₁} M] [MonoidalCategory M] (F : M ⥤ M)

section Right

variable [F.RightLinear M]

/-- The associativity law of the right lineator for the regular action, with the associator
of `M`. -/
@[reassoc]
theorem map_associator_hom_comp_δᵣ (m d d' : M) :
    F.map (α_ m d d').hom ≫ δᵣ F m (d ⊗ d') =
      δᵣ F (m ⊗ d) d' ≫ δᵣ F m d ▷ d' ≫ (α_ (F.obj m) d d').hom := by
  have h := δᵣ_associativity_inv F m d d'
  simp only [selRightfAction_actionObj, selRightfAction_actionAssocIso_inv,
    selRightfAction_actionHomLeft] at h
  exact h.symm

/-- The associativity law of the right lineator for the regular action, with the inverse
associator of `M`. -/
@[reassoc]
theorem map_associator_inv_comp_δᵣ (m d d' : M) :
    F.map (α_ m d d').inv ≫ δᵣ F (m ⊗ d) d' ≫ δᵣ F m d ▷ d' =
      δᵣ F m (d ⊗ d') ≫ (α_ (F.obj m) d d').inv := by
  have h := δᵣ_associativity F m d d'
  simp only [selRightfAction_actionObj, selRightfAction_actionAssocIso_hom,
    selRightfAction_actionHomLeft] at h
  exact h.symm

/-- The right lineator for the regular action is natural in the acting object. -/
@[reassoc]
theorem map_whiskerLeft_comp_δᵣ (m : M) {d d' : M} (f : d ⟶ d') :
    F.map (m ◁ f) ≫ δᵣ F m d' = δᵣ F m d ≫ F.obj m ◁ f :=
  δᵣ_naturality_right F m f

/-- The right lineator for the regular action is natural in the object acted on. -/
@[reassoc]
theorem map_whiskerRight_comp_δᵣ {m m' : M} (f : m ⟶ m') (d : M) :
    F.map (f ▷ d) ≫ δᵣ F m' d = δᵣ F m d ≫ F.map f ▷ d :=
  δᵣ_naturality_left F f d

/-- The right lineator against an associator followed by a morphism `g : z ⊗ z' ⟶ y` of the
acting objects: the lineator at `y` after `F (α ≫ m ◁ g)` is the lineators at `z'` and at `z`
followed by `α ≫ F m ◁ g`. -/
theorem map_associator_whiskerLeft_comp_δᵣ (m z z' : M) {y : M} (g : z ⊗ z' ⟶ y) :
    F.map ((α_ m z z').hom ≫ m ◁ g) ≫ δᵣ F m y =
      δᵣ F (m ⊗ z) z' ≫ δᵣ F m z ▷ z' ≫ (α_ (F.obj m) z z').hom ≫ F.obj m ◁ g := by
  rw [F.map_comp, Category.assoc, map_whiskerLeft_comp_δᵣ, ← Category.assoc,
    map_associator_hom_comp_δᵣ]
  simp only [Category.assoc]

/-- The right lineators against the tensor constraint of the action of the Drinfeld centre,
where the central object `z` moves across the acting object `d`. -/
theorem map_actCenterδ_comp_δᵣ (m : M) (z : Center M) (d : M) (z' : Center M) :
    F.map (actCenterδ m z d z') ≫ δᵣ F (m ⊗ z.1) (d ⊗ z'.1) ≫ δᵣ F m z.1 ▷ (d ⊗ z'.1) =
      δᵣ F (m ⊗ d) (z.1 ⊗ z'.1) ≫ δᵣ F m d ▷ (z.1 ⊗ z'.1) ≫
        actCenterδ (F.obj m) z d z' := by
  dsimp only [actCenterδ]
  simp only [F.map_comp, Category.assoc]
  rw [map_associator_inv_comp_δᵣ, map_whiskerLeft_comp_δᵣ_assoc, map_whiskerLeft_comp_δᵣ_assoc,
    map_whiskerLeft_comp_δᵣ_assoc, map_associator_hom_comp_δᵣ_assoc]

/-- The right lineators against a morphism `g : y ⟶ z ⊗ z'` of the acting objects followed by
the tensor constraint of the action of the Drinfeld centre. -/
theorem map_whiskerLeft_actCenterδ_comp_δᵣ (m : M) (z : Center M) (d : M) (z' : Center M)
    {y : M} (g : y ⟶ z.1 ⊗ z'.1) :
    F.map ((m ⊗ d) ◁ g ≫ actCenterδ m z d z') ≫ δᵣ F (m ⊗ z.1) (d ⊗ z'.1) ≫
        δᵣ F m z.1 ▷ (d ⊗ z'.1) =
      δᵣ F (m ⊗ d) y ≫ δᵣ F m d ▷ y ≫ (F.obj m ⊗ d) ◁ g ≫ actCenterδ (F.obj m) z d z' := by
  rw [F.map_comp, Category.assoc, map_actCenterδ_comp_δᵣ, map_whiskerLeft_comp_δᵣ_assoc,
    whisker_exchange_assoc]
  rfl

end Right

section Left

variable [F.LeftLinear M]

/-- The associativity law of the left lineator for the regular action, with the inverse
associator of `M`. -/
@[reassoc]
theorem map_associator_inv_comp_δₗ (c c' m : M) :
    F.map (α_ c c' m).inv ≫ δₗ F (c ⊗ c') m =
      δₗ F c (c' ⊗ m) ≫ c ◁ δₗ F c' m ≫ (α_ c c' (F.obj m)).inv := by
  have h := δₗ_associativity_inv F c c' m
  simp only [selfLeftAction_actionObj, selfLeftAction_actionAssocIso,
    selfLeftAction_actionHomRight] at h
  exact h.symm

/-- The left lineator for the regular action is natural in the object acted on. -/
@[reassoc]
theorem map_whiskerLeft_comp_δₗ (c : M) {m m' : M} (f : m ⟶ m') :
    F.map (c ◁ f) ≫ δₗ F c m' = δₗ F c m ≫ c ◁ F.map f :=
  δₗ_naturality_right F c f

variable [F.RightLinear M]

/-- The lineators against the tensor constraint of the action of the Drinfeld centre, where
the central object `z` moves across the object `m` to which `F` is applied. Here the two
lineators are compatible with the associator (`hmid`) and `F` carries the half-braiding of
`z` with `m` to the half-braiding of `z` with `F m`, through the lineators (`hz`). -/
theorem map_actCenterδ_comp_δₗ
    (hmid : ∀ c m d : M, F.map (α_ c m d).hom ≫ δₗ F c (m ⊗ d) ≫ c ◁ δᵣ F m d =
      δᵣ F (c ⊗ m) d ≫ δₗ F c m ▷ d ≫ (α_ c (F.obj m) d).hom)
    (c : M) (z : Center M) (m : M) (z' : Center M)
    (hz : F.map (z.2.β m).hom ≫ δᵣ F m z.1 = δₗ F z.1 m ≫ (z.2.β (F.obj m)).hom) :
    F.map (actCenterδ c z m z') ≫ δₗ F (c ⊗ z.1) (m ⊗ z'.1) ≫ (c ⊗ z.1) ◁ δᵣ F m z'.1 =
      δᵣ F (c ⊗ m) (z.1 ⊗ z'.1) ≫ δₗ F c m ▷ (z.1 ⊗ z'.1) ≫
        actCenterδ c z (F.obj m) z' := by
  have hz' : F.map (z.2.β m).inv ≫ δₗ F z.1 m = δᵣ F m z.1 ≫ (z.2.β (F.obj m)).inv := by
    rw [Iso.eq_comp_inv, Category.assoc, ← hz, ← F.map_comp_assoc, Iso.inv_hom_id, F.map_id,
      Category.id_comp]
  have hX : F.map (α_ m z.1 z'.1).inv ≫ F.map ((z.2.β m).inv ▷ z'.1) ≫
      F.map (α_ z.1 m z'.1).hom ≫ δₗ F z.1 (m ⊗ z'.1) ≫ z.1 ◁ δᵣ F m z'.1 =
        δᵣ F m (z.1 ⊗ z'.1) ≫ (α_ (F.obj m) z.1 z'.1).inv ≫
          (z.2.β (F.obj m)).inv ▷ z'.1 ≫ (α_ z.1 (F.obj m) z'.1).hom := by
    rw [hmid z.1 m z'.1, map_whiskerRight_comp_δᵣ_assoc, ← comp_whiskerRight_assoc, hz',
      comp_whiskerRight_assoc, map_associator_inv_comp_δᵣ_assoc]
  have hX' := congrArg (fun t => c ◁ t) hX
  simp only [MonoidalCategory.whiskerLeft_comp] at hX'
  dsimp only [actCenterδ]
  simp only [F.map_comp, Category.assoc]
  rw [map_associator_inv_comp_δₗ_assoc, map_whiskerLeft_comp_δₗ_assoc,
    map_whiskerLeft_comp_δₗ_assoc, map_whiskerLeft_comp_δₗ_assoc,
    ← associator_inv_naturality_right, reassoc_of% hX', reassoc_of% (hmid c m (z.1 ⊗ z'.1))]
  rfl

/-- The lineators against a morphism `g : y ⟶ z ⊗ z'` of the acting objects followed by the
tensor constraint of the action of the Drinfeld centre, where the central object `z` moves
across the object `m` to which `F` is applied, under the hypotheses of
`PrTensorLemmas.map_actCenterδ_comp_δₗ`. -/
theorem map_whiskerLeft_actCenterδ_comp_δₗ
    (hmid : ∀ c m d : M, F.map (α_ c m d).hom ≫ δₗ F c (m ⊗ d) ≫ c ◁ δᵣ F m d =
      δᵣ F (c ⊗ m) d ≫ δₗ F c m ▷ d ≫ (α_ c (F.obj m) d).hom)
    (c : M) (z : Center M) (m : M) (z' : Center M)
    (hz : F.map (z.2.β m).hom ≫ δᵣ F m z.1 = δₗ F z.1 m ≫ (z.2.β (F.obj m)).hom)
    {y : M} (g : y ⟶ z.1 ⊗ z'.1) :
    F.map ((c ⊗ m) ◁ g ≫ actCenterδ c z m z') ≫ δₗ F (c ⊗ z.1) (m ⊗ z'.1) ≫
        (c ⊗ z.1) ◁ δᵣ F m z'.1 =
      δᵣ F (c ⊗ m) y ≫ δₗ F c m ▷ y ≫ (c ⊗ F.obj m) ◁ g ≫ actCenterδ c z (F.obj m) z' := by
  rw [F.map_comp, Category.assoc, map_actCenterδ_comp_δₗ F hmid c z m z' hz,
    map_whiskerLeft_comp_δᵣ_assoc, whisker_exchange_assoc]
  rfl

end Left

end PrTensorLemmas
