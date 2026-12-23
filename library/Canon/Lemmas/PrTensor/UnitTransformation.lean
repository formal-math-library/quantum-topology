/-
Transformations from the identity to a linear endofunctor of the category of vector spaces.
-/
import Canon.PrTensor.FramedFieldTheory.StateSpace

/-!
# Transformations out of the identity endofunctor

Let `G` be an endofunctor of a monoidal category `C` that commutes with the left action of `C` on
itself.  A point of the value of `G` at the unit gives a transformation from the identity functor
to `G`, which commutes with the left action too.  For the category of vector spaces over a field it
also commutes with the right action.  So the vectors of the value of a bimodule endofunctor at the
field are the images of `1` under the bimodule transformations from the identity to it.

* `Supplements.ofUnitPoint G v`: the transformation of a point `v` of the value of `G` at the unit.
* `Supplements.exists_evalAtField_map_one`: every vector of the value at the field is
  the image of `1` under a bimodule transformation.
-/

universe u

open CategoryTheory MonoidalCategory TensorProduct TensorCat PrTensor PrTensor.TensPresentation
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.OplaxRightLinear Functor.LeftLinear

namespace Supplements

section

variable {C : Type*} [Category* C] [MonoidalCategory C] (G : C ⥤ C) [G.LeftLinear C]

/-- The transformation from the identity to `G` that a point `v` of the value at the unit gives. -/
def ofUnitPoint (v : 𝟙_ C ⟶ G.obj (𝟙_ C)) : 𝟭 C ⟶ G where
  app x := (ρ_ x).inv ≫ x ◁ v ≫ μₗ G x (𝟙_ C) ≫ G.map (ρ_ x).hom
  naturality x y f := by
    have h : f ▷ G.obj (𝟙_ C) ≫ μₗ G y (𝟙_ C) = μₗ G x (𝟙_ C) ≫ G.map (f ▷ 𝟙_ C) :=
      μₗ_naturality_left G f (𝟙_ C)
    simp only [Functor.id_map, Functor.id_obj, Category.assoc]
    rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, reassoc_of% h, ← G.map_comp,
      ← G.map_comp, rightUnitor_naturality]

/-- The component at the unit is the given point. -/
theorem ofUnitPoint_app_unit (v : 𝟙_ C ⟶ G.obj (𝟙_ C)) : (ofUnitPoint G v).app (𝟙_ C) = v := by
  have h : μₗ G (𝟙_ C) (𝟙_ C) ≫ G.map (λ_ (𝟙_ C)).hom = (λ_ (G.obj (𝟙_ C))).hom :=
    (μₗ_unitality G (C := C) (𝟙_ C)).symm
  change (ρ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ v ≫ μₗ G (𝟙_ C) (𝟙_ C) ≫ G.map (ρ_ (𝟙_ C)).hom = v
  rw [← unitors_equal, h, leftUnitor_naturality, ← unitors_inv_equal, Iso.inv_hom_id_assoc]

/-- The transformation of a point commutes with the left action. -/
theorem whiskerLeft_ofUnitPoint_app (v : 𝟙_ C ⟶ G.obj (𝟙_ C)) (c m : C) :
    c ◁ (ofUnitPoint G v).app m = (ofUnitPoint G v).app (c ⊗ m) ≫ δₗ G c m := by
  have h₁ : c ◁ G.map (ρ_ m).hom ≫ μₗ G c m = μₗ G c (m ⊗ 𝟙_ C) ≫ G.map (c ◁ (ρ_ m).hom) :=
    μₗ_naturality_right G c (ρ_ m).hom
  have h₂ : μₗ G (c ⊗ m) (𝟙_ C) ≫ G.map (α_ c m (𝟙_ C)).hom =
      (α_ c m (G.obj (𝟙_ C))).hom ≫ c ◁ μₗ G m (𝟙_ C) ≫ μₗ G c (m ⊗ 𝟙_ C) :=
    μₗ_associativity G c m (𝟙_ C)
  have h₃ : (ofUnitPoint G v).app (c ⊗ m) = c ◁ (ofUnitPoint G v).app m ≫ μₗ G c m := by
    change (ρ_ (c ⊗ m)).inv ≫ (c ⊗ m) ◁ v ≫ μₗ G (c ⊗ m) (𝟙_ C) ≫ G.map (ρ_ (c ⊗ m)).hom =
      c ◁ ((ρ_ m).inv ≫ m ◁ v ≫ μₗ G m (𝟙_ C) ≫ G.map (ρ_ m).hom) ≫ μₗ G c m
    rw [whiskerLeft_comp, whiskerLeft_comp, whiskerLeft_comp, Category.assoc, Category.assoc,
      Category.assoc, h₁, rightUnitor_tensor_hom, G.map_comp, reassoc_of% h₂]
    simp
  have h₄ : μₗ G c m ≫ δₗ G c m = 𝟙 _ := μₗ_comp_δₗ G c m
  rw [h₃, Category.assoc, h₄]
  exact (Category.comp_id _).symm

/-- The transformation of a point commutes with the right action on maps out of the unit. -/
theorem whiskerLeft_comp_ofUnitPoint_app_whiskerRight [G.RightLinear C]
    (v : 𝟙_ C ⟶ G.obj (𝟙_ C)) (m : C) {d : C} (f : 𝟙_ C ⟶ d) :
    m ◁ f ≫ (ofUnitPoint G v).app m ▷ d =
      m ◁ f ≫ (ofUnitPoint G v).app (m ⊗ d) ≫ δᵣ G m d := by
  have h₁ : δᵣ G m (𝟙_ C) ≫ (ρ_ (G.obj m)).hom = G.map (ρ_ m).hom := δᵣ_unitality_hom G m
  have h₂ : G.map (m ◁ f) ≫ δᵣ G m d = δᵣ G m (𝟙_ C) ≫ G.obj m ◁ f := δᵣ_naturality_right G m f
  have h₃ : ∀ {x y : C} (f : x ⟶ y),
      f ≫ (ofUnitPoint G v).app y = (ofUnitPoint G v).app x ≫ G.map f :=
    fun f => (ofUnitPoint G v).naturality f
  have h₄ : (ofUnitPoint G v).app m ▷ 𝟙_ C =
      (ofUnitPoint G v).app (m ⊗ 𝟙_ C) ≫ δᵣ G m (𝟙_ C) := by
    rw [← cancel_mono (ρ_ (G.obj m)).hom, Category.assoc, h₁, ← h₃]
    exact rightUnitor_naturality _
  rw [reassoc_of% (h₃ (m ◁ f)), h₂, ← reassoc_of% h₄]
  exact whisker_exchange _ _

end

variable {k : Type u} [Field k]

/-- For vector spaces the transformation of a point commutes with the right action. -/
theorem ofUnitPoint_app_whiskerRight (G : ModuleCat.{u} k ⥤ ModuleCat.{u} k)
    [G.LeftLinear (ModuleCat.{u} k)] [G.RightLinear (ModuleCat.{u} k)]
    (v : 𝟙_ (ModuleCat.{u} k) ⟶ G.obj (𝟙_ (ModuleCat.{u} k))) (m d : ModuleCat.{u} k) :
    (ofUnitPoint G v).app m ▷ d = (ofUnitPoint G v).app (m ⊗ d) ≫ δᵣ G m d := by
  refine ModuleCat.MonoidalCategory.tensor_ext fun x y => ?_
  let h : 𝟙_ (ModuleCat.{u} k) ⟶ d := ModuleCat.ofHom (LinearMap.toSpanSingleton k d y)
  have hy : h.hom (1 : k) = y := LinearMap.toSpanSingleton_apply_one k d y
  have := congrArg (fun t => t.hom (x ⊗ₜ (1 : k)))
    (whiskerLeft_comp_ofUnitPoint_app_whiskerRight G v m h)
  rw [← hy]
  exact this

/-- Every vector of the value of a bimodule endofunctor of the category of vector spaces at the
field is the image of `1` under a bimodule transformation from the identity. -/
theorem exists_evalAtField_map_one (g : unitBimod k ⟶ unitBimod k) (v : unitValue g) :
    ∃ η : 𝟙 (unitBimod k) ⟶ g,
      (evalAtField.map η).hom (show unitValue (𝟙 (unitBimod k)) from (1 : k)) = v := by
  let G : ModuleCat.{u} k ⥤ ModuleCat.{u} k := g.toBimoduleFunctor.toFunctor
  let _ : G.LeftLinear (ModuleCat.{u} k) := g.toBimoduleFunctor.leftLinear
  let _ : G.RightLinear (ModuleCat.{u} k) := g.toBimoduleFunctor.rightLinear
  let f : 𝟙_ (ModuleCat.{u} k) ⟶ G.obj (𝟙_ (ModuleCat.{u} k)) :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton k (unitValue g) v)
  refine ⟨⟨ofUnitPoint G f, fun c m => ?_, fun m d => ?_⟩, ?_⟩
  · exact (Category.id_comp _).trans (whiskerLeft_ofUnitPoint_app G f c m)
  · exact (Category.id_comp _).trans (ofUnitPoint_app_whiskerRight G f m d)
  · have h := congrArg (fun t => t.hom (1 : k)) (ofUnitPoint_app_unit G f)
    exact h.trans (LinearMap.toSpanSingleton_apply_one k (unitValue g) v)

end Supplements
