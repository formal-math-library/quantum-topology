/-
Identity and composite lineators of functors that commute with actions of monoidal
categories.
-/
import Canon.TensorCat.Bimodule
import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor

/-!
# Identity and composite lineators

Mathlib records that a functor commutes with a left or right action of a monoidal category
as instances `F.LeftLinear C` and `F.RightLinear D`. This file gives these structures on
identity functors and on composites, which Mathlib does not have, and shows that the
compatibility of the two lineators with the middle associators of bimodule categories
passes to composites.

* `TensorCat.leftLinearId`, `TensorCat.rightLinearId`: the identity functor, with identity
  lineators.
* `TensorCat.leftLinearComp`, `TensorCat.rightLinearComp`: the composite `F ⋙ G`, with the
  lineators `G (δ F) ≫ δ G`.
* `TensorCat.middle_comp`: compatibility with the middle associators for composites.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe v u

section Lineators

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable {M N P : Type u} [Category.{v} M] [Category.{v} N] [Category.{v} P]

/-- The identity functor commutes with a left action, with identity lineators. -/
@[instance_reducible]
def leftLinearId [MonoidalLeftAction C M] : (𝟭 M).LeftLinear C where
  μₗ c m := 𝟙 (c ⊙ₗ m)
  δₗ c m := 𝟙 (c ⊙ₗ m)
  μₗ_comp_δₗ c m := by simp
  δₗ_comp_μₗ c m := by simp

/-- The composite of two functors that commute with left actions commutes with them. -/
@[instance_reducible]
def leftLinearComp [MonoidalLeftAction C M] [MonoidalLeftAction C N] [MonoidalLeftAction C P]
    (F : M ⥤ N) (G : N ⥤ P) [F.LeftLinear C] [G.LeftLinear C] : (F ⋙ G).LeftLinear C where
  μₗ c m := μₗ G c (F.obj m) ≫ G.map (μₗ F c m)
  δₗ c m := G.map (δₗ F c m) ≫ δₗ G c (F.obj m)
  μₗ_naturality_left f m := by
    simp [← Functor.map_comp]
  μₗ_naturality_right c _ _ f := by
    simp [← Functor.map_comp]
  μₗ_associativity c c' m := by
    simp only [Functor.comp_obj, Functor.comp_map, Category.assoc, ← Functor.map_comp,
      μₗ_associativity]
    simp only [Functor.map_comp, μₗ_associativity_assoc,
      MonoidalLeftAction.actionHomRight_comp, Category.assoc, μₗ_naturality_right_assoc]
  μₗ_unitality m := by
    simp [← Functor.map_comp]
  δₗ_naturality_left f m := by
    simp only [Functor.comp_obj, Functor.comp_map, ← Functor.map_comp_assoc, δₗ_naturality_left]
    simp
  δₗ_naturality_right c _ _ f := by
    simp only [Functor.comp_obj, Functor.comp_map, ← Functor.map_comp_assoc, δₗ_naturality_right]
    simp
  δₗ_associativity c c' m := by
    simp only [Functor.comp_obj, Functor.comp_map, Category.assoc, δₗ_associativity,
      ← Functor.map_comp_assoc]
    simp
  δₗ_unitality_inv m := by
    simp only [Functor.comp_obj, Functor.comp_map, ← Functor.map_comp_assoc,
      ← δₗ_unitality_inv]
  μₗ_comp_δₗ c m := by
    simp only [Functor.comp_obj, Category.assoc, ← Functor.map_comp_assoc,
      Functor.LeftLinear.μₗ_comp_δₗ]
    simp
  δₗ_comp_μₗ c m := by
    simp only [Functor.comp_obj, Category.assoc, Functor.LeftLinear.δₗ_comp_μₗ_assoc,
      ← Functor.map_comp, Functor.LeftLinear.δₗ_comp_μₗ]
    simp

/-- The identity functor commutes with a right action, with identity lineators. -/
@[instance_reducible]
def rightLinearId [MonoidalRightAction C M] : (𝟭 M).RightLinear C where
  μᵣ m c := 𝟙 (m ⊙ᵣ c)
  δᵣ m c := 𝟙 (m ⊙ᵣ c)
  μᵣ_comp_δᵣ c m := by simp
  δᵣ_comp_μᵣ c m := by simp

/-- The composite of two functors that commute with right actions commutes with them. -/
@[instance_reducible]
def rightLinearComp [MonoidalRightAction C M] [MonoidalRightAction C N]
    [MonoidalRightAction C P] (F : M ⥤ N) (G : N ⥤ P) [F.RightLinear C] [G.RightLinear C] :
    (F ⋙ G).RightLinear C where
  μᵣ m c := μᵣ G (F.obj m) c ≫ G.map (μᵣ F m c)
  δᵣ m c := G.map (δᵣ F m c) ≫ δᵣ G (F.obj m) c
  μᵣ_naturality_left f m := by
    simp [← Functor.map_comp]
  μᵣ_naturality_right c _ _ f := by
    simp [← Functor.map_comp]
  μᵣ_associativity m c c' := by
    simp only [Functor.comp_obj, Functor.comp_map, Category.assoc, ← Functor.map_comp,
      μᵣ_associativity]
    simp only [Functor.map_comp, μᵣ_associativity_assoc,
      MonoidalRightAction.comp_actionHomLeft, Category.assoc, μᵣ_naturality_left_assoc]
  μᵣ_unitality m := by
    simp [← Functor.map_comp]
  δᵣ_naturality_left f m := by
    simp only [Functor.comp_obj, Functor.comp_map, ← Functor.map_comp_assoc, δᵣ_naturality_left]
    simp
  δᵣ_naturality_right c _ _ f := by
    simp only [Functor.comp_obj, Functor.comp_map, ← Functor.map_comp_assoc, δᵣ_naturality_right]
    simp
  δᵣ_associativity m c c' := by
    simp only [Functor.comp_obj, Functor.comp_map, Category.assoc, δᵣ_associativity,
      ← Functor.map_comp_assoc]
    simp
  δᵣ_unitality_inv m := by
    simp only [Functor.comp_obj, Functor.comp_map, ← Functor.map_comp_assoc,
      ← δᵣ_unitality_inv]
  μᵣ_comp_δᵣ m c := by
    simp only [Functor.comp_obj, Category.assoc, ← Functor.map_comp_assoc,
      Functor.RightLinear.μᵣ_comp_δᵣ]
    simp
  δᵣ_comp_μᵣ m c := by
    simp only [Functor.comp_obj, Category.assoc, Functor.RightLinear.δᵣ_comp_μᵣ_assoc,
      ← Functor.map_comp, Functor.RightLinear.δᵣ_comp_μᵣ]
    simp

theorem δₗ_leftLinearId [MonoidalLeftAction C M] (c : C) (m : M) :
    letI := leftLinearId (C := C) (M := M)
    δₗ (𝟭 M) c m = 𝟙 (c ⊙ₗ m) :=
  rfl

theorem δₗ_leftLinearComp [MonoidalLeftAction C M] [MonoidalLeftAction C N]
    [MonoidalLeftAction C P] (F : M ⥤ N) (G : N ⥤ P) [F.LeftLinear C] [G.LeftLinear C]
    (c : C) (m : M) :
    letI := leftLinearComp (C := C) F G
    δₗ (F ⋙ G) c m = G.map (δₗ F c m) ≫ δₗ G c (F.obj m) :=
  rfl

theorem δᵣ_rightLinearId [MonoidalRightAction C M] (m : M) (c : C) :
    letI := rightLinearId (C := C) (M := M)
    δᵣ (𝟭 M) m c = 𝟙 (m ⊙ᵣ c) :=
  rfl

theorem δᵣ_rightLinearComp [MonoidalRightAction C M] [MonoidalRightAction C N]
    [MonoidalRightAction C P] (F : M ⥤ N) (G : N ⥤ P) [F.RightLinear C] [G.RightLinear C]
    (m : M) (c : C) :
    letI := rightLinearComp (C := C) F G
    δᵣ (F ⋙ G) m c = G.map (δᵣ F m c) ≫ δᵣ G (F.obj m) c :=
  rfl

end Lineators

section Middle

variable {C D : Type u} [Category.{v} C] [MonoidalCategory C] [Category.{v} D]
  [MonoidalCategory D]
variable {M N P : Type u} [Category.{v} M] [Category.{v} N] [Category.{v} P]
  [MonoidalLeftAction C M] [MonoidalRightAction D M] [BimoduleCategory C D M]
  [MonoidalLeftAction C N] [MonoidalRightAction D N] [BimoduleCategory C D N]
  [MonoidalLeftAction C P] [MonoidalRightAction D P] [BimoduleCategory C D P]

/-- If the lineators of `F` and of `G` are compatible with the middle associators of
bimodule categories, then so are the composite lineators of `F ⋙ G`. -/
theorem middle_comp (F : M ⥤ N) (G : N ⥤ P) [F.LeftLinear C] [F.RightLinear D]
    [G.LeftLinear C] [G.RightLinear D]
    (hF : ∀ (c : C) (m : M) (d : D),
      F.map (BimoduleCategory.middleAssocIso c m d).hom ≫ δₗ F c (m ⊙ᵣ d) ≫
          (c ⊴ₗ δᵣ F m d) =
        δᵣ F (c ⊙ₗ m) d ≫ (δₗ F c m ⊵ᵣ d) ≫
          (BimoduleCategory.middleAssocIso c (F.obj m) d).hom)
    (hG : ∀ (c : C) (n : N) (d : D),
      G.map (BimoduleCategory.middleAssocIso c n d).hom ≫ δₗ G c (n ⊙ᵣ d) ≫
          (c ⊴ₗ δᵣ G n d) =
        δᵣ G (c ⊙ₗ n) d ≫ (δₗ G c n ⊵ᵣ d) ≫
          (BimoduleCategory.middleAssocIso c (G.obj n) d).hom)
    (c : C) (m : M) (d : D) :
    letI := leftLinearComp (C := C) F G
    letI := rightLinearComp (C := D) F G
    (F ⋙ G).map (BimoduleCategory.middleAssocIso c m d).hom ≫ δₗ (F ⋙ G) c (m ⊙ᵣ d) ≫
        (c ⊴ₗ δᵣ (F ⋙ G) m d) =
      δᵣ (F ⋙ G) (c ⊙ₗ m) d ≫ (δₗ (F ⋙ G) c m ⊵ᵣ d) ≫
        (BimoduleCategory.middleAssocIso c ((F ⋙ G).obj m) d).hom := by
  have hF' := hF c m d
  have hG' := hG c (F.obj m) d
  simp only [δₗ_leftLinearComp, δᵣ_rightLinearComp, Functor.comp_obj, Functor.comp_map]
  calc
    _ = G.map (F.map (BimoduleCategory.middleAssocIso c m d).hom ≫
          δₗ F c (m ⊙ᵣ d) ≫ (c ⊴ₗ δᵣ F m d)) ≫
          δₗ G c (F.obj m ⊙ᵣ d) ≫ (c ⊴ₗ δᵣ G (F.obj m) d) := by
      simp [MonoidalLeftAction.actionHomRight_comp]
    _ = _ := by
      rw [hF']
      simp only [Functor.map_comp, Category.assoc, hG', MonoidalRightAction.comp_actionHomLeft]
      simp

end Middle

end TensorCat
