import Canon.Other.Proofs.Category.RightExactLinear
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# Bimodule categories over linear monoidal categories

A bimodule category over linear monoidal categories `C` and `D` is a linear category with
a left action of `C` and a right action of `D`, each bilinear and right exact in each variable,
and a coherent isomorphism `(c ⊙ₗ m) ⊙ᵣ d ≅ c ⊙ₗ (m ⊙ᵣ d)`. Bimodule functors and their
transformations form a category.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction

namespace Canon

universe w v₁ v₂ v₃ v₄ v₅ u₁ u₂ u₃ u₄ u₅

variable (k : Type w) [CommRing k]

section

variable (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  (D : Type u₂) [Category.{v₂} D] [MonoidalCategory D] [Preadditive D] [Linear k D]
  (M : Type u₃) [Category.{v₃} M] [Preadditive M] [Linear k M]

/-- The coherence data that make a left action of `C` and a right action of `D` on `M` commute:
a natural isomorphism `(c ⊙ₗ m) ⊙ᵣ d ≅ c ⊙ₗ (m ⊙ᵣ d)` with two pentagons and two triangles, both
actions being linear and right exact in each variable.


-/
class BimoduleCategory [MonoidalLeftAction C M] [MonoidalRightAction D M] where
  /-- Acting by a fixed object of `C` is right exact linear. -/
  left_actionLeft (c : C) : IsRightExactLinear k (MonoidalLeftAction.actionLeft M c)
  /-- Acting on a fixed object of `M` from the left is right exact linear. -/
  left_actionRight (m : M) : IsRightExactLinear k (MonoidalLeftAction.actionRight C m)
  /-- Acting by a fixed object of `D` is right exact linear. -/
  right_actionRight (d : D) : IsRightExactLinear k (MonoidalRightAction.actionRight M d)
  /-- Acting on a fixed object of `M` from the right is right exact linear. -/
  right_actionLeft (m : M) : IsRightExactLinear k (MonoidalRightAction.actionLeft D m)
  /-- The two actions commute up to this isomorphism. -/
  middle (c : C) (m : M) (d : D) : (c ⊙ₗ m) ⊙ᵣ d ≅ c ⊙ₗ (m ⊙ᵣ d)
  /-- The middle isomorphism is natural in the object of `C`. -/
  middle_naturality_left {c c' : C} (f : c ⟶ c') (m : M) (d : D) :
    (f ⊵ₗ m) ⊵ᵣ d ≫ (middle c' m d).hom = (middle c m d).hom ≫ f ⊵ₗ (m ⊙ᵣ d)
  /-- The middle isomorphism is natural in the object of `M`. -/
  middle_naturality (c : C) {m m' : M} (g : m ⟶ m') (d : D) :
    (c ⊴ₗ g) ⊵ᵣ d ≫ (middle c m' d).hom = (middle c m d).hom ≫ c ⊴ₗ (g ⊵ᵣ d)
  /-- The middle isomorphism is natural in the object of `D`. -/
  middle_naturality_right (c : C) (m : M) {d d' : D} (h : d ⟶ d') :
    (c ⊙ₗ m) ⊴ᵣ h ≫ (middle c m d').hom = (middle c m d).hom ≫ c ⊴ₗ (m ⊴ᵣ h)
  /-- The pentagon with two objects of `C`. -/
  pentagon_left (c c' : C) (m : M) (d : D) :
    (middle (c ⊗ c') m d).hom ≫ (MonoidalLeftAction.actionAssocIso c c' (m ⊙ᵣ d)).hom =
      (MonoidalLeftAction.actionAssocIso c c' m).hom ⊵ᵣ d ≫
        (middle c (c' ⊙ₗ m) d).hom ≫ c ⊴ₗ (middle c' m d).hom
  /-- The pentagon with two objects of `D`. -/
  pentagon_right (c : C) (m : M) (d d' : D) :
    (middle c m (d ⊗ d')).hom ≫ c ⊴ₗ (MonoidalRightAction.actionAssocIso m d d').hom =
      (MonoidalRightAction.actionAssocIso (c ⊙ₗ m) d d').hom ≫
        (middle c m d).hom ⊵ᵣ d' ≫ (middle c (m ⊙ᵣ d) d').hom
  /-- The triangle for the unit of `C`. -/
  triangle_left (m : M) (d : D) :
    (middle (𝟙_ C) m d).hom ≫ (MonoidalLeftAction.actionUnitIso (m ⊙ᵣ d)).hom =
      (MonoidalLeftAction.actionUnitIso m).hom ⊵ᵣ d
  /-- The triangle for the unit of `D`. -/
  triangle_right (c : C) (m : M) :
    (middle c m (𝟙_ D)).hom ≫ c ⊴ₗ (MonoidalRightAction.actionUnitIso m).hom =
      (MonoidalRightAction.actionUnitIso (c ⊙ₗ m)).hom

variable [MonoidalLeftAction C M] [MonoidalRightAction D M]
  [BimoduleCategory k C D M]
  (N : Type u₄) [Category.{v₄} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction C N] [MonoidalRightAction D N]
  [BimoduleCategory k C D N]

open Functor.LaxLeftLinear Functor.LaxRightLinear in
/-- A bimodule functor: a right exact linear functor with invertible coherent comparisons for
both actions, compatible with the middle isomorphisms.


-/
structure BimoduleFunctor where
  /-- The underlying functor. -/
  toFunctor : M ⥤ N
  /-- The underlying functor is right exact linear. -/
  rightExactLinear : IsRightExactLinear k toFunctor
  /-- The comparison for the left action, with its coherence. -/
  leftLinear : toFunctor.LeftLinear C
  /-- The comparison for the right action, with its coherence. -/
  rightLinear : toFunctor.RightLinear D
  /-- The two comparisons commute past the middle isomorphisms. -/
  μ_middle (c : C) (m : M) (d : D) :
    μₗ toFunctor c m ⊵ᵣ d ≫ μᵣ toFunctor (c ⊙ₗ m) d ≫
        toFunctor.map (BimoduleCategory.middle k c m d).hom =
      (BimoduleCategory.middle k c (toFunctor.obj m) d).hom ≫
        c ⊴ₗ μᵣ toFunctor m d ≫ μₗ toFunctor c (m ⊙ᵣ d)

variable {k C D M N}

instance (F : BimoduleFunctor k C D M N) : F.toFunctor.LeftLinear C := F.leftLinear

instance (F : BimoduleFunctor k C D M N) : F.toFunctor.RightLinear D := F.rightLinear

open Functor.LaxLeftLinear Functor.LaxRightLinear in
/-- A bimodule transformation: a natural transformation compatible with both comparisons.

-/
@[ext]
structure BimoduleTransformation (F G : BimoduleFunctor k C D M N) where
  /-- The underlying natural transformation. -/
  toNatTrans : F.toFunctor ⟶ G.toFunctor
  /-- Compatibility with the left action. -/
  left_comm (c : C) (m : M) :
    μₗ F.toFunctor c m ≫ toNatTrans.app (c ⊙ₗ m) = c ⊴ₗ toNatTrans.app m ≫ μₗ G.toFunctor c m
  /-- Compatibility with the right action. -/
  right_comm (m : M) (d : D) :
    μᵣ F.toFunctor m d ≫ toNatTrans.app (m ⊙ᵣ d) = toNatTrans.app m ⊵ᵣ d ≫ μᵣ G.toFunctor m d

namespace BimoduleFunctor

instance : Category (BimoduleFunctor k C D M N) where
  Hom := BimoduleTransformation
  id F := { toNatTrans := 𝟙 _, left_comm := by simp, right_comm := by simp }
  comp η θ :=
    { toNatTrans := η.toNatTrans ≫ θ.toNatTrans
      left_comm := fun c m ↦ by
        simp [reassoc_of% η.left_comm, θ.left_comm]
      right_comm := fun m d ↦ by
        simp [reassoc_of% η.right_comm, θ.right_comm] }

@[ext]
lemma hom_ext {F G : BimoduleFunctor k C D M N} {η θ : F ⟶ G}
    (h : η.toNatTrans = θ.toNatTrans) : η = θ :=
  BimoduleTransformation.ext h

variable (k C D M) in
open Functor.LaxLeftLinear Functor.LaxRightLinear in
/-- The identity bimodule functor. -/
@[simps toFunctor]
def id : BimoduleFunctor k C D M M where
  toFunctor := 𝟭 M
  rightExactLinear := ⟨inferInstance, inferInstance, inferInstance⟩
  leftLinear :=
    { μₗ := fun _ _ ↦ 𝟙 _
      δₗ := fun _ _ ↦ 𝟙 _
      μₗ_naturality_left := by simp
      μₗ_naturality_right := by simp
      μₗ_associativity := by simp
      μₗ_unitality := by simp
      δₗ_naturality_left := by simp
      δₗ_naturality_right := by simp
      δₗ_associativity := by simp
      δₗ_unitality_inv := by simp
      μₗ_comp_δₗ := by simp
      δₗ_comp_μₗ := by simp }
  rightLinear :=
    { μᵣ := fun _ _ ↦ 𝟙 _
      δᵣ := fun _ _ ↦ 𝟙 _
      μᵣ_naturality_left := by simp
      μᵣ_naturality_right := by simp
      μᵣ_associativity := by simp
      μᵣ_unitality := by simp
      δᵣ_naturality_left := by simp
      δᵣ_naturality_right := by simp
      δᵣ_associativity := by simp
      δᵣ_unitality_inv := by simp
      μᵣ_comp_δᵣ := by simp
      δᵣ_comp_μᵣ := by simp }
  μ_middle c m d := by
    simp [μₗ, μᵣ]

variable {P : Type u₅} [Category.{v₅} P] [Preadditive P] [Linear k P]
  [MonoidalLeftAction C P] [MonoidalRightAction D P] [BimoduleCategory k C D P]

open Functor.LaxLeftLinear Functor.LaxRightLinear Functor.OplaxLeftLinear
  Functor.OplaxRightLinear in
/-- The composite of two bimodule functors, the first applied first. -/
@[simps toFunctor]
def comp (F : BimoduleFunctor k C D M N) (G : BimoduleFunctor k C D N P) :
    BimoduleFunctor k C D M P where
  toFunctor := F.toFunctor ⋙ G.toFunctor
  rightExactLinear := by
    obtain ⟨f₁, f₂, f₃⟩ := F.rightExactLinear
    obtain ⟨g₁, g₂, g₃⟩ := G.rightExactLinear
    exact ⟨inferInstance, inferInstance, comp_preservesFiniteColimits _ _⟩
  leftLinear :=
    { μₗ := fun c m ↦ μₗ G.toFunctor c (F.toFunctor.obj m) ≫ G.toFunctor.map (μₗ F.toFunctor c m)
      δₗ := fun c m ↦ G.toFunctor.map (δₗ F.toFunctor c m) ≫ δₗ G.toFunctor c (F.toFunctor.obj m)
      μₗ_naturality_left := fun f m ↦ by simp [← Functor.map_comp]
      μₗ_naturality_right := fun c m m' f ↦ by simp [← Functor.map_comp]
      μₗ_associativity := fun c c' m ↦ by
        rw [Functor.comp_map, Category.assoc, ← Functor.map_comp, μₗ_associativity]
        simp
      μₗ_unitality := fun m ↦ by
        rw [Functor.comp_map, Category.assoc, ← Functor.map_comp, ← μₗ_unitality F.toFunctor,
          ← μₗ_unitality G.toFunctor]
        rfl
      δₗ_naturality_left := fun f m ↦ by
        rw [Functor.comp_map, ← Functor.map_comp_assoc, δₗ_naturality_left]
        simp
      δₗ_naturality_right := fun c m m' f ↦ by
        rw [Functor.comp_map, ← Functor.map_comp_assoc, δₗ_naturality_right]
        simp
      δₗ_associativity := fun c c' m ↦ by
        simp only [Category.assoc, δₗ_associativity, MonoidalLeftAction.actionHomRight_comp,
          Functor.comp_map, Functor.comp_obj]
        rw [← δₗ_naturality_right_assoc, ← Functor.map_comp_assoc, δₗ_associativity]
        simp
      δₗ_unitality_inv := fun m ↦ by
        rw [Functor.comp_map, ← Functor.map_comp_assoc, ← δₗ_unitality_inv F.toFunctor,
          ← δₗ_unitality_inv G.toFunctor]
        rfl
      μₗ_comp_δₗ := fun c m ↦ by
        simp [← Functor.map_comp_assoc]
      δₗ_comp_μₗ := fun c m ↦ by
        simp [← Functor.map_comp] }
  rightLinear :=
    { μᵣ := fun m d ↦ μᵣ G.toFunctor (F.toFunctor.obj m) d ≫ G.toFunctor.map (μᵣ F.toFunctor m d)
      δᵣ := fun m d ↦ G.toFunctor.map (δᵣ F.toFunctor m d) ≫ δᵣ G.toFunctor (F.toFunctor.obj m) d
      μᵣ_naturality_left := fun f d ↦ by simp [← Functor.map_comp]
      μᵣ_naturality_right := fun m d d' f ↦ by simp [← Functor.map_comp]
      μᵣ_associativity := fun m d d' ↦ by
        rw [Functor.comp_map, Category.assoc, ← Functor.map_comp, μᵣ_associativity]
        simp
      μᵣ_unitality := fun m ↦ by
        rw [Functor.comp_map, Category.assoc, ← Functor.map_comp, ← μᵣ_unitality F.toFunctor,
          ← μᵣ_unitality G.toFunctor]
        rfl
      δᵣ_naturality_left := fun f d ↦ by
        rw [Functor.comp_map, ← Functor.map_comp_assoc, δᵣ_naturality_left]
        simp
      δᵣ_naturality_right := fun m d d' f ↦ by
        rw [Functor.comp_map, ← Functor.map_comp_assoc, δᵣ_naturality_right]
        simp
      δᵣ_associativity := fun m d d' ↦ by
        simp only [Category.assoc, δᵣ_associativity, MonoidalRightAction.comp_actionHomLeft,
          Functor.comp_map, Functor.comp_obj]
        rw [← δᵣ_naturality_left_assoc, ← Functor.map_comp_assoc, δᵣ_associativity]
        simp
      δᵣ_unitality_inv := fun m ↦ by
        rw [Functor.comp_map, ← Functor.map_comp_assoc, ← δᵣ_unitality_inv F.toFunctor,
          ← δᵣ_unitality_inv G.toFunctor]
        rfl
      μᵣ_comp_δᵣ := fun m d ↦ by
        simp [← Functor.map_comp_assoc]
      δᵣ_comp_μᵣ := fun m d ↦ by
        simp [← Functor.map_comp] }
  μ_middle c m d := by
    change (μₗ G.toFunctor c (F.toFunctor.obj m) ≫ G.toFunctor.map (μₗ F.toFunctor c m)) ⊵ᵣ d ≫
        (μᵣ G.toFunctor (F.toFunctor.obj (c ⊙ₗ m)) d ≫
          G.toFunctor.map (μᵣ F.toFunctor (c ⊙ₗ m) d)) ≫
          G.toFunctor.map (F.toFunctor.map (BimoduleCategory.middle k c m d).hom) =
      (BimoduleCategory.middle k c (G.toFunctor.obj (F.toFunctor.obj m)) d).hom ≫
        c ⊴ₗ (μᵣ G.toFunctor (F.toFunctor.obj m) d ≫ G.toFunctor.map (μᵣ F.toFunctor m d)) ≫
          μₗ G.toFunctor c (F.toFunctor.obj (m ⊙ᵣ d)) ≫
            G.toFunctor.map (μₗ F.toFunctor c (m ⊙ᵣ d))
    simp only [MonoidalRightAction.comp_actionHomLeft, MonoidalLeftAction.actionHomRight_comp,
      Category.assoc, μᵣ_naturality_left_assoc, μₗ_naturality_right_assoc,
      ← Functor.map_comp, F.μ_middle]
    simp only [Functor.map_comp]
    rw [reassoc_of% G.μ_middle]

end BimoduleFunctor

end

/-- A linear monoidal category with right exact tensor product as a bimodule category over
itself: both actions are the tensor product and the middle isomorphism is the associator.

-/
@[instance_reducible]
def BimoduleCategory.regular (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C] [Preadditive C]
    [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [∀ X : C, PreservesFiniteColimits (tensorLeft X)]
    [∀ X : C, PreservesFiniteColimits (tensorRight X)] : BimoduleCategory k C C C where
  left_actionLeft c := ⟨inferInstanceAs (tensorLeft c).Additive,
    inferInstanceAs ((tensorLeft c).Linear k),
    inferInstanceAs (PreservesFiniteColimits (tensorLeft c))⟩
  left_actionRight m := ⟨inferInstanceAs (tensorRight m).Additive,
    inferInstanceAs ((tensorRight m).Linear k),
    inferInstanceAs (PreservesFiniteColimits (tensorRight m))⟩
  right_actionRight d := ⟨inferInstanceAs (tensorRight d).Additive,
    inferInstanceAs ((tensorRight d).Linear k),
    inferInstanceAs (PreservesFiniteColimits (tensorRight d))⟩
  right_actionLeft m := ⟨inferInstanceAs (tensorLeft m).Additive,
    inferInstanceAs ((tensorLeft m).Linear k),
    inferInstanceAs (PreservesFiniteColimits (tensorLeft m))⟩
  middle c m d := α_ c m d
  middle_naturality_left f m d := by simp
  middle_naturality c _ _ g d := by simp
  middle_naturality_right c m _ _ h := by simp
  pentagon_left c c' m d := by simp
  pentagon_right c m d d' := by simp
  triangle_left m d := by simp
  triangle_right c m := by simp

end Canon
