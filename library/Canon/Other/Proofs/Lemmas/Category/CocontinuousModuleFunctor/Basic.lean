import Canon.Other.Proofs.Category.DeligneKellyProduct
import Canon.Other.Proofs.Category.Fusion.DualCategory
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.FullSubcategory

/-!
# Colimits of cocontinuous module functors

The module functors between two linear module categories whose underlying functors preserve small
colimits form a category in which colimits are formed pointwise, provided the action on the
target preserves them.
-/

open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open Functor.LaxLeftLinear Functor.OplaxLeftLinear

namespace Canon

universe w v v₁ u u₁ u₂ u₃

/-- A lax left linear structure with invertible lineators is a left linear one. -/
@[instance_reducible]
noncomputable def leftLinearOfIsIsoμ {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
    {M : Type u₂} [Category.{v} M] {N : Type u₃} [Category.{v} N] [MonoidalLeftAction C M]
    [MonoidalLeftAction C N] (F : M ⥤ N) [F.LaxLeftLinear C]
    (h : ∀ (c : C) (m : M), IsIso (μₗ F c m)) : F.LeftLinear C :=
  have := h
  { δₗ := fun c m ↦ inv (μₗ F c m)
    δₗ_naturality_left := fun f m ↦ by
      rw [IsIso.comp_inv_eq, Category.assoc, μₗ_naturality_left, IsIso.inv_hom_id_assoc]
    δₗ_naturality_right := fun c _ _ f ↦ by
      rw [IsIso.comp_inv_eq, Category.assoc, μₗ_naturality_right, IsIso.inv_hom_id_assoc]
    δₗ_associativity := fun c c' m ↦ by
      rw [← cancel_epi (μₗ F (c ⊗ c') m), IsIso.hom_inv_id_assoc, μₗ_associativity_assoc,
        IsIso.hom_inv_id_assoc, ← actionHomRight_comp, IsIso.hom_inv_id, actionHomRight_id,
        Category.comp_id]
    δₗ_unitality_inv := fun m ↦ by
      rw [IsIso.eq_comp_inv, ← μₗ_unitality_inv]
    μₗ_comp_δₗ := fun _ _ ↦ IsIso.hom_inv_id _
    δₗ_comp_μₗ := fun _ _ ↦ IsIso.inv_hom_id _ }

variable (k : Type w) [CommRing k] (C : Type u₁) [Category.{v} C] [MonoidalCategory C]
  (M : Type u₂) [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
  (L : Type u₃) [Category.{v} L] [Preadditive L] [Linear k L] [MonoidalLeftAction C L]

/-- Preservation of small colimits by the underlying functor, as a property of module functors. -/
abbrev isCocontinuousModuleFunctor : ObjectProperty (ModuleFunctor k C M L) :=
  fun F ↦ PreservesColimitsOfSize.{v, v} F.functor

/-- The category of cocontinuous linear module functors. -/
abbrev CocontinuousModuleFunctor :=
  (isCocontinuousModuleFunctor k C M L).FullSubcategory

namespace CocontinuousModuleFunctor

variable {k C M L}

instance (F : CocontinuousModuleFunctor k C M L) : PreservesColimitsOfSize.{v, v} F.obj.functor :=
  F.property

/-- A cocontinuous linear functor with invertible lineators, as a cocontinuous module functor. -/
abbrev of (F : M ⥤ L) [F.LeftLinear C] (h : IsCocontinuousLinear k F) :
    CocontinuousModuleFunctor k C M L where
  obj :=
    { functor := F
      additive := h.additive
      linear := h.linear
      rightExact := (IsCocontinuousLinear.isRightExactLinear k h).preservesFiniteColimits }
  property := h.preservesColimits

/-- The underlying functor of a cocontinuous module functor is cocontinuous linear. -/
theorem isCocontinuousLinear (F : CocontinuousModuleFunctor k C M L) :
    IsCocontinuousLinear k F.obj.functor :=
  ⟨inferInstance, inferInstance, F.property⟩

/-- The component of a morphism at an object. -/
abbrev app {F G : CocontinuousModuleFunctor k C M L} (α : F ⟶ G) (m : M) :
    F.obj.functor.obj m ⟶ G.obj.functor.obj m :=
  α.hom.natTrans.app m

/-- A morphism from a natural transformation compatible with the lineators. -/
abbrev homMk {F G : CocontinuousModuleFunctor k C M L} (α : F.obj.functor ⟶ G.obj.functor)
    (h : ∀ (c : C) (m : M),
      μₗ F.obj.functor c m ≫ α.app (c ⊙ₗ m) = c ⊴ₗ α.app m ≫ μₗ G.obj.functor c m) :
    F ⟶ G :=
  ObjectProperty.homMk
    { natTrans := α
      comm := fun c m ↦ by
        rw [← cancel_epi (μₗ F.obj.functor c m), reassoc_of% h c m]
        simp }

/-- A morphism is compatible with the lineators. -/
@[reassoc]
theorem app_μₗ {F G : CocontinuousModuleFunctor k C M L} (α : F ⟶ G) (c : C) (m : M) :
    μₗ F.obj.functor c m ≫ app α (c ⊙ₗ m) = c ⊴ₗ app α m ≫ μₗ G.obj.functor c m := by
  have h := μₗ F.obj.functor c m ≫= (α.hom.comm c m =≫ μₗ G.obj.functor c m)
  simpa using h

@[ext]
theorem hom_ext {F G : CocontinuousModuleFunctor k C M L} {α β : F ⟶ G}
    (h : ∀ m, app α m = app β m) : α = β :=
  ObjectProperty.hom_ext _ (ModuleFunctor.hom_ext h)

/-- A morphism all whose components are invertible is invertible. -/
theorem isIso_of_isIso_app {F G : CocontinuousModuleFunctor k C M L} (α : F ⟶ G)
    (h : ∀ m, IsIso (app α m)) : IsIso α := by
  have := h
  have : IsIso α.hom.natTrans := NatIso.isIso_of_isIso_app _
  let e := ModuleFunctor.isoMk (asIso α.hom.natTrans) α.hom.comm
  exact ⟨ObjectProperty.homMk e.inv, hom_ext fun m ↦ (asIso α.hom.natTrans).hom_inv_id_app m,
    hom_ext fun m ↦ (asIso α.hom.natTrans).inv_hom_id_app m⟩

variable (k C M L) in
/-- The functor forgetting the module structure. -/
@[simps]
def forget : CocontinuousModuleFunctor k C M L ⥤ (M ⥤ L) where
  obj F := F.obj.functor
  map α := α.hom.natTrans

section Colimit

variable {J : Type*} [Category J] [HasColimitsOfShape J L]
  [∀ c : C, PreservesColimitsOfShape J (MonoidalLeftAction.actionLeft L c)]
  (K : J ⥤ CocontinuousModuleFunctor k C M L)

/-- The pointwise colimit of a diagram of module functors. -/
noncomputable def colimitFunctor : M ⥤ L :=
  (K ⋙ forget k C M L).flip ⋙ colim

/-- The coprojection at an object. -/
noncomputable def ι (j : J) (m : M) : (K.obj j).obj.functor.obj m ⟶ (colimitFunctor K).obj m :=
  colimit.ι ((K ⋙ forget k C M L).flip.obj m) j

omit [∀ c : C, PreservesColimitsOfShape J (MonoidalLeftAction.actionLeft L c)] in
@[reassoc]
theorem map_ι {j j' : J} (f : j ⟶ j') (m : M) : app (K.map f) m ≫ ι K j' m = ι K j m :=
  colimit.w ((K ⋙ forget k C M L).flip.obj m) f

omit [∀ c : C, PreservesColimitsOfShape J (MonoidalLeftAction.actionLeft L c)] in
theorem hom_ext_ι {m : M} {X : L} {f g : (colimitFunctor K).obj m ⟶ X}
    (h : ∀ j, ι K j m ≫ f = ι K j m ≫ g) : f = g :=
  colimit.hom_ext h

/-- The morphism out of a pointwise colimit given by compatible morphisms. -/
noncomputable def descApp {m : M} {X : L} (f : ∀ j, (K.obj j).obj.functor.obj m ⟶ X)
    (hf : ∀ {j j' : J} (g : j ⟶ j'), app (K.map g) m ≫ f j' = f j) :
    (colimitFunctor K).obj m ⟶ X :=
  colimit.desc ((K ⋙ forget k C M L).flip.obj m)
    { pt := X
      ι := { app := f, naturality := fun _ _ g ↦ (hf g).trans (Category.comp_id _).symm } }

omit [∀ c : C, PreservesColimitsOfShape J (MonoidalLeftAction.actionLeft L c)] in
@[reassoc]
theorem ι_descApp {m : M} {X : L} (f : ∀ j, (K.obj j).obj.functor.obj m ⟶ X)
    (hf : ∀ {j j' : J} (g : j ⟶ j'), app (K.map g) m ≫ f j' = f j) (j : J) :
    ι K j m ≫ descApp K f hf = f j :=
  colimit.ι_desc _ j

/-- Morphisms out of an action on a pointwise colimit are determined on the coprojections. -/
theorem hom_ext_action {c : C} {m : M} {X : L} {f g : c ⊙ₗ (colimitFunctor K).obj m ⟶ X}
    (h : ∀ j, c ⊴ₗ ι K j m ≫ f = c ⊴ₗ ι K j m ≫ g) : f = g :=
  (isColimitOfPreserves (MonoidalLeftAction.actionLeft L c) (colimit.isColimit _)).hom_ext h

/-- Morphisms out of two actions on a pointwise colimit are determined on the coprojections. -/
theorem hom_ext_action₂ {c c' : C} {m : M} {X : L}
    {f g : (c ⊗ c') ⊙ₗ (colimitFunctor K).obj m ⟶ X}
    (h : ∀ j, (c ⊗ c') ⊴ₗ ι K j m ≫ f = (c ⊗ c') ⊴ₗ ι K j m ≫ g) : f = g :=
  hom_ext_action K h

/-- The lineator of the pointwise colimit. -/
noncomputable def colimitμ (c : C) (m : M) :
    c ⊙ₗ (colimitFunctor K).obj m ⟶ (colimitFunctor K).obj (c ⊙ₗ m) :=
  (isColimitOfPreserves (MonoidalLeftAction.actionLeft L c) (colimit.isColimit _)).desc
    { pt := (colimitFunctor K).obj (c ⊙ₗ m)
      ι :=
        { app := fun j ↦ μₗ (K.obj j).obj.functor c m ≫ ι K j (c ⊙ₗ m)
          naturality := fun j j' f ↦ by
            change c ⊴ₗ app (K.map f) m ≫ μₗ (K.obj j').obj.functor c m ≫ ι K j' (c ⊙ₗ m) =
              (μₗ (K.obj j).obj.functor c m ≫ ι K j (c ⊙ₗ m)) ≫ 𝟙 _
            rw [← app_μₗ_assoc, Category.comp_id, map_ι] } }

@[reassoc]
theorem ι_colimitμ (j : J) (c : C) (m : M) :
    c ⊴ₗ ι K j m ≫ colimitμ K c m = μₗ (K.obj j).obj.functor c m ≫ ι K j (c ⊙ₗ m) :=
  (isColimitOfPreserves (MonoidalLeftAction.actionLeft L c) (colimit.isColimit _)).fac _ j

omit [∀ c : C, PreservesColimitsOfShape J (MonoidalLeftAction.actionLeft L c)] in
@[reassoc]
theorem ι_map (j : J) {m m' : M} (f : m ⟶ m') :
    ι K j m ≫ (colimitFunctor K).map f = (K.obj j).obj.functor.map f ≫ ι K j m' :=
  colimit.ι_map ((K ⋙ forget k C M L).flip.map f) j

theorem isIso_colimitμ (c : C) (m : M) : IsIso (colimitμ K c m) :=
  ⟨descApp K (fun j ↦ δₗ (K.obj j).obj.functor c m ≫ c ⊴ₗ ι K j m) (fun {j j'} f ↦ by
      rw [reassoc_of% (K.map f).hom.comm c m, ← actionHomRight_comp, map_ι]),
    hom_ext_action K fun j ↦ by
      rw [ι_colimitμ_assoc, ι_descApp]
      simp,
    hom_ext_ι K fun j ↦ by
      rw [ι_descApp_assoc, Category.assoc, ι_colimitμ]
      simp⟩

/-- The pointwise colimit is lax linear. -/
@[instance_reducible]
noncomputable def colimitLaxLeftLinear : (colimitFunctor K).LaxLeftLinear C where
  μₗ := colimitμ K
  μₗ_naturality_left {c c'} f m := hom_ext_action K fun j ↦ by
    rw [← Category.assoc, action_exchange, Category.assoc, ι_colimitμ, ι_colimitμ_assoc, ι_map,
      μₗ_naturality_left_assoc]
  μₗ_naturality_right c {m m'} f := hom_ext_action K fun j ↦ by
    rw [← actionHomRight_comp_assoc, ι_map, actionHomRight_comp_assoc, ι_colimitμ,
      ι_colimitμ_assoc, ι_map, μₗ_naturality_right_assoc]
  μₗ_associativity c c' m := hom_ext_action₂ K fun j ↦ by
    rw [ι_colimitμ_assoc, ι_map, μₗ_associativity_assoc, tensor_actionHomRight_assoc,
      Iso.inv_hom_id_assoc, ← actionHomRight_comp_assoc, ι_colimitμ, actionHomRight_comp_assoc,
      ι_colimitμ]
  μₗ_unitality m := hom_ext_action K fun j ↦ by
    rw [ι_colimitμ_assoc, ι_map, ← μₗ_unitality_assoc, actionUnitIso_hom_naturality]

/-- The pointwise colimit is linear for the action. -/
@[instance_reducible]
noncomputable def colimitLeftLinear : (colimitFunctor K).LeftLinear C :=
  let _ := colimitLaxLeftLinear K
  leftLinearOfIsIsoμ _ (isIso_colimitμ K)

omit [∀ c : C, PreservesColimitsOfShape J (MonoidalLeftAction.actionLeft L c)] in
/-- The pointwise colimit is cocontinuous and linear. -/
theorem isCocontinuousLinear_colimitFunctor :
    IsCocontinuousLinear k (colimitFunctor K) where
  additive := ⟨fun {m m'} {f g} ↦ hom_ext_ι K fun j ↦ by
    rw [Preadditive.comp_add, ι_map, ι_map, ι_map, Functor.map_add, Preadditive.add_comp]⟩
  linear := ⟨fun {m m'} f r ↦ hom_ext_ι K fun j ↦ by
    rw [Linear.comp_smul, ι_map, ι_map, Functor.map_smul, Linear.smul_comp]⟩
  preservesColimits := ⟨fun {J'} _ ↦ by
    have : ∀ j, PreservesColimitsOfShape J' ((K ⋙ forget k C M L).obj j) := fun j ↦
      inferInstanceAs (PreservesColimitsOfShape J' (K.obj j).obj.functor)
    have : PreservesColimitsOfShape J' (K ⋙ forget k C M L).flip :=
      ⟨fun {G} ↦ ⟨fun {s} hs ↦ ⟨evaluationJointlyReflectsColimits _ fun j ↦
        isColimitOfPreserves ((K ⋙ forget k C M L).obj j) hs⟩⟩⟩
    unfold colimitFunctor
    infer_instance⟩

/-- The colimit of a diagram of cocontinuous module functors. -/
noncomputable def colimitObj : CocontinuousModuleFunctor k C M L :=
  letI := colimitLeftLinear K
  of (colimitFunctor K) (isCocontinuousLinear_colimitFunctor K)

/-- The colimit cocone of a diagram of cocontinuous module functors. -/
noncomputable def colimitCocone : Cocone K where
  pt := colimitObj K
  ι :=
    { app := fun j ↦ homMk
        { app := ι K j, naturality := fun _ _ f ↦ (ι_map K j f).symm }
        fun c m ↦ (ι_colimitμ K j c m).symm
      naturality := fun j j' f ↦ by
        ext m
        exact (map_ι K f m).trans (Category.comp_id _).symm }

omit [HasColimitsOfShape J L]
  [∀ c : C, PreservesColimitsOfShape J (MonoidalLeftAction.actionLeft L c)] in
theorem map_app_cocone (s : Cocone K) {j j' : J} (g : j ⟶ j') (m : M) :
    app (K.map g) m ≫ app (s.ι.app j') m = app (s.ι.app j) m :=
  congrArg (fun t ↦ app t m) (s.w g)

/-- The pointwise colimit is a colimit. -/
noncomputable def colimitCoconeIsColimit : IsColimit (colimitCocone K) where
  desc s := homMk
    { app := fun m ↦ descApp K (fun j ↦ app (s.ι.app j) m)
        fun g ↦ map_app_cocone K s g m
      naturality := fun m m' f ↦ hom_ext_ι K fun j ↦ by
        change ι K j m ≫ (colimitFunctor K).map f ≫ _ = ι K j m ≫ _ ≫ _
        rw [ι_map_assoc, ι_descApp, ι_descApp_assoc]
        exact (s.ι.app j).hom.natTrans.naturality f }
    fun c m ↦ hom_ext_action K fun j ↦ by
      change c ⊴ₗ ι K j m ≫ colimitμ K c m ≫ _ = c ⊴ₗ ι K j m ≫ c ⊴ₗ _ ≫ μₗ s.pt.obj.functor c m
      rw [ι_colimitμ_assoc, ι_descApp, ← actionHomRight_comp_assoc, ι_descApp]
      exact app_μₗ (s.ι.app j) c m
  fac s j := by
    ext m
    exact ι_descApp K (m := m) (X := s.pt.obj.functor.obj m) (fun j ↦ app (s.ι.app j) m)
        (fun g ↦ map_app_cocone K s g m) j
  uniq s f hf := by
    ext m
    refine hom_ext_ι K fun j ↦ Eq.trans ?_
      (ι_descApp K (m := m) (X := s.pt.obj.functor.obj m) (fun j ↦ app (s.ι.app j) m)
        (fun g ↦ map_app_cocone K s g m) j).symm
    exact congrArg (fun t ↦ app t m) (hf j)

/-- Cocontinuous module functors have pointwise colimits. -/
theorem hasColimitsOfShape :
    HasColimitsOfShape J (CocontinuousModuleFunctor k C M L) :=
  ⟨fun K ↦ ⟨⟨⟨colimitCocone K, colimitCoconeIsColimit K⟩⟩⟩⟩

/-- Evaluation at an object preserves pointwise colimits. -/
theorem preservesColimitsOfShape_evaluation (m : M) :
    PreservesColimitsOfShape J (forget k C M L ⋙ (evaluation M L).obj m) :=
  ⟨fun {K} ↦ preservesColimit_of_preserves_colimit_cocone (colimitCoconeIsColimit K)
    (IsColimit.ofIsoColimit (colimit.isColimit ((K ⋙ forget k C M L).flip.obj m))
      (Cocone.ext (Iso.refl _) fun _ ↦ Category.comp_id _))⟩

end Colimit

end CocontinuousModuleFunctor

end Canon
