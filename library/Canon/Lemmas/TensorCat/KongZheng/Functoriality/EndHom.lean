/-
Bimodule transformations into and out of translates by central objects as families.
-/
import Canon.Lemmas.TensorCat.CentreFunctor.BimoduleEnd
import Canon.Lemmas.TensorCat.KongZheng.Functoriality.BimoduleFamily

/-!
# Transformations and families

For bimodule functors `F F' : M ⟶ M'` of `A`–`B`-bimodule categories and `G G' : N ⟶ N'` of
`B`–`C`-bimodule categories, and a central object `J` of `B`:

* a transformation from `F` to `F'` followed by `- ⊙ᵣ J` is a module family compatible with the
  left action (`TensorCat.FinBimodCat.isModuleFamily_app`,
  `TensorCat.FinBimodCat.exists_hom_of_moduleFamily`);
* a transformation to `G'` from `G` followed by `J ⊙ₗ -` is an action family compatible with the
  right action (`TensorCat.FinBimodCat.isActionFamily_app`,
  `TensorCat.FinBimodCat.exists_hom_of_actionFamily`).
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory BimoduleCategory BalancedFunctor

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w v u

section Generic

variable {B : Type u} [Category.{v} B] [MonoidalCategory B] (J : Center B)

/-- The two forms of compatibility with the action of the translated category. -/
theorem eq_translate_iff {M₀ M : Type u} [Category.{v} M₀] [MonoidalRightAction B M₀]
    [Category.{v} M] [MonoidalRightAction B M] {f f' : M₀ ⥤ M} [f.RightLinear B]
    [f'.RightLinear B] (m : M₀) (d : B) (v : f.obj m ⟶ f'.obj m ⊙ᵣ J.1)
    (v' : f.obj (m ⊙ᵣ d) ⟶ f'.obj (m ⊙ᵣ d) ⊙ᵣ J.1) :
    δᵣ f m d ≫ v ⊵ᵣ d = v' ≫ δᵣ f' m d ⊵ᵣ J.1 ≫ (αᵣ (f'.obj m) d J.1).inv ≫
        f'.obj m ⊴ᵣ (J.2.β d).inv ≫ (αᵣ (f'.obj m) J.1 d).hom ↔
      v' = δᵣ f m d ≫ translate v d ≫ μᵣ f' m d ⊵ᵣ J.1 := by
  constructor
  · intro h
    simp only [translate, Category.assoc]
    rw [reassoc_of% h]
    simp [← MonoidalRightAction.comp_actionHomLeft]
  · rintro rfl
    simp [translate, ← MonoidalRightAction.comp_actionHomLeft_assoc]

/-- The two forms of compatibility with a left action. -/
theorem eq_middle_iff {A : Type u} [Category.{v} A] [MonoidalCategory A] {M₀ M : Type u}
    [Category.{v} M₀] [MonoidalLeftAction A M₀] [Category.{v} M] [MonoidalLeftAction A M]
    [MonoidalRightAction B M] [BimoduleCategory A B M] {f f' : M₀ ⥤ M} [f.LeftLinear A]
    [f'.LeftLinear A] (a : A) (m : M₀) (v : f.obj m ⟶ f'.obj m ⊙ᵣ J.1)
    (v' : f.obj (a ⊙ₗ m) ⟶ f'.obj (a ⊙ₗ m) ⊙ᵣ J.1) :
    δₗ f a m ≫ a ⊴ₗ v = v' ≫ δₗ f' a m ⊵ᵣ J.1 ≫ (middleAssocIso a (f'.obj m) J.1).hom ↔
      v' = δₗ f a m ≫ a ⊴ₗ v ≫ (middleAssocIso a (f'.obj m) J.1).inv ≫
        μₗ f' a m ⊵ᵣ J.1 := by
  constructor
  · intro h
    rw [reassoc_of% h]
    simp [← MonoidalRightAction.comp_actionHomLeft]
  · rintro rfl
    simp [← MonoidalRightAction.comp_actionHomLeft_assoc]

/-- The two forms of compatibility with the action of the translating category. -/
theorem eq_actSwap_iff {N₀ N : Type u} [Category.{v} N₀] [MonoidalLeftAction B N₀]
    [Category.{v} N] [MonoidalLeftAction B N] {g g' : N₀ ⥤ N} [g.LeftLinear B]
    [g'.LeftLinear B] (d : B) (n : N₀) (t : J.1 ⊙ₗ g.obj n ⟶ g'.obj n)
    (t' : J.1 ⊙ₗ g.obj (d ⊙ₗ n) ⟶ g'.obj (d ⊙ₗ n)) :
    (J.1 ⊴ₗ δₗ g d n ≫ actSwap J d (g.obj n)) ≫ d ⊴ₗ t = t' ≫ δₗ g' d n ↔
      actSwap J d (g.obj n) ≫ d ⊴ₗ t = J.1 ⊴ₗ μₗ g d n ≫ t' ≫ δₗ g' d n := by
  constructor
  · intro h
    rw [← h]
    simp [← MonoidalLeftAction.actionHomRight_comp_assoc]
  · intro h
    rw [Category.assoc, h]
    simp [← MonoidalLeftAction.actionHomRight_comp_assoc]

end Generic

namespace FinBimodCat

variable {k : Type w} [Field k] {A B C : FinTensorCat.{w, v, u} k}

section Right

variable {M M' : FinBimodCat k A B} {F F' : M ⟶ M'} {J : Center B.carrier}

/-- A transformation into a translate is a module family. -/
theorem isModuleFamily_app (η : F ⟶ F' ≫ M'.actCenterRightObj J) :
    IsModuleFamily F.toFunctor F'.toFunctor J fun m => η.1.app m :=
  ⟨fun s => η.1.naturality s, fun m d => (eq_translate_iff J m d _ _).1 (η.2.2 m d)⟩

/-- A transformation into a translate commutes with the left action. -/
theorem isLeftCompatible_app (η : F ⟶ F' ≫ M'.actCenterRightObj J) :
    IsLeftCompatible (A := A.carrier) F.toFunctor F'.toFunctor J fun m => η.1.app m :=
  fun a m => (eq_middle_iff J a m _ _).1 (η.2.1 a m)

/-- A module family compatible with the left action is a transformation into a translate. -/
theorem exists_hom_of_moduleFamily
    {v : ∀ m : M.carrier, F.toFunctor.obj m ⟶ F'.toFunctor.obj m ⊙ᵣ J.1}
    (hv : IsModuleFamily F.toFunctor F'.toFunctor J v)
    (hl : IsLeftCompatible (A := A.carrier) F.toFunctor F'.toFunctor J v) :
    ∃ η : F ⟶ F' ≫ M'.actCenterRightObj J, ∀ m, η.1.app m = v m :=
  ⟨⟨{ app := v, naturality := fun _ _ s => hv.1 s },
    fun a m => (eq_middle_iff J a m _ _).2 (hl a m),
    fun m d => (eq_translate_iff J m d _ _).2 (hv.2 m d)⟩, fun _ => rfl⟩

end Right

section Left

variable {N N' : FinBimodCat k B C} {G G' : N ⟶ N'} {J : Center B.carrier}

/-- A transformation out of a translate is an action family. -/
theorem isActionFamily_app (η : G ≫ N'.actCenterObj J ⟶ G') :
    IsActionFamily G.toFunctor G'.toFunctor J fun n => η.1.app n :=
  ⟨fun s => η.1.naturality s, fun d n => (eq_actSwap_iff J d n _ _).1 (η.2.1 d n)⟩

/-- A transformation out of a translate commutes with the right action. -/
theorem isRightCompatible_app (η : G ≫ N'.actCenterObj J ⟶ G') :
    IsRightCompatible (C := C.carrier) G.toFunctor G'.toFunctor J fun n => η.1.app n :=
  fun n c => (η.2.2 n c).symm.trans (Category.assoc _ _ _)

/-- An action family compatible with the right action is a transformation out of a
translate. -/
theorem exists_hom_of_actionFamily
    {t : ∀ n : N.carrier, J.1 ⊙ₗ G.toFunctor.obj n ⟶ G'.toFunctor.obj n}
    (ht : IsActionFamily G.toFunctor G'.toFunctor J t)
    (hr : IsRightCompatible (C := C.carrier) G.toFunctor G'.toFunctor J t) :
    ∃ η : G ≫ N'.actCenterObj J ⟶ G', ∀ n, η.1.app n = t n :=
  ⟨⟨{ app := t, naturality := fun _ _ s => ht.1 s },
    fun d n => (eq_actSwap_iff J d n _ _).2 (ht.2 d n),
    fun n c => (Category.assoc _ _ _).trans (hr n c).symm⟩, fun _ => rfl⟩

end Left

end FinBimodCat

end TensorCat
