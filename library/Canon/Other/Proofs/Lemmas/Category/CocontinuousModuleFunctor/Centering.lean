import Canon.Other.Proofs.HigherCategory.BraidedMorita.Centered
import Canon.Other.Proofs.Lemmas.Category.CocontinuousModuleFunctor.Bimodule

/-!
# Centred structures on module functors

If a `C`-`D`-bimodule category `M` and a `C`-`E`-bimodule category `L` are centred for a common
category acting centrally on `C`, `D` and `E`, so is the `D`-`E`-bimodule category of module
functors from `M` to `L`: at a functor `φ` and an object `m`, the comparison passes from
`φ (m ⊙ᵣ G a)` to `φ (F a ⊙ₗ m)`, then to `F a ⊙ₗ φ m`, then to `φ m ⊙ᵣ H a`.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear Functor.OplaxLeftLinear
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace Canon.CocontinuousModuleFunctor

universe w v v₀ u₀ u₁ u₂ u₃ u₄ u₅

attribute [local instance] shrinkHomsLeftAction shrinkHomsRightAction
  shrinkHomsRightActionStruct shrinkHomsLeftActionStruct

variable {k : Type w} [CommRing k]
  {Z : Type u₀} [Category.{v₀} Z] [MonoidalCategory Z]
  {C : Type u₁} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  {D : Type u₄} [Category.{v} D] [MonoidalCategory D] [Preadditive D] [Linear k D]
  {E : Type u₅} [Category.{v} E] [MonoidalCategory E] [Preadditive E] [Linear k E]
  {M : Type u₂} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
  [MonoidalRightAction D M] [BimoduleCategory k C D M]
  {L : Type u₃} [Category.{v} L] [Preadditive L] [Linear k L] [MonoidalLeftAction C L]
  [MonoidalRightAction E L] [BimoduleCategory k C E L]
  {F : Z ⥤ DrinfeldCenter C} [F.Monoidal] {G : Z ⥤ DrinfeldCenter D} [G.Monoidal]
  {H : Z ⥤ DrinfeldCenter E} [H.Monoidal]
  (η : CenteredStructure k F G M) (η' : CenteredStructure k F H L)

/-- The comparison at an object of the two actions on a module functor. -/
noncomputable def centringApp (a : Z) (φ : CocontinuousModuleFunctor k C M L) (m : M) :
    φ.obj.functor.obj (m ⊙ᵣ (G.obj a).1) ≅ φ.obj.functor.obj m ⊙ᵣ (H.obj a).1 :=
  φ.obj.functor.mapIso (η.iso a m).symm ≪≫
    (Functor.LeftLinear.μₗIso φ.obj.functor (F.obj a).1 m).symm ≪≫
      η'.iso a (φ.obj.functor.obj m)

/-- The comparison is the one of `L` after the comparison of `M`. -/
@[reassoc]
theorem μ_map_centringApp (a : Z) (φ : CocontinuousModuleFunctor k C M L) (m : M) :
    μₗ φ.obj.functor (F.obj a).1 m ≫ φ.obj.functor.map (η.iso a m).hom ≫
      (centringApp η η' a φ m).hom = (η'.iso a (φ.obj.functor.obj m)).hom := by
  simp [centringApp]

theorem centringApp_naturality (a : Z) (φ : CocontinuousModuleFunctor k C M L) {m m' : M}
    (g : m ⟶ m') :
    φ.obj.functor.map (g ⊵ᵣ (G.obj a).1) ≫ (centringApp η η' a φ m').hom =
      (centringApp η η' a φ m).hom ≫ φ.obj.functor.map g ⊵ᵣ (H.obj a).1 := by
  rw [← cancel_epi (μₗ φ.obj.functor (F.obj a).1 m ≫ φ.obj.functor.map (η.iso a m).hom),
    Category.assoc, Category.assoc, μ_map_centringApp_assoc, ← Functor.map_comp_assoc,
    ← η.naturality_right, Functor.map_comp_assoc, ← μₗ_naturality_right_assoc, μ_map_centringApp]
  exact η'.naturality_right a (φ.obj.functor.map g)

theorem centringApp_action (a : Z) (φ : CocontinuousModuleFunctor k C M L) (c : C) (m : M) :
    precompμ (G.obj a).1 φ c m ≫ (centringApp η η' a φ (c ⊙ₗ m)).hom =
      c ⊴ₗ (centringApp η η' a φ m).hom ≫ postcompμ (H.obj a).1 φ c m := by
  have h : c ⊴ₗ (η.iso a m).hom ≫ (BimoduleCategory.middle k c m (G.obj a).1).inv =
      (αₗ c (F.obj a).1 m).inv ≫ ((F.obj a).2.β c).inv ⊵ₗ m ≫
        (αₗ (F.obj a).1 c m).hom ≫ (η.iso a (c ⊙ₗ m)).hom := by
    rw [η.iso_left_action]
    simp [← MonoidalLeftAction.comp_actionHomLeft_assoc]
  rw [← cancel_epi (c ⊴ₗ μₗ φ.obj.functor (F.obj a).1 m ≫
    c ⊴ₗ φ.obj.functor.map (η.iso a m).hom)]
  calc (c ⊴ₗ μₗ φ.obj.functor (F.obj a).1 m ≫ c ⊴ₗ φ.obj.functor.map (η.iso a m).hom) ≫
        precompμ (G.obj a).1 φ c m ≫ (centringApp η η' a φ (c ⊙ₗ m)).hom
      = (αₗ c (F.obj a).1 _).inv ≫ μₗ φ.obj.functor (c ⊗ (F.obj a).1) m ≫
          φ.obj.functor.map (((F.obj a).2.β c).inv ⊵ₗ m) ≫
            φ.obj.functor.map (αₗ (F.obj a).1 c m).hom ≫
              φ.obj.functor.map (η.iso a (c ⊙ₗ m)).hom ≫
                (centringApp η η' a φ (c ⊙ₗ m)).hom := by
        simp only [precompμ, Category.assoc, μₗ_naturality_right_assoc]
        rw [← Functor.map_comp_assoc φ.obj.functor (c ⊴ₗ (η.iso a m).hom), h]
        simp only [Functor.map_comp, Category.assoc]
        rw [← cancel_epi (αₗ c (F.obj a).1 _).hom, Iso.hom_inv_id_assoc,
          ← μₗ_associativity_assoc, ← Functor.map_comp_assoc, Iso.hom_inv_id,
          CategoryTheory.Functor.map_id,
          Category.id_comp]
    _ = _ := by
        rw [← μₗ_naturality_left_assoc, μₗ_associativity_assoc, μ_map_centringApp,
          η'.naturality_right, η'.iso_left_action]
        simp only [postcompμ, Category.assoc]
        rw [← MonoidalLeftAction.actionHomRight_comp_assoc,
          ← MonoidalLeftAction.actionHomRight_comp_assoc, Category.assoc, μ_map_centringApp]
        simp [← MonoidalLeftAction.comp_actionHomLeft_assoc]

section Unshrunk

variable [∀ d : D, PreservesColimitsOfSize.{v, v} (MonoidalRightAction.actionRight M d)]
  [∀ e : E, PreservesColimitsOfSize.{v, v} (MonoidalRightAction.actionRight L e)]

/-- The comparison of the two actions on a module functor. -/
noncomputable def centringIso (a : Z) (φ : CocontinuousModuleFunctor k C M L) :
    (G.obj a).1 ⊙ₗ φ ≅ φ ⊙ᵣ (H.obj a).1 :=
  isoMk (NatIso.ofComponents (centringApp η η' a φ) fun g ↦ centringApp_naturality η η' a φ g)
    fun c m ↦ centringApp_action η η' a φ c m

end Unshrunk

theorem centringApp_naturality_left {a a' : Z} (f : a ⟶ a')
    (φ : CocontinuousModuleFunctor k C M L) (m : M) :
    φ.obj.functor.map (m ⊴ᵣ (G.map f).f) ≫ (centringApp η η' a' φ m).hom =
      (centringApp η η' a φ m).hom ≫ φ.obj.functor.obj m ⊴ᵣ (H.map f).f := by
  rw [← cancel_epi (μₗ φ.obj.functor (F.obj a).1 m ≫ φ.obj.functor.map (η.iso a m).hom),
    Category.assoc, Category.assoc, μ_map_centringApp_assoc, ← Functor.map_comp_assoc,
    ← η.naturality_left, Functor.map_comp_assoc, ← μₗ_naturality_left_assoc, μ_map_centringApp]
  exact η'.naturality_left f _

theorem centringApp_naturality_right (a : Z) {φ ψ : CocontinuousModuleFunctor k C M L}
    (α : φ ⟶ ψ) (m : M) :
    app α (m ⊙ᵣ (G.obj a).1) ≫ (centringApp η η' a ψ m).hom =
      (centringApp η η' a φ m).hom ≫ app α m ⊵ᵣ (H.obj a).1 := by
  rw [← cancel_epi (μₗ φ.obj.functor (F.obj a).1 m ≫ φ.obj.functor.map (η.iso a m).hom),
    Category.assoc, Category.assoc, μ_map_centringApp_assoc,
    α.hom.natTrans.naturality_assoc, app_μₗ_assoc, μ_map_centringApp]
  exact η'.naturality_right a _

theorem centringApp_precomp [∀ d : D,
      PreservesColimitsOfSize.{v, v} (MonoidalRightAction.actionRight M d)]
    (a : Z) (d : D) (φ : CocontinuousModuleFunctor k C M L) (m : M) :
    (centringApp η η' a (d ⊙ₗ φ) m).hom =
      φ.obj.functor.map ((αᵣ m (G.obj a).1 d).inv ≫ m ⊴ᵣ ((G.obj a).2.β d).hom ≫
          (αᵣ m d (G.obj a).1).hom) ≫
        (centringApp η η' a φ (m ⊙ᵣ d)).hom := by
  refine (cancel_epi (μₗ (d ⊙ₗ φ).obj.functor (F.obj a).1 m ≫
    (d ⊙ₗ φ).obj.functor.map (η.iso a m).hom)).1 ?_
  refine (Category.assoc _ _ _).trans ((μ_map_centringApp η η' a (d ⊙ₗ φ) m).trans ?_)
  change (η'.iso a (φ.obj.functor.obj (m ⊙ᵣ d))).hom =
    (precompμ d φ (F.obj a).1 m ≫ φ.obj.functor.map ((η.iso a m).hom ⊵ᵣ d)) ≫
      φ.obj.functor.map _ ≫ _
  rw [precompμ, Category.assoc, Category.assoc, ← Functor.map_comp_assoc,
    ← Functor.map_comp_assoc, Category.assoc, ← η.iso_right_action, μ_map_centringApp]

theorem centringApp_postcomp [∀ e : E,
      PreservesColimitsOfSize.{v, v} (MonoidalRightAction.actionRight L e)]
    (a : Z) (φ : CocontinuousModuleFunctor k C M L) (e : E) (m : M) :
    (centringApp η η' a (φ ⊙ᵣ e) m).hom =
      (centringApp η η' a φ m).hom ⊵ᵣ e ≫ (αᵣ (φ.obj.functor.obj m) (H.obj a).1 e).inv ≫
        φ.obj.functor.obj m ⊴ᵣ ((H.obj a).2.β e).hom ≫
          (αᵣ (φ.obj.functor.obj m) e (H.obj a).1).hom := by
  refine (cancel_epi (μₗ (φ ⊙ᵣ e).obj.functor (F.obj a).1 m ≫
    (φ ⊙ᵣ e).obj.functor.map (η.iso a m).hom)).1 ?_
  refine (Category.assoc _ _ _).trans ((μ_map_centringApp η η' a (φ ⊙ᵣ e) m).trans ?_)
  change (η'.iso a (φ.obj.functor.obj m ⊙ᵣ e)).hom =
    (postcompμ e φ (F.obj a).1 m ≫ φ.obj.functor.map (η.iso a m).hom ⊵ᵣ e) ≫ _
  rw [postcompμ, Category.assoc, Category.assoc, ← MonoidalRightAction.comp_actionHomLeft_assoc,
    ← MonoidalRightAction.comp_actionHomLeft_assoc, Category.assoc, μ_map_centringApp,
    η'.iso_right_action]

theorem μ_map_centringApp_tensor (a b : Z) (φ : CocontinuousModuleFunctor k C M L) (m : M) :
    μₗ φ.obj.functor ((F.obj a).1 ⊗ (F.obj b).1) m ≫
        φ.obj.functor.map ((αₗ (F.obj a).1 (F.obj b).1 m).hom ≫
          (F.obj a).1 ⊴ₗ (η.iso b m).hom ≫
            (BimoduleCategory.middle k (F.obj a).1 m (G.obj b).1).inv ≫
              (η.iso a m).hom ⊵ᵣ (G.obj b).1) ≫
          (centringApp η η' b φ (m ⊙ᵣ (G.obj a).1)).hom ≫
            (centringApp η η' a φ m).hom ⊵ᵣ (H.obj b).1 =
      (αₗ (F.obj a).1 (F.obj b).1 (φ.obj.functor.obj m)).hom ≫
        (F.obj a).1 ⊴ₗ (η'.iso b (φ.obj.functor.obj m)).hom ≫
          (BimoduleCategory.middle k (F.obj a).1 (φ.obj.functor.obj m) (H.obj b).1).inv ≫
            (η'.iso a (φ.obj.functor.obj m)).hom ⊵ᵣ (H.obj b).1 := by
  simp only [Functor.map_comp, Category.assoc]
  rw [μₗ_associativity_assoc, ← μₗ_naturality_right_assoc,
    reassoc_of% centringApp_naturality η η' b φ (η.iso a m).hom]
  have h := centringApp_action η η' b φ (F.obj a).1 m
  rw [precompμ, postcompμ, Category.assoc] at h
  rw [reassoc_of% h, ← MonoidalLeftAction.actionHomRight_comp_assoc,
    ← MonoidalLeftAction.actionHomRight_comp_assoc, Category.assoc, μ_map_centringApp,
    ← MonoidalRightAction.comp_actionHomLeft, ← MonoidalRightAction.comp_actionHomLeft,
    μ_map_centringApp]

theorem centringApp_tensor (a b : Z) (φ : CocontinuousModuleFunctor k C M L) (m : M) :
    (centringApp η η' (a ⊗ b) φ m).hom =
      φ.obj.functor.map (m ⊴ᵣ (δ G a b).f) ≫
        φ.obj.functor.map (αᵣ m (G.obj a).1 (G.obj b).1).hom ≫
          (centringApp η η' b φ (m ⊙ᵣ (G.obj a).1)).hom ≫
            (centringApp η η' a φ m).hom ⊵ᵣ (H.obj b).1 ≫
              (αᵣ (φ.obj.functor.obj m) (H.obj a).1 (H.obj b).1).inv ≫
                φ.obj.functor.obj m ⊴ᵣ (μ H a b).f := by
  let ga := (G.obj a).1
  let gb := (G.obj b).1
  let δG : (G.obj (a ⊗ b)).1 ⟶ ga ⊗ gb := (δ G a b).f
  let μG : ga ⊗ gb ⟶ (G.obj (a ⊗ b)).1 := (μ G a b).f
  let δF : (F.obj (a ⊗ b)).1 ⟶ (F.obj a).1 ⊗ (F.obj b).1 := (δ F a b).f
  have hG : μG ≫ δG = 𝟙 (ga ⊗ gb) := congrArg (·.f) (Functor.Monoidal.μ_δ G a b)
  have ht : (η.iso (a ⊗ b) m).hom = δF ⊵ₗ m ≫ (αₗ (F.obj a).1 (F.obj b).1 m).hom ≫
      (F.obj a).1 ⊴ₗ (η.iso b m).hom ≫
        (BimoduleCategory.middle k (F.obj a).1 m gb).inv ≫
          (η.iso a m).hom ⊵ᵣ gb ≫ (αᵣ m ga gb).inv ≫ m ⊴ᵣ μG :=
    η.iso_tensor a b m
  have h : (η.iso (a ⊗ b) m).hom ≫ m ⊴ᵣ δG ≫ (αᵣ m ga gb).hom =
      δF ⊵ₗ m ≫ (αₗ (F.obj a).1 (F.obj b).1 m).hom ≫
        (F.obj a).1 ⊴ₗ (η.iso b m).hom ≫
          (BimoduleCategory.middle k (F.obj a).1 m gb).inv ≫ (η.iso a m).hom ⊵ᵣ gb := by
    rw [ht]
    simp only [Category.assoc]
    rw [← MonoidalRightAction.actionHomRight_comp_assoc, hG,
      MonoidalRightAction.actionHomRight_id, Category.id_comp, Iso.inv_hom_id, Category.comp_id]
  rw [← cancel_epi (μₗ φ.obj.functor (F.obj (a ⊗ b)).1 m ≫
    φ.obj.functor.map (η.iso (a ⊗ b) m).hom), Category.assoc, μ_map_centringApp]
  change _ = _ ≫ φ.obj.functor.map (m ⊴ᵣ δG) ≫ φ.obj.functor.map (αᵣ m ga gb).hom ≫ _
  simp only [Category.assoc]
  rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc, Category.assoc, h, Functor.map_comp,
    Category.assoc,
    ← μₗ_naturality_left_assoc, reassoc_of% μ_map_centringApp_tensor η η' a b φ m]
  exact η'.iso_tensor a b _

section Shrink

variable [HasColimitsOfSize.{v, v} L]
  [∀ c : C, PreservesColimitsOfSize.{v, v} (MonoidalLeftAction.actionLeft L c)]
  [LocallySmall.{v} (CocontinuousModuleFunctor k C M L)] [IsBilinearAction k C L]
  [∀ d : D, PreservesColimitsOfSize.{v, v} (MonoidalRightAction.actionRight M d)]
  [∀ m : M, PreservesColimitsOfSize.{v, v} (MonoidalRightAction.actionLeft D m : D ⥤ M)]
  [∀ e : E, PreservesColimitsOfSize.{v, v} (MonoidalRightAction.actionRight L e)]
  [∀ l : L, PreservesColimitsOfSize.{v, v} (MonoidalRightAction.actionLeft E l : E ⥤ L)]

/-- The comparison of the two actions, on the copy with small spaces of morphisms. -/
noncomputable def shrinkCentring (a : Z) (X : ShrinkHoms (CocontinuousModuleFunctor k C M L)) :
    (G.obj a).1 ⊙ₗ X ≅ X ⊙ᵣ (H.obj a).1 :=
  (ShrinkHoms.functor _).mapIso (centringIso η η' a (ShrinkHoms.fromShrinkHoms X))

omit [HasColimitsOfSize.{v, v} L]
  [∀ c : C, PreservesColimitsOfSize.{v, v} (MonoidalLeftAction.actionLeft L c)]
  [IsBilinearAction k C L]
  [∀ m : M, PreservesColimitsOfSize.{v, v} (MonoidalRightAction.actionLeft D m : D ⥤ M)]
  [∀ l : L, PreservesColimitsOfSize.{v, v} (MonoidalRightAction.actionLeft E l : E ⥤ L)] in
theorem app_shrinkCentring_hom (a : Z) (X : ShrinkHoms (CocontinuousModuleFunctor k C M L))
    (m : M) : app ((ShrinkHoms.inverse _).map (shrinkCentring η η' a X).hom) m =
      (centringApp η η' a (ShrinkHoms.fromShrinkHoms X) m).hom :=
  congrArg (fun t ↦ app t m) (shrinkHoms_inverse_map_functor_map (centringIso η η' a _).hom)

omit [HasColimitsOfSize.{v, v} L]
  [∀ c : C, PreservesColimitsOfSize.{v, v} (MonoidalLeftAction.actionLeft L c)]
  [IsBilinearAction k C L]
  [∀ m : M, PreservesColimitsOfSize.{v, v} (MonoidalRightAction.actionLeft D m : D ⥤ M)]
  [∀ l : L, PreservesColimitsOfSize.{v, v} (MonoidalRightAction.actionLeft E l : E ⥤ L)] in
/-- The components of a composite of the shape of a centred structure at a tensor product. -/
theorem app_tensor_composite (X : ShrinkHoms (CocontinuousModuleFunctor k C M L))
    {g g₁ g₂ : D} (f : g ⟶ g₁ ⊗ g₂) {h h₁ h₂ : E} (i₂ : g₂ ⊙ₗ X ≅ X ⊙ᵣ h₂)
    (i₁ : g₁ ⊙ₗ X ≅ X ⊙ᵣ h₁) (f' : h₁ ⊗ h₂ ⟶ h) (m : M) :
    app ((ShrinkHoms.inverse _).map (f ⊵ₗ X ≫ (αₗ g₁ g₂ X).hom ≫ g₁ ⊴ₗ i₂.hom ≫
        (shrinkMiddle g₁ X h₂).inv ≫ i₁.hom ⊵ᵣ h₂ ≫ (αᵣ X h₁ h₂).inv ≫ X ⊴ᵣ f')) m =
      (ShrinkHoms.fromShrinkHoms X).obj.functor.map (m ⊴ᵣ f) ≫
        (ShrinkHoms.fromShrinkHoms X).obj.functor.map (αᵣ m g₁ g₂).hom ≫
          app ((ShrinkHoms.inverse _).map i₂.hom) (m ⊙ᵣ g₁) ≫
            app ((ShrinkHoms.inverse _).map i₁.hom) m ⊵ᵣ h₂ ≫
              (αᵣ ((ShrinkHoms.fromShrinkHoms X).obj.functor.obj m) h₁ h₂).inv ≫
                (ShrinkHoms.fromShrinkHoms X).obj.functor.obj m ⊴ᵣ f' := by
  rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp,
    Functor.map_comp, shrinkHoms_inverse_actionHomLeft, shrinkHoms_inverse_leftAssoc_hom,
    shrinkHoms_inverse_actionHomRight, shrinkHoms_inverse_rightActionHomLeft,
    shrinkHoms_inverse_rightAssoc_inv, shrinkHoms_inverse_rightActionHomRight]
  change _ ≫ _ ≫ _ ≫ app ((ShrinkHoms.inverse _).map (shrinkMiddle g₁ X h₂).inv) m ≫ _ = _
  rw [app_shrinkMiddle_inv]
  exact congrArg (fun t ↦ _ ≫ _ ≫ _ ≫ t) (Category.id_comp _)

/-- The centred structure of the bimodule category of module functors. -/
noncomputable def centredStructure :
    CenteredStructure k G H (ShrinkHoms (CocontinuousModuleFunctor k C M L)) where
  iso := shrinkCentring η η'
  naturality_left {a a'} f X := shrink_hom_ext fun m ↦ by
    rw [Functor.map_comp, Functor.map_comp, shrinkHoms_inverse_actionHomLeft,
      shrinkHoms_inverse_rightActionHomRight]
    change _ ≫ app ((ShrinkHoms.inverse _).map _) m = app ((ShrinkHoms.inverse _).map _) m ≫ _
    rw [app_shrinkCentring_hom, app_shrinkCentring_hom]
    exact centringApp_naturality_left η η' f _ m
  naturality_right a {X Y} g := shrink_hom_ext fun m ↦ by
    rw [Functor.map_comp, Functor.map_comp, shrinkHoms_inverse_actionHomRight,
      shrinkHoms_inverse_rightActionHomLeft]
    change _ ≫ app ((ShrinkHoms.inverse _).map _) m = app ((ShrinkHoms.inverse _).map _) m ≫ _
    rw [app_shrinkCentring_hom, app_shrinkCentring_hom]
    exact centringApp_naturality_right η η' a ((ShrinkHoms.inverse _).map g) m
  iso_left_action a d X := shrink_hom_ext fun m ↦ by
    let P := (ShrinkHoms.inverse (CocontinuousModuleFunctor k C M L)).obj X
    refine (app_shrinkCentring_hom η η' a (d ⊙ₗ X) m).trans
      ((centringApp_precomp η η' a d P m).trans ?_)
    repeat rw [Functor.map_comp]
    rw [shrinkHoms_inverse_leftAssoc_inv, shrinkHoms_inverse_leftAssoc_hom,
      shrinkHoms_inverse_actionHomLeft, shrinkHoms_inverse_actionHomRight]
    change _ = P.obj.functor.map (αᵣ m (G.obj a).1 d).inv ≫
      P.obj.functor.map (m ⊴ᵣ ((G.obj a).2.β d).hom) ≫
        P.obj.functor.map (αᵣ m d (G.obj a).1).hom ≫
          app ((ShrinkHoms.inverse _).map (shrinkCentring η η' a X).hom) (m ⊙ᵣ d) ≫
            app ((ShrinkHoms.inverse _).map (shrinkMiddle d X (H.obj a).1).inv) m
    rw [app_shrinkCentring_hom, app_shrinkMiddle_inv]
    simp only [Category.assoc]
    exact congrArg (fun t ↦ _ ≫ _ ≫ _ ≫ t) (Category.comp_id _).symm
  iso_right_action a X e := shrink_hom_ext fun m ↦ by
    let P := (ShrinkHoms.inverse (CocontinuousModuleFunctor k C M L)).obj X
    refine (app_shrinkCentring_hom η η' a (X ⊙ᵣ e) m).trans
      ((centringApp_postcomp η η' a P e m).trans ?_)
    repeat rw [Functor.map_comp]
    rw [shrinkHoms_inverse_rightAssoc_inv, shrinkHoms_inverse_rightAssoc_hom,
      shrinkHoms_inverse_rightActionHomLeft, shrinkHoms_inverse_rightActionHomRight]
    change _ = app ((ShrinkHoms.inverse _).map (shrinkMiddle (G.obj a).1 X e).inv) m ≫
      app ((ShrinkHoms.inverse _).map (shrinkCentring η η' a X).hom) m ⊵ᵣ e ≫
        (αᵣ (P.obj.functor.obj m) (H.obj a).1 e).inv ≫
          P.obj.functor.obj m ⊴ᵣ ((H.obj a).2.β e).hom ≫
            (αᵣ (P.obj.functor.obj m) e (H.obj a).1).hom
    rw [app_shrinkCentring_hom, app_shrinkMiddle_inv]
    exact (Category.id_comp _).symm
  iso_tensor a b X := shrink_hom_ext fun m ↦ by
    refine (app_shrinkCentring_hom η η' (a ⊗ b) X m).trans
      ((centringApp_tensor η η' a b (ShrinkHoms.fromShrinkHoms X) m).trans (Eq.trans ?_
        (app_tensor_composite X (δ G a b).f (shrinkCentring η η' b X) (shrinkCentring η η' a X)
          (μ H a b).f m).symm))
    rw [app_shrinkCentring_hom, app_shrinkCentring_hom]
    rfl

end Shrink

end Canon.CocontinuousModuleFunctor
