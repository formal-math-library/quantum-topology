import Canon.Other.Proofs.HigherCategory.TensorMorita.Zigzag
import Canon.Other.Proofs.Lemmas.Category.CocontinuousModuleFunctor.CompositionBalanced
import Canon.Other.Proofs.Lemmas.Category.CocontinuousModuleFunctor.Evaluation
import Canon.Other.Proofs.Lemmas.Category.CocontinuousModuleFunctor.TensorBimodule
import Canon.Other.Proofs.Lemmas.Category.CocontinuousModuleFunctor.Unit
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.BimoduleExtension

/-!
# The zigzag of composition

For a `C`-`D`-bimodule category `M`, let the unit send `d` to the right action of `d` and let the
counit extend evaluation along a balanced functor out of `M` and its module functors into `C`.
Then the zigzag at the module functors into `C` is the identity, by composition with endofunctors.

See more: Douglas, Schommer-Pries, Snyder, *Dualizable tensor categories*, Proposition 3.2.1;
Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Proposition 5.19.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear

namespace Canon.CocontinuousModuleFunctor

universe w v u

attribute [local instance] shrinkHomsLeftAction shrinkHomsRightAction
  shrinkHomsRightActionStruct shrinkHomsLeftActionStruct

attribute [local instance] MonoidalCategory.selfLeftAction MonoidalCategory.selRightfAction
  BimoduleCategory.regular

section Lineator

variable {C : Type*} [Category C] [MonoidalCategory C] {M : Type*} [Category M]
  [MonoidalLeftAction C M] (F : M ⥤ C) [F.LeftLinear C]

/-- Inverting the lineator commutes with a comparison of the values. -/
theorem map_δₗ_whiskerLeft {c y y' x : C} {m : M} (μ : c ⊗ y ⟶ y') (i : F.obj m ⟶ x) :
    (μₗ F c (y ⊙ₗ m) ≫ F.map ((αₗ c y m).inv ≫ μ ⊵ₗ m)) ≫ δₗ F y' m ≫ y' ◁ i =
      c ◁ (δₗ F y m ≫ y ◁ i) ≫ (α_ c y x).inv ≫ μ ▷ x := by
  have h : F.map (αₗ c y m).inv ≫ δₗ F (c ⊗ y) m =
      δₗ F c (y ⊙ₗ m) ≫ c ◁ δₗ F y m ≫ (α_ c y (F.obj m)).inv :=
    (δₗ_associativity_inv F c y m).symm
  have h' : F.map (μ ⊵ₗ m) ≫ δₗ F y' m = δₗ F (c ⊗ y) m ≫ μ ▷ F.obj m :=
    δₗ_naturality_left F μ m
  rw [Functor.map_comp, Category.assoc, Category.assoc, reassoc_of% h', reassoc_of% h,
    Functor.LeftLinear.μₗ_comp_δₗ_assoc, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    associator_inv_naturality_right_assoc, whisker_exchange]

/-- The inverse lineator at a tensor product, with a comparison at the second factor. -/
theorem map_assoc_δₗ {y c x x' : C} {m : M} (i : F.obj m ⟶ x) (j : F.obj (c ⊙ₗ m) ⟶ x')
    {r : c ⊗ x ⟶ x'} (h : c ◁ i ≫ r = μₗ F c m ≫ j) :
    F.map (αₗ y c m).hom ≫ δₗ F y (c ⊙ₗ m) ≫ y ◁ j =
      (δₗ F (y ⊗ c) m ≫ (y ⊗ c) ◁ i) ≫ (α_ y c x).hom ≫ y ◁ r := by
  have h' : δₗ F (y ⊗ c) m ≫ (α_ y c (F.obj m)).hom =
      F.map (αₗ y c m).hom ≫ δₗ F y (c ⊙ₗ m) ≫ y ◁ δₗ F c m :=
    δₗ_associativity F y c m
  have h'' : δₗ F c m ≫ μₗ F c m = 𝟙 _ := Functor.LeftLinear.δₗ_comp_μₗ F c m
  rw [Category.assoc, associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp,
    reassoc_of% h', h, ← MonoidalCategory.whiskerLeft_comp, reassoc_of% h'']

/-- The inverse lineator is natural against comparisons of the values. -/
theorem map_δₗ_square {y x x' : C} {m m' : M} (f : m ⟶ m') {i : F.obj m ⟶ x} {i' : F.obj m' ⟶ x'}
    {g : x ⟶ x'} (h : F.map f ≫ i' = i ≫ g) :
    F.map (y ⊴ₗ f) ≫ δₗ F y m' ≫ y ◁ i' = (δₗ F y m ≫ y ◁ i) ≫ y ◁ g := by
  have h' : F.map (y ⊴ₗ f) ≫ δₗ F y m' = δₗ F y m ≫ y ◁ F.map f := δₗ_naturality_right F y f
  rw [reassoc_of% h', ← MonoidalCategory.whiskerLeft_comp, h, MonoidalCategory.whiskerLeft_comp,
    Category.assoc]

/-- A map that commutes with the lineators commutes with their inverses. -/
theorem comp_δₗ_square {G : M ⥤ C} [G.LeftLinear C] {y x x' : C} {m : M}
    {s : F.obj (y ⊙ₗ m) ⟶ G.obj (y ⊙ₗ m)} {t : F.obj m ⟶ G.obj m}
    (hst : μₗ F y m ≫ s = y ◁ t ≫ μₗ G y m) {i : F.obj m ⟶ x} {i' : G.obj m ⟶ x'} {g : x ⟶ x'}
    (h : t ≫ i' = i ≫ g) : s ≫ δₗ G y m ≫ y ◁ i' = (δₗ F y m ≫ y ◁ i) ≫ y ◁ g := by
  have h' : s ≫ δₗ G y m = δₗ F y m ≫ y ◁ t := by
    refine (cancel_epi (μₗ F y m)).1 ?_
    rw [reassoc_of% hst, Functor.LeftLinear.μₗ_comp_δₗ]
    exact (Category.comp_id _).trans (Functor.LeftLinear.μₗ_comp_δₗ_assoc F y m _).symm
  rw [reassoc_of% h', ← MonoidalCategory.whiskerLeft_comp, h, MonoidalCategory.whiskerLeft_comp,
    Category.assoc]

/-- The inverse lineator is natural in the acting object against a comparison. -/
theorem map_δₗ_exchange {y y' x : C} {m : M} (u : y ⟶ y') (i : F.obj m ⟶ x) :
    F.map (u ⊵ₗ m) ≫ δₗ F y' m ≫ y' ◁ i = (δₗ F y m ≫ y ◁ i) ≫ u ▷ x := by
  have h : F.map (u ⊵ₗ m) ≫ δₗ F y' m = δₗ F y m ≫ u ▷ F.obj m := δₗ_naturality_left F u m
  rw [reassoc_of% h, Category.assoc, whisker_exchange]

omit [MonoidalCategory C] in
/-- An inverse pair around an isomorphism cancels. -/
theorem comp_inv_hom_comp_eq_id {a b c : C} {f : a ⟶ b} {g : b ⟶ a} (h : f ≫ g = 𝟙 a)
    (e : c ≅ b) : (f ≫ e.inv) ≫ e.hom ≫ g = 𝟙 a := by simp [h]

omit [MonoidalCategory C] in
/-- An isomorphism around an inverse pair cancels. -/
theorem inv_comp_comp_hom_eq_id {a b c : C} {f : a ⟶ b} {g : b ⟶ a} (h : f ≫ g = 𝟙 a)
    (e : a ≅ c) : (e.inv ≫ f) ≫ g ≫ e.hom = 𝟙 c := by simp [reassoc_of% h]

omit [MonoidalLeftAction C M] in
/-- Moving an isomorphism across an inverse lineator. -/
theorem whiskerLeft_iso_square {y a b x x' e : C} {u : a ⟶ y ⊗ b} {u' : e ⟶ y ⊗ b}
    {i : b ⟶ x} {g : x ⟶ x'} {j : b ⟶ x'} (h : i ≫ g = j) (m : e ≅ a)
    (hu : u' = m.hom ≫ u) : (u ≫ y ◁ i) ≫ y ◁ g = m.inv ≫ 𝟙 e ≫ u' ≫ y ◁ j := by
  simp [hu, ← h]

omit [MonoidalLeftAction C M] in
/-- An inverse lineator whiskered by an object, with a comparison. -/
theorem whiskerRight_assoc_square {y a b c x x' : C} {u : a ⟶ y ⊗ b} (i : x ≅ b) (j : x' ≅ b ⊗ c)
    {r : x ⊗ c ⟶ x'} (h : r ≫ j.hom = i.hom ▷ c) :
    (u ≫ y ◁ i.inv) ▷ c ≫ (α_ y x c).hom ≫ y ◁ r =
      𝟙 (a ⊗ c) ≫ (u ▷ c ≫ (α_ y b c).hom) ≫ y ◁ j.inv := by
  rw [(Iso.eq_comp_inv j).2 h, comp_whiskerRight, Category.assoc,
    associator_naturality_middle_assoc,
    ← MonoidalCategory.whiskerLeft_comp, ← comp_whiskerRight_assoc, Iso.inv_hom_id,
    MonoidalCategory.id_whiskerRight, Category.id_comp, Category.id_comp, Category.assoc]

end Lineator

variable {k : Type w} [CommRing k]
  {C : Type (max u v)} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C]
  [∀ X : C, PreservesFiniteColimits (tensorLeft X)]
  [∀ X : C, PreservesFiniteColimits (tensorRight X)]
  [∀ c : C, PreservesColimitsOfSize.{v, v} (MonoidalRightAction.actionRight C c)]
  {D : Type (max u v)} [Category.{v} D] [MonoidalCategory D] [Preadditive D] [Linear k D]
  {M : Type (max u v)} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
  [MonoidalRightAction D M] [BimoduleCategory k C D M]
  [∀ d : D, PreservesColimitsOfSize.{v, v} (MonoidalRightAction.actionRight M d)]
  (hMr : ∀ m : M, IsCocontinuousLinear k (MonoidalLeftAction.actionRight C m : C ⥤ M))

/-- A composite through `ψ · ⊙ₗ m` is `ψ` acted on by a value isomorphic to that of the second
factor at `m`. -/
noncomputable def compActIso (ψ φ : CocontinuousModuleFunctor k C M C) {m : M} {x : C}
    (i : φ.obj.functor.obj m ≅ x) : comp (comp ψ (actObj hMr m)) φ ≅ ψ ⊙ᵣ x :=
  isoMk (NatIso.ofComponents
      (fun p ↦ (Functor.LeftLinear.μₗIso φ.obj.functor (ψ.obj.functor.obj p) m).symm ≪≫
        whiskerLeftIso (ψ.obj.functor.obj p) i)
      fun {p q} f ↦ by
        exact map_δₗ_exchange φ.obj.functor (ψ.obj.functor.map f) i.hom)
    fun c p ↦ map_δₗ_whiskerLeft φ.obj.functor (μₗ ψ.obj.functor c p) i.hom

/-- Acting on `φ` is composing the right action with it. -/
noncomputable def compUnitIso (d : D) (φ : CocontinuousModuleFunctor k C M C) :
    comp (d ⊙ₗ idObj k C M) φ ≅ d ⊙ₗ φ :=
  isoMk (Iso.refl (MonoidalRightAction.actionRight M d ⋙ φ.obj.functor)) fun c m ↦ by
    change (μₗ φ.obj.functor c _ ≫ φ.obj.functor.map (μₗ (d ⊙ₗ idObj k C M).obj.functor c m)) ≫
        𝟙 _ = c ⊴ₗ 𝟙 _ ≫ precompμ d φ c m
    rw [μₗ_action_idObj, Category.comp_id, MonoidalLeftAction.actionHomRight_id, Category.id_comp,
      precompμ]
    rfl

omit [MonoidalPreadditive C] [MonoidalLinear k C]
  [∀ X : C, PreservesFiniteColimits (tensorLeft X)]
  [∀ X : C, PreservesFiniteColimits (tensorRight X)]
  [∀ c : C, PreservesColimitsOfSize.{v, v} (MonoidalRightAction.actionRight C c)] in
/-- The inverse lineator of a module functor acted on from the left. -/
theorem δₗ_precomp (d : D) (φ : CocontinuousModuleFunctor k C M C) (y : C) (m : M) :
    δₗ (d ⊙ₗ φ).obj.functor y m =
      φ.obj.functor.map (BimoduleCategory.middle k y m d).hom ≫
        δₗ φ.obj.functor y (m ⊙ᵣ d) := by
  refine (cancel_epi (μₗ (d ⊙ₗ φ).obj.functor y m)).1
    ((Functor.LeftLinear.μₗ_comp_δₗ _ y m).trans ?_)
  exact (comp_inv_hom_comp_eq_id (Functor.LeftLinear.μₗ_comp_δₗ φ.obj.functor y (m ⊙ᵣ d))
    (φ.obj.functor.mapIso (BimoduleCategory.middle k y m d))).symm

/-- The inverse lineator of a module functor acted on from the right. -/
theorem δₗ_postcomp (φ : CocontinuousModuleFunctor k C M C) (c : C) (y : C) (m : M) :
    δₗ (φ ⊙ᵣ c).obj.functor y m =
      δₗ φ.obj.functor y m ▷ c ≫ (α_ y (φ.obj.functor.obj m) c).hom := by
  refine (cancel_epi (μₗ (φ ⊙ᵣ c).obj.functor y m)).1
    ((Functor.LeftLinear.μₗ_comp_δₗ _ y m).trans ?_)
  exact (inv_comp_comp_hom_eq_id
    ((comp_whiskerRight _ _ _).symm.trans ((congrArg (· ▷ c)
      (Functor.LeftLinear.μₗ_comp_δₗ φ.obj.functor y m)).trans
        (MonoidalCategory.id_whiskerRight _ _)))
    (α_ y (φ.obj.functor.obj m) c)).symm

variable [LocallySmall.{v} (CocontinuousModuleFunctor k C M C)]

/-- Components of the comparison, on the small copy. -/
theorem app_compActIso_hom (ψ φ : ShrinkHoms (CocontinuousModuleFunctor k C M C)) {m : M} {x : C}
    (i : (ShrinkHoms.fromShrinkHoms φ).obj.functor.obj m ≅ x) (p : M) :
    app ((ShrinkHoms.inverse _).map ((ShrinkHoms.functor (CocontinuousModuleFunctor k C M C)).mapIso
      (compActIso hMr (ShrinkHoms.fromShrinkHoms ψ) (ShrinkHoms.fromShrinkHoms φ) i)).hom) p =
      δₗ (ShrinkHoms.fromShrinkHoms φ).obj.functor
          ((ShrinkHoms.fromShrinkHoms ψ).obj.functor.obj p) m ≫
        (ShrinkHoms.fromShrinkHoms ψ).obj.functor.obj p ◁ i.hom :=
  congrArg (fun t ↦ app t p) (shrinkHoms_inverse_map_functor_map _)

omit [MonoidalPreadditive C] [MonoidalLinear k C]
  [∀ X : C, PreservesFiniteColimits (tensorLeft X)]
  [∀ X : C, PreservesFiniteColimits (tensorRight X)]
  [∀ c : C, PreservesColimitsOfSize.{v, v} (MonoidalRightAction.actionRight C c)] in
/-- Components of the comparison at the unit, on the small copy. -/
theorem app_compUnitIso_hom (d : D) (φ : ShrinkHoms (CocontinuousModuleFunctor k C M C)) (p : M) :
    app ((ShrinkHoms.inverse _).map ((ShrinkHoms.functor (CocontinuousModuleFunctor k C M C)).mapIso
      (compUnitIso d (ShrinkHoms.fromShrinkHoms φ))).hom) p = 𝟙 _ :=
  congrArg (fun t ↦ app t p) (shrinkHoms_inverse_map_functor_map (compUnitIso d _).hom)

variable [HasColimitsOfSize.{v, v} C]
  [∀ c : C, PreservesColimitsOfSize.{v, v} (MonoidalLeftAction.actionLeft C c)]
  [∀ c : C, PreservesColimitsOfSize.{v, v} (MonoidalRightAction.actionLeft C c : C ⥤ C)]
  [IsBilinearAction k C C]
  [MonoidalPreadditive D] [MonoidalLinear k D]
  [∀ X : D, PreservesFiniteColimits (tensorLeft X)]
  [∀ X : D, PreservesFiniteColimits (tensorRight X)]
  [IsBilinearAction k C M] [HasColimitsOfSize.{v, v} M]
  [∀ c : C, PreservesColimitsOfSize.{v, v} (MonoidalLeftAction.actionLeft M c)]
  [∀ m : M, PreservesColimitsOfSize.{v, v} (MonoidalRightAction.actionLeft D m : D ⥤ M)]
  [LocallySmall.{v} (CocontinuousModuleFunctor k C M M)]
  {Q : Type (max u v)} [Category.{v} Q] [Preadditive Q] [Linear k Q]
  [MonoidalLeftAction C Q] [MonoidalRightAction C Q] [BimoduleCategory k C C Q]
  (hMl : ∀ c : C, IsCocontinuousLinear k (MonoidalLeftAction.actionLeft M c))
  {T : BimoduleBalancedFunctor k C D C M (ShrinkHoms (CocontinuousModuleFunctor k C M C)) Q}
  (X : BimoduleExtension T (evalBimoduleBalanced k C D C M C))

/-- The zigzag at the module functors into `C`, which composes them with endofunctors. -/
noncomputable def compZigzag :
    BimoduleZigzagLeftData (tensorBimoduleBalanced (D := D) (E := D) (M := M) hMr hMl) T
      (unitBimoduleFunctor k C D M) X.G :=
  ⟨compBalanced k C D D C M M C,
    fun ψ m φ => (ShrinkHoms.functor (CocontinuousModuleFunctor k C M C)).mapIso
      (compActIso hMr (ShrinkHoms.fromShrinkHoms ψ) (ShrinkHoms.fromShrinkHoms φ)
        (X.iso m φ).symm),
    fun d φ => (ShrinkHoms.functor (CocontinuousModuleFunctor k C M C)).mapIso
      (compUnitIso d (ShrinkHoms.fromShrinkHoms φ)),
    ⟨fun {ψ ψ'} f m φ => shrink_hom_ext fun p ↦
       app_inverse_map_square ((app_compShrink_map _ φ p).trans
           (congrArg _ (app_tensorShrink_map hMr f m p)))
         (app_compActIso_hom hMr ψ' φ (X.iso m φ).symm p)
         (app_compActIso_hom hMr ψ φ (X.iso m φ).symm p)
         (app_congr (shrinkHoms_inverse_rightActionHomLeft f _) p)
         (map_δₗ_exchange (ShrinkHoms.fromShrinkHoms φ).obj.functor
           (app ((ShrinkHoms.inverse _).map f) p) (X.iso m φ).inv),
     fun ψ {a b} f φ => shrink_hom_ext fun p ↦
       app_inverse_map_square ((app_compShrink_map _ φ p).trans
           (congrArg _ (app_tensorShrink_obj_map hMr ψ f p)))
         (app_compActIso_hom hMr ψ φ (X.iso b φ).symm p)
         (app_compActIso_hom hMr ψ φ (X.iso a φ).symm p)
         (app_congr (shrinkHoms_inverse_rightActionHomRight ψ _) p)
         (map_δₗ_square _ f (CommSq.vert_inv ⟨X.iso_naturality_left f φ⟩).w),
     fun ψ m {φ φ'} f => shrink_hom_ext fun p ↦
       app_inverse_map_square (app_compShrink_obj_map _ f p)
         (app_compActIso_hom hMr ψ φ' (X.iso m φ').symm p)
         (app_compActIso_hom hMr ψ φ (X.iso m φ).symm p)
         (app_congr (shrinkHoms_inverse_rightActionHomRight ψ _) p)
         (comp_δₗ_square _ (app_μₗ ((ShrinkHoms.inverse _).map f) _ m)
           (CommSq.vert_inv ⟨X.iso_naturality_right m f⟩).w),
     fun ψ c m φ => shrink_hom_ext fun p ↦
       app_inverse_map_square ((app_compShrink_map _ φ p).trans
           (congrArg _ (app_tensorBalance_hom hMr ψ c m p)))
         (app_compActIso_hom hMr ψ φ (X.iso (c ⊙ₗ m) φ).symm p)
         (app_compActIso_hom hMr (ψ ⊙ᵣ c) φ (X.iso m φ).symm p)
         ((app_inverse_map_comp _ _ p).trans (congrArg₂ (· ≫ ·)
           (app_congr (shrinkHoms_inverse_rightAssoc_inv ψ c _) p)
           (app_congr (shrinkHoms_inverse_rightActionHomRight ψ _) p)))
         (map_assoc_δₗ (ShrinkHoms.fromShrinkHoms φ).obj.functor (X.iso m φ).inv
           (X.iso (c ⊙ₗ m) φ).inv (CommSq.vert_inv (g := whiskerLeftIso c (X.iso m φ))
             ⟨(Category.assoc _ _ _).trans (X.iso_leftAction c m φ)⟩).w.symm),
     fun ψ m d φ => shrink_hom_ext fun p ↦
       app_inverse_map_square (app_compActIso_hom hMr ψ φ (X.iso (m ⊙ᵣ d) φ).symm p)
         (app_congr (shrinkHoms_inverse_rightActionHomRight ψ _) p)
         ((app_compShrink_map _ φ p).trans
           (congrArg _ (app_congr (shrinkHoms_inverse_map_functor_map _) p)))
         ((app_inverse_map_comp _ _ p).trans (congrArg₂ (· ≫ ·) (app_compBalanceIso_hom _ d φ p)
           (app_compActIso_hom hMr ψ (d ⊙ₗ φ) (X.iso m (d ⊙ₗ φ)).symm p)))
         (whiskerLeft_iso_square
           ((Iso.inv_comp_eq _).2 ((Iso.eq_comp_inv _).2
             ((X.iso_balance m d φ).trans (Category.comp_id _))))
           ((ShrinkHoms.fromShrinkHoms φ).obj.functor.mapIso
             (BimoduleCategory.middle k ((ShrinkHoms.fromShrinkHoms ψ).obj.functor.obj p) m d))
           (δₗ_precomp d (ShrinkHoms.fromShrinkHoms φ) _ m)),
     fun d ψ m φ => shrink_hom_ext fun p ↦
       app_inverse_map_square ((app_congr (shrinkHoms_inverse_actionHomRight d _) p).trans
           (app_compActIso_hom hMr ψ φ (X.iso m φ).symm (p ⊙ᵣ d)))
         (app_shrinkMiddle_inv d ψ _ p) (app_compLeftIso_hom d _ φ p)
         ((app_inverse_map_comp _ _ p).trans (congrArg₂ (· ≫ ·)
           ((app_compShrink_map _ φ p).trans ((congrArg _ (app_tensorLeftIso_hom hMr d ψ m p)).trans
             ((ShrinkHoms.fromShrinkHoms φ).obj.functor.map_id _)))
           (app_compActIso_hom hMr (d ⊙ₗ ψ) φ (X.iso m φ).symm p)))
         ((Category.comp_id _).trans ((Category.id_comp _).trans (Category.id_comp _)).symm),
     fun ψ m φ c => shrink_hom_ext fun p ↦
       app_inverse_map_square ((app_congr (shrinkHoms_inverse_rightActionHomLeft _ c) p).trans
           (congrArg (· ▷ c) (app_compActIso_hom hMr ψ φ (X.iso m φ).symm p)))
         ((app_inverse_map_comp _ _ p).trans (congrArg₂ (· ≫ ·)
           (app_congr (shrinkHoms_inverse_rightAssoc_inv ψ _ c) p)
           (app_congr (shrinkHoms_inverse_rightActionHomRight ψ _) p)))
         (app_compRightIso_hom _ φ c p)
         (app_compActIso_hom hMr ψ (φ ⊙ᵣ c) (X.iso m (φ ⊙ᵣ c)).symm p)
         ((whiskerRight_assoc_square (X.iso m φ) (X.iso m (φ ⊙ᵣ c))
           ((Category.assoc _ _ _).trans ((X.iso_rightAction m φ c).trans
             (Category.comp_id _)))).trans
           (congrArg (fun t ↦ _ ≫ t ≫ _) (δₗ_postcomp (ShrinkHoms.fromShrinkHoms φ) c _ m).symm)),
     fun {d d'} f φ => shrink_hom_ext fun p ↦
       app_inverse_map_square ((app_compShrink_map _ φ p).trans
           (congrArg _ (app_unitFunctor_map f p)))
         (app_compUnitIso_hom d' φ p) (app_compUnitIso_hom d φ p)
         (app_congr (shrinkHoms_inverse_actionHomLeft f φ) p)
         ((Category.comp_id _).trans (Category.id_comp _).symm),
     fun d {φ φ'} f => shrink_hom_ext fun p ↦
       app_inverse_map_square (app_compShrink_obj_map _ f p)
         (app_compUnitIso_hom d φ' p) (app_compUnitIso_hom d φ p)
         (app_congr (shrinkHoms_inverse_actionHomRight d f) p)
         ((Category.comp_id _).trans (Category.id_comp _).symm),
     fun d d' φ => shrink_hom_ext fun p ↦
       app_inverse_map_square ((app_compShrink_map _ φ p).trans
           (congrArg _ (app_shrinkUnitRightIso_hom d d' p)))
         ((app_inverse_map_comp _ _ p).trans (congrArg₂ (· ≫ ·) (app_compUnitIso_hom (d ⊗ d') φ p)
           (app_congr (shrinkHoms_inverse_leftAssoc_hom d d' φ) p)))
         (app_compBalanceIso_hom _ d' φ p) (app_compUnitIso_hom d (d' ⊙ₗ φ) p)
         ((congrArg (_ ≫ ·) (Category.id_comp _)).trans
           ((((ShrinkHoms.fromShrinkHoms φ).obj.functor.mapIso (αᵣ p d d')).inv_hom_id).trans
             (Category.id_comp _).symm)),
     fun d' d φ => shrink_hom_ext fun p ↦ by
       rw [app_inverse_map_comp, app_inverse_map_comp, app_inverse_map_comp]
       refine ((congrArg₂ (· ≫ ·) (app_compLeftIso_hom d' _ φ p) (congrArg₂ (· ≫ ·)
         ((app_compShrink_map _ φ p).trans (congrArg _ (app_unitLeft_hom d' d p)))
         (congrArg₂ (· ≫ ·) (app_compUnitIso_hom (d' ⊗ d) φ p)
           (app_congr (shrinkHoms_inverse_leftAssoc_hom d' d φ) p)))).trans ?_).trans
         ((app_congr (shrinkHoms_inverse_actionHomRight d' _) p).trans
           (app_compUnitIso_hom d φ (p ⊙ᵣ d'))).symm
       exact (Category.id_comp _).trans ((congrArg (_ ≫ ·) (Category.id_comp _)).trans
         ((ShrinkHoms.fromShrinkHoms φ).obj.functor.mapIso (αᵣ p d' d)).inv_hom_id),
     fun d φ c => shrink_hom_ext fun p ↦
       app_inverse_map_square (app_compRightIso_hom _ φ c p) (app_compUnitIso_hom d (φ ⊙ᵣ c) p)
         ((app_congr (shrinkHoms_inverse_rightActionHomLeft _ c) p).trans
           (congrArg (· ▷ c) (app_compUnitIso_hom d φ p)))
         (app_shrinkMiddle_hom d φ c p)
         (congrArg (· ≫ _) (MonoidalCategory.id_whiskerRight _ c).symm)⟩⟩

end Canon.CocontinuousModuleFunctor
