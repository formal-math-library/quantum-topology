import Canon.Other.Proofs.Lemmas.Category.BalancedDeligneKelly.SplitCriterion
import Canon.Other.Proofs.Lemmas.Category.CocontinuousModuleFunctor.Composition
import Canon.Other.Proofs.Lemmas.Category.CocontinuousModuleFunctor.Evaluation
import Canon.Other.Proofs.Lemmas.Category.CocontinuousModuleFunctor.Identity

/-!
# When evaluation is a balanced product

For a `C`-`D`-bimodule category `M`, suppose that right action identifies `D` with the module
endofunctors of `M` and that the unit of `C` is a direct summand of a value of a module functor
from `M` to `C`. Then evaluation exhibits `C` as the balanced Deligne–Kelly product over `D` of `M`
with the module functors from `M` to `C`.

See more: Etingof, Gelaki, Nikshych, Ostrik, *Tensor categories*, Proposition 7.11.1 and
Theorem 7.12.11.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear Functor.OplaxLeftLinear

namespace Canon.CocontinuousModuleFunctor

universe w v u

attribute [local instance] shrinkHomsLeftAction shrinkHomsRightAction
  shrinkHomsRightActionStruct shrinkHomsLeftActionStruct

attribute [local instance] MonoidalCategory.selfLeftAction MonoidalCategory.selRightfAction
  BimoduleCategory.regular

variable {k : Type w} [CommRing k]
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]

section Retract

variable {φ : CocontinuousModuleFunctor k C M C} {m₀ : M}
  (R : Retract (𝟙_ C) (φ.obj.functor.obj m₀))

/-- An object is a summand of the value at the object it gives out of `m₀`: the projection. -/
def retractProj (x : C) : φ.obj.functor.obj (x ⊙ₗ m₀) ⟶ x :=
  δₗ φ.obj.functor x m₀ ≫ x ◁ R.r ≫ (ρ_ x).hom

/-- An object is a summand of the value at the object it gives out of `m₀`: the inclusion. -/
def retractIncl (x : C) : x ⟶ φ.obj.functor.obj (x ⊙ₗ m₀) :=
  (ρ_ x).inv ≫ x ◁ R.i ≫ μₗ φ.obj.functor x m₀

theorem retractIncl_proj (x : C) : retractIncl R x ≫ retractProj R x = 𝟙 x := by
  simp only [retractIncl, retractProj, Category.assoc, Functor.LeftLinear.μₗ_comp_δₗ_assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, R.retract]
  simp

theorem retractProj_naturality {x y : C} (f : x ⟶ y) :
    φ.obj.functor.map (f ⊵ₗ m₀) ≫ retractProj R y = retractProj R x ≫ f := by
  simp only [retractProj, Category.assoc]
  have h : φ.obj.functor.map (f ⊵ₗ m₀) ≫ δₗ φ.obj.functor y m₀ =
      δₗ φ.obj.functor x m₀ ≫ f ▷ φ.obj.functor.obj m₀ :=
    δₗ_naturality_left φ.obj.functor f m₀
  rw [reassoc_of% h, ← whisker_exchange_assoc, rightUnitor_naturality]

theorem retractIncl_naturality {x y : C} (f : x ⟶ y) :
    f ≫ retractIncl R y = retractIncl R x ≫ φ.obj.functor.map (f ⊵ₗ m₀) := by
  simp only [retractIncl, Category.assoc, ← μₗ_naturality_left]
  change _ = _ ≫ _ ≫ f ▷ _ ≫ _
  rw [whisker_exchange_assoc, rightUnitor_inv_naturality_assoc]

theorem μ_retractProj (c x : C) :
    μₗ φ.obj.functor c (x ⊙ₗ m₀) ≫ φ.obj.functor.map (αₗ c x m₀).inv ≫ retractProj R (c ⊗ x) =
      c ◁ retractProj R x := by
  rw [← cancel_epi (c ◁ μₗ φ.obj.functor x m₀)]
  have h : c ◁ μₗ φ.obj.functor x m₀ ≫ μₗ φ.obj.functor c (x ⊙ₗ m₀) ≫
      φ.obj.functor.map (αₗ c x m₀).inv =
        (α_ c x (φ.obj.functor.obj m₀)).inv ≫ μₗ φ.obj.functor (c ⊗ x) m₀ :=
    μₗ_associativity_inv φ.obj.functor c x m₀
  have h' : c ◁ μₗ φ.obj.functor x m₀ ≫ c ◁ δₗ φ.obj.functor x m₀ = 𝟙 _ :=
    (MonoidalCategory.whiskerLeft_comp _ _ _).symm.trans
      ((congrArg (c ◁ ·) (Functor.LeftLinear.μₗ_comp_δₗ φ.obj.functor x m₀)).trans
        (MonoidalCategory.whiskerLeft_id _ _))
  simp only [retractProj, MonoidalCategory.whiskerLeft_comp]
  rw [reassoc_of% h, Functor.LeftLinear.μₗ_comp_δₗ_assoc,
    reassoc_of% h', rightUnitor_tensor_hom, tensor_whiskerLeft]
  simp

theorem μ_retractIncl (c x : C) :
    c ◁ retractIncl R x ≫ μₗ φ.obj.functor c (x ⊙ₗ m₀) ≫ φ.obj.functor.map (αₗ c x m₀).inv =
      retractIncl R (c ⊗ x) := by
  have h : c ◁ μₗ φ.obj.functor x m₀ ≫ μₗ φ.obj.functor c (x ⊙ₗ m₀) ≫
      φ.obj.functor.map (αₗ c x m₀).inv =
        (α_ c x (φ.obj.functor.obj m₀)).inv ≫ μₗ φ.obj.functor (c ⊗ x) m₀ :=
    μₗ_associativity_inv φ.obj.functor c x m₀
  simp only [retractIncl, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [h, tensor_whiskerLeft]
  simp

end Retract

variable [LocallySmall.{v} (CocontinuousModuleFunctor k C M C)]
  {D : Type u} [Category.{v} D] [MonoidalCategory D] [Preadditive D] [Linear k D]
  [MonoidalRightAction D M] [BimoduleCategory k C D M]
  [∀ d : D, PreservesColimitsOfSize.{v, v} (MonoidalRightAction.actionRight M d)]
  (hM : ∀ m : M, IsCocontinuousLinear k (MonoidalLeftAction.actionRight C m : C ⥤ M))
  [(MonoidalLeftAction.actionRight D (idObj k C M) :
    D ⥤ CocontinuousModuleFunctor k C M M).IsEquivalence]

/-- The coefficient of a module functor to `C` at the object `m₀`. -/
noncomputable def coefficient (m₀ : M) : ShrinkHoms (CocontinuousModuleFunctor k C M C) ⥤ D :=
  ((ShrinkHoms.equivalence _).inverse ⋙ compFunctor.flip.obj (actObj hM m₀)) ⋙
    (MonoidalLeftAction.actionRight D (idObj k C M) :
      D ⥤ CocontinuousModuleFunctor k C M M).inv

/-- Acting by the coefficient is the functor followed by acting on `m₀`. -/
noncomputable def coefficientIso (m₀ : M) (X : ShrinkHoms (CocontinuousModuleFunctor k C M C)) :
    (coefficient (D := D) hM m₀).obj X ⊙ₗ idObj k C M ≅
      comp (ShrinkHoms.fromShrinkHoms X) (actObj hM m₀) :=
  (MonoidalLeftAction.actionRight D (idObj k C M) :
      D ⥤ CocontinuousModuleFunctor k C M M).asEquivalence.counitIso.app _

theorem coefficientIso_naturality (m₀ : M) {X Y : ShrinkHoms (CocontinuousModuleFunctor k C M C)}
    (f : X ⟶ Y) (m : M) :
    m ⊴ᵣ (coefficient (D := D) hM m₀).map f ≫ app (coefficientIso (D := D) hM m₀ Y).hom m =
      app (coefficientIso (D := D) hM m₀ X).hom m ≫ app ((ShrinkHoms.inverse _).map f) m ⊵ₗ m₀ :=
  congrArg (fun t ↦ app t m) ((MonoidalLeftAction.actionRight D (idObj k C M) :
      D ⥤ CocontinuousModuleFunctor k C M M).asEquivalence.counitIso.hom.naturality
    ((compFunctor.flip.obj (actObj hM m₀)).map ((ShrinkHoms.inverse _).map f)))

theorem μ_coefficientIso (m₀ : M) (X : ShrinkHoms (CocontinuousModuleFunctor k C M C)) (c : C)
    (m : M) :
    (BimoduleCategory.middle k c m ((coefficient (D := D) hM m₀).obj X)).inv ≫
        app (coefficientIso (D := D) hM m₀ X).hom (c ⊙ₗ m) =
      c ⊴ₗ app (coefficientIso (D := D) hM m₀ X).hom m ≫
        (αₗ c ((ShrinkHoms.fromShrinkHoms X).obj.functor.obj m) m₀).inv ≫
          μₗ (ShrinkHoms.fromShrinkHoms X).obj.functor c m ⊵ₗ m₀ := by
  have h := app_μₗ (coefficientIso (D := D) hM m₀ X).hom c m
  rw [μₗ_action_idObj] at h
  exact h

/-- The identity components from acting on a composite to the composite of acting. -/
noncomputable def actCompIso (d : D) (X : ShrinkHoms (CocontinuousModuleFunctor k C M C)) (m₀ : M) :
    d ⊙ₗ comp (ShrinkHoms.fromShrinkHoms X) (actObj hM m₀) ≅
      comp (ShrinkHoms.fromShrinkHoms (d ⊙ₗ X)) (actObj hM m₀) :=
  isoMk (Iso.refl _) fun c m ↦ by
    let x := (ShrinkHoms.fromShrinkHoms X).obj.functor
    change (((αₗ c (x.obj (m ⊙ᵣ d)) m₀).inv ≫ μₗ x c (m ⊙ᵣ d) ⊵ₗ m₀) ≫
        x.map (BimoduleCategory.middle k c m d).inv ⊵ₗ m₀) ≫ 𝟙 _ =
      c ⊴ₗ 𝟙 (x.obj (m ⊙ᵣ d) ⊙ₗ m₀) ≫ (αₗ c (x.obj (m ⊙ᵣ d)) m₀).inv ≫
        (μₗ x c (m ⊙ᵣ d) ≫ x.map (BimoduleCategory.middle k c m d).inv) ⊵ₗ m₀
    simp

variable {φ : ShrinkHoms (CocontinuousModuleFunctor k C M C)} {m₀ : M}
    (R : Retract (𝟙_ C) ((ShrinkHoms.fromShrinkHoms φ).obj.functor.obj m₀))

/-- A module functor to `C` is a summand of the one its coefficient gives: the projection. -/
noncomputable def coefficientProj (X : ShrinkHoms (CocontinuousModuleFunctor k C M C)) :
    (coefficient (D := D) hM m₀).obj X ⊙ₗ φ ⟶ X :=
  (ShrinkHoms.functor (CocontinuousModuleFunctor k C M C)).map (homMk
    (F := (coefficient (D := D) hM m₀).obj X ⊙ₗ ShrinkHoms.fromShrinkHoms φ)
    (G := ShrinkHoms.fromShrinkHoms X)
    { app := fun m ↦ (ShrinkHoms.fromShrinkHoms φ).obj.functor.map
          (app (coefficientIso (D := D) hM m₀ X).hom m) ≫ retractProj R _
      naturality := fun m m' f ↦ by
        let p := (ShrinkHoms.fromShrinkHoms φ).obj.functor
        have key : ∀ {a a' : M} {z z' : C} (g : z ⟶ z') (u : a ⟶ a') (s : a ⟶ z ⊙ₗ m₀)
            (t : a' ⟶ z' ⊙ₗ m₀), u ≫ t = s ≫ g ⊵ₗ m₀ →
              p.map u ≫ p.map t ≫ retractProj R z' = (p.map s ≫ retractProj R z) ≫ g :=
          fun g u s t h ↦ by
            rw [← p.map_comp_assoc, h, p.map_comp, Category.assoc, retractProj_naturality,
              Category.assoc]
        exact key _ _ _ _ ((coefficientIso (D := D) hM m₀ X).hom.hom.natTrans.naturality f) }
    fun c m ↦ by
      let p := (ShrinkHoms.fromShrinkHoms φ).obj.functor
      have key : ∀ {a a' : M} {z z' : C} (g : c ⊗ z ⟶ z') (u : c ⊙ₗ a ⟶ a') (s : a ⟶ z ⊙ₗ m₀)
          (t : a' ⟶ z' ⊙ₗ m₀), u ≫ t = c ⊴ₗ s ≫ (αₗ c z m₀).inv ≫ g ⊵ₗ m₀ →
            (μₗ p c a ≫ p.map u) ≫ p.map t ≫ retractProj R z' =
              c ◁ (p.map s ≫ retractProj R z) ≫ g := fun {a a' z z'} g u s t h ↦ by
        have hn : μₗ p c a ≫ p.map (c ⊴ₗ s) = c ◁ p.map s ≫ μₗ p c (z ⊙ₗ m₀) :=
          (μₗ_naturality_right p c s).symm
        rw [Category.assoc, ← p.map_comp_assoc, h, p.map_comp, p.map_comp, Category.assoc,
          Category.assoc, reassoc_of% hn, retractProj_naturality, reassoc_of% μ_retractProj R,
          MonoidalCategory.whiskerLeft_comp, Category.assoc]
      exact key _ _ _ _ (μ_coefficientIso hM m₀ X c m))

theorem app_coefficientProj (X : ShrinkHoms (CocontinuousModuleFunctor k C M C)) (m : M) :
    app ((ShrinkHoms.inverse _).map (coefficientProj hM R X)) m =
      (ShrinkHoms.fromShrinkHoms φ).obj.functor.map (app (coefficientIso (D := D) hM m₀ X).hom m) ≫
        retractProj R _ :=
  congrArg (fun t ↦ app t m) (shrinkHoms_inverse_map_functor_map _)

/-- A module functor to `C` is a summand of the one its coefficient gives: the inclusion. -/
noncomputable def coefficientIncl (X : ShrinkHoms (CocontinuousModuleFunctor k C M C)) : X ⟶
    (coefficient (D := D) hM m₀).obj X ⊙ₗ φ :=
  (ShrinkHoms.functor (CocontinuousModuleFunctor k C M C)).map (homMk
    (F := ShrinkHoms.fromShrinkHoms X)
    (G := (coefficient (D := D) hM m₀).obj X ⊙ₗ ShrinkHoms.fromShrinkHoms φ)
    { app := fun m ↦ retractIncl R _ ≫ (ShrinkHoms.fromShrinkHoms φ).obj.functor.map
          (app (coefficientIso (D := D) hM m₀ X).inv m)
      naturality := fun m m' f ↦ by
        let p := (ShrinkHoms.fromShrinkHoms φ).obj.functor
        have key : ∀ {a a' : M} {z z' : C} (g : z ⟶ z') (u : a ⟶ a') (s : z ⊙ₗ m₀ ⟶ a)
            (t : z' ⊙ₗ m₀ ⟶ a'), g ⊵ₗ m₀ ≫ t = s ≫ u →
              g ≫ retractIncl R z' ≫ p.map t = (retractIncl R z ≫ p.map s) ≫ p.map u :=
          fun g u s t h ↦ by
            rw [← Category.assoc, retractIncl_naturality, Category.assoc, ← p.map_comp, h,
              p.map_comp, Category.assoc]
        exact key _ _ _ _ ((coefficientIso (D := D) hM m₀ X).inv.hom.natTrans.naturality f) }
    fun c m ↦ by
      let p := (ShrinkHoms.fromShrinkHoms φ).obj.functor
      have h := app_μₗ (coefficientIso (D := D) hM m₀ X).inv c m
      rw [μₗ_action_idObj] at h
      have key : ∀ {a a' : M} {z z' : C} (g : c ⊗ z ⟶ z') (u : c ⊙ₗ a ⟶ a') (s : z ⊙ₗ m₀ ⟶ a)
          (t : z' ⊙ₗ m₀ ⟶ a'), ((αₗ c z m₀).inv ≫ g ⊵ₗ m₀) ≫ t = c ⊴ₗ s ≫ u →
            g ≫ retractIncl R z' ≫ p.map t =
              c ◁ (retractIncl R z ≫ p.map s) ≫ μₗ p c a ≫ p.map u := fun {a a' z z'} g u s t h ↦ by
        have hn : c ◁ p.map s ≫ μₗ p c a = μₗ p c (z ⊙ₗ m₀) ≫ p.map (c ⊴ₗ s) :=
          μₗ_naturality_right p c s
        rw [← Category.assoc, retractIncl_naturality, ← μ_retractIncl R,
          MonoidalCategory.whiskerLeft_comp]
        simp only [Category.assoc]
        rw [reassoc_of% hn, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp]
        exact congrArg (fun t ↦ c ◁ retractIncl R z ≫ μₗ p c (z ⊙ₗ m₀) ≫ p.map t)
          ((Category.assoc _ _ _).symm.trans h)
      exact key _ _ _ _ h)

theorem app_coefficientIncl (X : ShrinkHoms (CocontinuousModuleFunctor k C M C)) (m : M) :
    app ((ShrinkHoms.inverse _).map (coefficientIncl hM R X)) m =
      retractIncl R _ ≫ (ShrinkHoms.fromShrinkHoms φ).obj.functor.map
        (app (coefficientIso (D := D) hM m₀ X).inv m) :=
  congrArg (fun t ↦ app t m) (shrinkHoms_inverse_map_functor_map _)

/-- The lax lineator of the coefficient. -/
noncomputable def coefficientμ (a : D) (X : ShrinkHoms (CocontinuousModuleFunctor k C M C)) :
    a ⊗ (coefficient (D := D) hM m₀).obj X ⟶ (coefficient (D := D) hM m₀).obj (a ⊙ₗ X) :=
  (MonoidalLeftAction.actionRight D (idObj k C M) :
      D ⥤ CocontinuousModuleFunctor k C M M).preimage
    ((αₗ a ((coefficient (D := D) hM m₀).obj X) (idObj k C M)).hom ≫
      a ⊴ₗ (coefficientIso hM m₀ X).hom ≫ (actCompIso hM a X m₀).hom ≫
        (coefficientIso hM m₀ (a ⊙ₗ X)).inv)

theorem coefficientμ_hom (a : D) (X : ShrinkHoms (CocontinuousModuleFunctor k C M C)) (m : M) :
    m ⊴ᵣ coefficientμ (m₀ := m₀) hM a X ≫ app (coefficientIso hM m₀ (a ⊙ₗ X)).hom m =
      (αᵣ m a ((coefficient (D := D) hM m₀).obj X)).hom ≫
        app (coefficientIso hM m₀ X).hom (m ⊙ᵣ a) := by
  have key : ∀ {P Q S T T' : CocontinuousModuleFunctor k C M M} (u : P ⟶ Q) (v : Q ⟶ S) (c : S ⟶ T)
      (e : T' ≅ T), (u ≫ v ≫ c ≫ e.inv) ≫ e.hom = u ≫ v ≫ c := by simp
  have h := congrArg (fun t ↦ app t m) ((congrArg (· ≫ (coefficientIso hM m₀ (a ⊙ₗ X)).hom)
    (Functor.map_preimage (MonoidalLeftAction.actionRight D (idObj k C M) :
        D ⥤ CocontinuousModuleFunctor k C M M)
      ((αₗ a ((coefficient (D := D) hM m₀).obj X) (idObj k C M)).hom ≫
        a ⊴ₗ (coefficientIso hM m₀ X).hom ≫ (actCompIso hM a X m₀).hom ≫
          (coefficientIso hM m₀ (a ⊙ₗ X)).inv))).trans (key _ _ _ _))
  refine h.trans ?_
  exact congrArg ((αᵣ m a ((coefficient (D := D) hM m₀).obj X)).hom ≫ ·)
    (Category.comp_id (app (coefficientIso hM m₀ X).hom (m ⊙ᵣ a)))

variable [MonoidalPreadditive C] [MonoidalLinear k C]
  [∀ X : C, PreservesFiniteColimits (tensorLeft X)]
  [∀ X : C, PreservesFiniteColimits (tensorRight X)]
  [HasColimitsOfSize.{v, v} C]
  [∀ c : C, PreservesColimitsOfSize.{v, v} (MonoidalLeftAction.actionLeft C c)]
  [∀ c : C, PreservesColimitsOfSize.{v, v} (MonoidalRightAction.actionRight C c)]
  [∀ l : C, PreservesColimitsOfSize.{v, v} (MonoidalRightAction.actionLeft C l : C ⥤ C)]
  [IsBilinearAction k C C]
  [∀ m : M, PreservesColimitsOfSize.{v, v} (MonoidalRightAction.actionLeft D m : D ⥤ M)]

/-- Evaluation splits off its values at `φ`. -/
noncomputable def evalSplitting :
    (evalBimoduleBalanced k C D C M C).toBalancedFunctor.Splitting where
  J := MonoidalLeftAction.actionRight C m₀
  isCocontinuousLinear_J := hM m₀
  n₀ := φ
  W := coefficient (D := D) hM m₀
  κ := coefficientμ hM
  ω m X := (forget k C M M ⋙ (evaluation M M).obj m).mapIso (coefficientIso (D := D) hM m₀ X).symm
  ω_naturality_left f X := ((coefficientIso (D := D) hM m₀ X).inv.hom.natTrans.naturality f)
  ω_naturality_right m {X Y} f := by
    let x := (forget k C M M ⋙ (evaluation M M).obj m).mapIso (coefficientIso (D := D) hM m₀ X)
    let y := (forget k C M M ⋙ (evaluation M M).obj m).mapIso (coefficientIso (D := D) hM m₀ Y)
    exact (Iso.eq_inv_comp x).2 ((Category.assoc _ _ _).symm.trans
      ((Iso.comp_inv_eq y).2 (coefficientIso_naturality hM m₀ f m).symm))
  ω_balance m a X := by
    let W := coefficient (D := D) hM m₀
    let x := (forget k C M M ⋙ (evaluation M M).obj (m ⊙ᵣ a)).mapIso
      (coefficientIso (D := D) hM m₀ X)
    let y := (forget k C M M ⋙ (evaluation M M).obj m).mapIso
      (coefficientIso (D := D) hM m₀ (a ⊙ₗ X))
    have key : ∀ {P P' Q S : M} (b : P ≅ P') (c : Q ≅ P) (e : S ≅ P') (t : Q ⟶ S),
        t ≫ e.hom = c.hom ≫ b.hom → e.inv = b.inv ≫ c.inv ≫ t := fun b c e t h ↦ by
      rw [← cancel_mono e.hom, Category.assoc, Category.assoc, h]
      simp
    exact ((congrArg (· ≫ y.inv) ((MonoidalLeftAction.actionRight C m₀).map_id _)).trans
      (Category.id_comp y.inv)).trans (key x (αᵣ m a (W.obj X)) y _ (coefficientμ_hom hM a X m))
  u := coefficientProj hM R
  u_naturality {X Y} f := shrink_hom_ext fun m ↦ by
    rw [app_inverse_map_comp, app_inverse_map_comp, app_coefficientProj, app_coefficientProj,
      shrinkHoms_inverse_actionHomLeft]
    let p := (ShrinkHoms.fromShrinkHoms φ).obj.functor
    have key : ∀ {a a' : M} {z z' : C} (g : z ⟶ z') (u : a ⟶ a') (s : a ⟶ z ⊙ₗ m₀)
        (t : a' ⟶ z' ⊙ₗ m₀), u ≫ t = s ≫ g ⊵ₗ m₀ →
          p.map u ≫ p.map t ≫ retractProj R z' = (p.map s ≫ retractProj R z) ≫ g :=
      fun g u s t h ↦ by
        rw [← p.map_comp_assoc, h, p.map_comp, Category.assoc, retractProj_naturality,
          Category.assoc]
    exact key _ _ _ _ (coefficientIso_naturality hM m₀ f m)
  u_linear a X := shrink_hom_ext fun m ↦ by
    rw [app_inverse_map_comp, app_inverse_map_comp, app_coefficientProj,
      shrinkHoms_inverse_actionHomLeft, shrinkHoms_inverse_leftAssoc_hom,
      shrinkHoms_inverse_actionHomRight]
    let p := (ShrinkHoms.fromShrinkHoms φ).obj.functor
    have key : ∀ {P Q S : M} {z : C} (u : P ⟶ Q) (v : Q ⟶ z ⊙ₗ m₀) (c : P ⟶ S)
        (b : S ⟶ z ⊙ₗ m₀), u ≫ v = c ≫ b →
          p.map u ≫ p.map v ≫ retractProj R z = p.map c ≫ p.map b ≫ retractProj R z :=
      fun u v c b h ↦ by rw [← p.map_comp_assoc, h, p.map_comp_assoc]
    exact (key _ _ _ _ (coefficientμ_hom hM a X m)).trans
      (congrArg (p.map (αᵣ m a _).hom ≫ ·) (app_coefficientProj hM R X (m ⊙ᵣ a)).symm)
  v := coefficientIncl hM R
  v_u X := shrink_hom_ext fun m ↦ by
    rw [app_inverse_map_comp, app_coefficientProj, app_coefficientIncl, app_inverse_map_id]
    let p := (ShrinkHoms.fromShrinkHoms φ).obj.functor
    have key : ∀ {a : M} {z : C} (t : z ⊙ₗ m₀ ≅ a),
        (retractIncl R z ≫ p.map t.hom) ≫ p.map t.inv ≫ retractProj R z = 𝟙 z := fun t ↦ by
      rw [Category.assoc, ← p.map_comp_assoc, t.hom_inv_id, CategoryTheory.Functor.map_id,
        Category.id_comp, retractIncl_proj]
    exact key ((forget k C M M ⋙ (evaluation M M).obj m).mapIso
      (coefficientIso (D := D) hM m₀ X).symm)
  s := { app := retractIncl R, naturality := fun _ _ f ↦ retractIncl_naturality R f }
  r := { app := retractProj R, naturality := fun _ _ f ↦ retractProj_naturality R f }
  s_r := NatTrans.ext (funext (retractIncl_proj R))
  s_app m X := by
    let p := (ShrinkHoms.fromShrinkHoms φ).obj.functor
    have key : ∀ {a : M} {z : C} (t : z ⊙ₗ m₀ ≅ a),
        retractIncl R z = (retractIncl R z ≫ p.map t.hom) ≫ 𝟙 _ ≫ p.map t.inv := fun t ↦ by
      rw [Category.id_comp, Category.assoc, ← p.map_comp, t.hom_inv_id,
        CategoryTheory.Functor.map_id, Category.comp_id]
    exact (key ((forget k C M M ⋙ (evaluation M M).obj m).mapIso
      (coefficientIso (D := D) hM m₀ X).symm)).trans
        (congrArg (· ≫ _) (app_coefficientIncl hM R X m).symm)
  r_app m X := by
    let p := (ShrinkHoms.fromShrinkHoms φ).obj.functor
    have key : ∀ {a : M} {z : C} (t : z ⊙ₗ m₀ ≅ a),
        retractProj R z = p.map t.hom ≫ 𝟙 _ ≫ p.map t.inv ≫ retractProj R z := fun t ↦ by
      rw [Category.id_comp, ← p.map_comp_assoc, t.hom_inv_id, CategoryTheory.Functor.map_id,
        Category.id_comp]
    exact (key ((forget k C M M ⋙ (evaluation M M).obj m).mapIso
      (coefficientIso (D := D) hM m₀ X).symm)).trans
        (congrArg (fun t ↦ _ ≫ _ ≫ t) (app_coefficientProj hM R X m).symm)

include hM R in
/-- If right action identifies `D` with the module endofunctors and the unit is a summand of a
value, evaluation is a balanced Deligne–Kelly product. -/
theorem isBalancedDeligneKellyProduct_eval [IsLocallyPresentable.{v} C] :
    (evalBimoduleBalanced k C D C M C).toBalancedFunctor.IsBalancedDeligneKellyProduct :=
  (evalSplitting hM R).isBalancedDeligneKellyProduct isCocontinuousBilinear_evalShrink

end Canon.CocontinuousModuleFunctor
