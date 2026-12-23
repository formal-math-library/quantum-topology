import Canon.Lemmas.MainEquivalence.LinearFunctions.Detection
import Canon.Lemmas.MainEquivalence.Reducible.TelescopeValues

/-!
# The values of the image of a telescope

A telescope of products for an object `A₀` may be given by functions on the products.  Its image
under monoidal functors is then given by the images of these functions, provided that the evaluation
of `A₀`, the function of the label and the function of `C₀` correspond to those of the image.

## Main results

* `SatakeTheory.MainEquivalence.map_tensorPowMap_comp_functionPower`: products of linear functions are
  natural.
* `SatakeTheory.MainEquivalence.map_product_comp`: products of functions under monoidal functors.
* `SatakeTheory.MainEquivalence.map_functionPower_comp`: powers of functions under monoidal functors.
* `SatakeTheory.MainEquivalence.LabelTelescope.HasValues.of_hasImage`: the values of the image.
-/

universe w v' v u' u

open CategoryTheory Limits MonoidalCategory Pretriangulated BraidRep Functor.LaxMonoidal
  Functor.OplaxMonoidal MainEquivalence

namespace SatakeTheory.MainEquivalence

section Functions

variable {𝒞₀ 𝒞 𝒲₀ 𝒲 : Type*} [Category* 𝒞₀] [MonoidalCategory 𝒞₀] [Category* 𝒞]
  [MonoidalCategory 𝒞] [Category* 𝒲₀] [MonoidalCategory 𝒲₀] [Category* 𝒲] [MonoidalCategory 𝒲]

/-- Products of linear functions are natural. -/
theorem map_tensorPowMap_comp_functionPower {F : 𝒞 ⥤ 𝒲} [F.Monoidal] {X Y : 𝒞} (x : X ⟶ Y)
    (α : F.obj Y ⟶ 𝟙_ 𝒲) (m : ℕ) :
    F.map (tensorPowMap x m) ≫ functionPower F α m = functionPower F (F.map x ≫ α) m := by
  induction m with
  | zero => exact (congrArg (· ≫ _) (F.map_id _)).trans (Category.id_comp _)
  | succ m ih =>
    rw [functionPower_succ, functionPower_succ, ← ih, ← tensorHom_comp_tensorHom]
    change F.map (x ⊗ₘ tensorPowMap x m) ≫ δ F _ _ ≫ _ = δ F _ _ ≫ _
    rw [← δ_natural_assoc, Category.assoc]

/-- Products of functions under monoidal functors. -/
theorem map_product_comp {F₀ : 𝒞₀ ⥤ 𝒲₀} [F₀.Monoidal] {K : 𝒲₀ ⥤ 𝒲} [K.Monoidal] {B : 𝒞₀ ⥤ 𝒞}
    [B.Monoidal] {F : 𝒞 ⥤ 𝒲} [F.Monoidal] (Θ : F₀ ⋙ K ≅ B ⋙ F) [NatTrans.IsMonoidal Θ.hom]
    {X Y : 𝒞₀} {X' Y' : 𝒞} (x : X' ⟶ B.obj X) (y : Y' ⟶ B.obj Y) (f : F₀.obj X ⟶ 𝟙_ 𝒲₀)
    (g : F₀.obj Y ⟶ 𝟙_ 𝒲₀) :
    F.map ((x ⊗ₘ y) ≫ μ B X Y) ≫ Θ.inv.app (X ⊗ Y) ≫
        K.map (δ F₀ X Y ≫ (f ⊗ₘ g) ≫ (λ_ _).hom) ≫ η K =
      δ F X' Y' ≫ ((F.map x ≫ Θ.inv.app X ≫ K.map f ≫ η K) ⊗ₘ
        (F.map y ≫ Θ.inv.app Y ≫ K.map g ≫ η K)) ≫ (λ_ _).hom := by
  have h₁ : K.map (λ_ (𝟙_ 𝒲₀)).hom ≫ η K = δ K _ _ ≫ (η K ⊗ₘ η K) ≫ (λ_ (𝟙_ 𝒲)).hom := by
    rw [← left_unitality_hom]
    simp [tensorHom_def]
  have h₂ : Θ.inv.app (X ⊗ Y) ≫ K.map (δ F₀ X Y) ≫ δ K _ _ =
      F.map (δ B X Y) ≫ δ F _ _ ≫ (Θ.inv.app X ⊗ₘ Θ.inv.app Y) := by
    have h : μ (B ⋙ F) X Y ≫ Θ.inv.app (X ⊗ Y) = (Θ.inv.app X ⊗ₘ Θ.inv.app Y) ≫ μ (F₀ ⋙ K) X Y :=
      NatTrans.IsMonoidal.tensor X Y
    have h' : Θ.inv.app (X ⊗ Y) ≫ δ (F₀ ⋙ K) X Y =
        δ (B ⋙ F) X Y ≫ (Θ.inv.app X ⊗ₘ Θ.inv.app Y) := by
      rw [← cancel_epi (μ (B ⋙ F) X Y), reassoc_of% h]
      simp
    simpa using h'
  simp only [Functor.map_comp, Category.assoc, h₁]
  rw [← δ_natural_assoc (F := K), reassoc_of% h₂, ← F.map_comp_assoc (μ B X Y),
    Functor.Monoidal.μ_δ, F.map_id, Category.id_comp, ← δ_natural_assoc (F := F)]
  simp only [tensorHom_comp_tensorHom_assoc]

/-- Products of linear functions under monoidal functors. -/
theorem map_functionPower_comp {F₀ : 𝒞₀ ⥤ 𝒲₀} [F₀.Monoidal] {K : 𝒲₀ ⥤ 𝒲} [K.Monoidal]
    {B : 𝒞₀ ⥤ 𝒞} [B.Monoidal] {F : 𝒞 ⥤ 𝒲} [F.Monoidal] (Θ : F₀ ⋙ K ≅ B ⋙ F)
    [NatTrans.IsMonoidal Θ.hom] {X : 𝒞₀} (f : F₀.obj X ⟶ 𝟙_ 𝒲₀) (m : ℕ) :
    F.map (tensorPowIso B X m).hom ≫ Θ.inv.app _ ≫ K.map (functionPower F₀ f m) ≫ η K =
      functionPower F (Θ.inv.app X ≫ K.map f ≫ η K) m := by
  rw [← functionPower_comp, ← app_comp_functionPower Θ.inv]
  exact map_tensorPowIso_comp_functionPower _ m

end Functions

section Transport

variable {𝒟₀ 𝒟 : Type*} [Category* 𝒟₀] [MonoidalCategory 𝒟₀] [Category* 𝒟] [MonoidalCategory 𝒟]
  {𝒞₀ 𝒞 : Type u} [Category.{v} 𝒞₀] [MonoidalCategory 𝒞₀] [SymmetricCategory 𝒞₀] [Category.{v} 𝒞]
  [MonoidalCategory 𝒞] [SymmetricCategory 𝒞] {Ψ₀ : 𝒟₀ ⥤ 𝒞₀} [Ψ₀.Monoidal] {Ψ : 𝒟 ⥤ 𝒞} [Ψ.Monoidal]
  {J₀ : 𝒟₀} {C₀ : 𝒞₀} {ι₀ : Ψ₀.obj J₀ ⟶ C₀} {J : 𝒟} {C : 𝒞} {ι : Ψ.obj J ⟶ C}
  {𝒯₀ 𝒯 : Type u'} [Category.{v'} 𝒯₀] [Preadditive 𝒯₀] [HasZeroObject 𝒯₀] [HasShift 𝒯₀ ℤ]
  [∀ n : ℤ, (shiftFunctor 𝒯₀ n).Additive] [Pretriangulated 𝒯₀] [HasCoproducts.{w} 𝒯₀]
  [Category.{v'} 𝒯] [Preadditive 𝒯] [HasZeroObject 𝒯] [HasShift 𝒯 ℤ]
  [∀ n : ℤ, (shiftFunctor 𝒯 n).Additive] [Pretriangulated 𝒯] [HasCoproducts.{w} 𝒯]
  {Q₀ : 𝒞₀ ⥤ 𝒯₀} {Q : 𝒞 ⥤ 𝒯} {𝒲₀ 𝒲 : Type*} [Category* 𝒲₀] [MonoidalCategory 𝒲₀] [Category* 𝒲]
  [MonoidalCategory 𝒲] {F₀ : 𝒞₀ ⥤ 𝒲₀} [F₀.Monoidal] {F : 𝒞 ⥤ 𝒲} [F.Monoidal] {A₀ : 𝒞₀} {A : 𝒞}
  {T₀ : LabelTelescope.{w} ι₀ Q₀ (Q₀.obj A₀)} {B : 𝒞₀ ⥤ 𝒞} [B.Braided] {P : 𝒯₀ ⥤ 𝒯}
  {q : Q₀ ⋙ P ≅ B ⋙ Q} {Λ : 𝒟₀ ⥤ 𝒟} [Λ.Monoidal] {θ : Ψ₀ ⋙ B ≅ Λ ⋙ Ψ} [NatTrans.IsMonoidal θ.hom]
  {c : B.obj C₀ ≅ C} {a : B.obj A₀ ≅ A}

/-- **The values of the image of a telescope** under monoidal functors. -/
theorem LabelTelescope.HasValues.of_hasImage {β₀ : F₀.obj A₀ ⟶ 𝟙_ 𝒲₀} {l₀ : 𝒟₀}
    {φ₀ : (Ψ₀ ⋙ F₀).obj l₀ ⟶ 𝟙_ 𝒲₀} {γ₀ : F₀.obj C₀ ⟶ 𝟙_ 𝒲₀} (h : T₀.HasValues F₀ β₀ φ₀ γ₀)
    {T : LabelTelescope.{w} ι Q (Q.obj A)} (hT : T₀.HasImage q θ c a T) {K : 𝒲₀ ⥤ 𝒲} [K.Monoidal]
    {Θ : F₀ ⋙ K ≅ B ⋙ F} [NatTrans.IsMonoidal Θ.hom] {β : F.obj A ⟶ 𝟙_ 𝒲}
    (hβ : Θ.hom.app A₀ ≫ F.map a.hom ≫ β = K.map β₀ ≫ η K) {φ : (Ψ ⋙ F).obj (Λ.obj l₀) ⟶ 𝟙_ 𝒲}
    (hφ : Θ.hom.app _ ≫ F.map (θ.hom.app l₀) ≫ φ = K.map φ₀ ≫ η K) {γ : F.obj C ⟶ 𝟙_ 𝒲}
    (hγ : Θ.hom.app C₀ ≫ F.map c.hom ≫ γ = K.map γ₀ ≫ η K) : T.HasValues F β φ γ := by
  obtain ⟨e₀, h⟩ := h
  obtain ⟨e, hT⟩ := hT
  let Ξ : (Ψ₀ ⋙ F₀) ⋙ K ≅ Λ ⋙ Ψ ⋙ F := Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft Ψ₀ Θ ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight θ F ≪≫ Functor.associator _ _ _
  have : NatTrans.IsMonoidal Ξ.hom := by
    dsimp only [Ξ, Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerLeft_hom,
      Functor.isoWhiskerRight_hom]
    infer_instance
  refine ⟨fun m => e m ≪≫ Λ.mapIso (e₀ m) ≪≫ (tensorPowIso Λ l₀ m).symm, fun m n => ?_⟩
  obtain ⟨t₀, ht₀, ht₀'⟩ := h m n
  refine ⟨(((Ψ.map (e m).hom ≫ θ.inv.app _) ⊗ₘ (tensorPowMap c.inv n ≫ (tensorPowIso B C₀ n).hom)) ≫
    μ B _ _) ≫ B.map t₀ ≫ a.hom, ?_, ?_⟩
  · have h₁ : q.inv.app (Ψ₀.obj (T₀.label m) ⊗ tensorPow C₀ n) ≫ P.map (Q₀.map t₀) =
        Q.map (B.map t₀) ≫ q.inv.app A₀ := (q.inv.naturality t₀).symm
    rw [hT, ← ht₀, reassoc_of% h₁, Iso.inv_hom_id_app_assoc]
    simp only [Functor.map_comp, Category.assoc]
  · have h₁ : F.map (B.map t₀) ≫ Θ.inv.app A₀ = Θ.inv.app (Ψ₀.obj (T₀.label m) ⊗ tensorPow C₀ n) ≫
        K.map (F₀.map t₀) := Θ.inv.naturality t₀
    have h₂ : F.map a.hom ≫ β = Θ.inv.app A₀ ≫ K.map β₀ ≫ η K := by
      rw [← hβ, Iso.inv_hom_id_app_assoc]
    have hΞ (X : 𝒟₀) : F.map (θ.inv.app X) ≫ Θ.inv.app (Ψ₀.obj X) = Ξ.inv.app X := by
      simp [Ξ]
    have h₃ : Ξ.inv.app l₀ ≫ K.map φ₀ ≫ η K = φ := by
      rw [← hφ, ← hΞ, Category.assoc, Iso.inv_hom_id_app_assoc, ← F.map_comp_assoc,
        Iso.inv_hom_id_app, F.map_id, Category.id_comp]
    have h₄ : F.map (Ψ.map (e m).hom ≫ θ.inv.app _) ≫ Θ.inv.app _ ≫
        K.map ((Ψ₀ ⋙ F₀).map (e₀ m).hom ≫ functionPower (Ψ₀ ⋙ F₀) φ₀ m) ≫ η K =
          (Ψ ⋙ F).map (e m ≪≫ Λ.mapIso (e₀ m) ≪≫ (tensorPowIso Λ l₀ m).symm).hom ≫
            functionPower (Ψ ⋙ F) φ m := by
      have h₇ := map_functionPower_comp Ξ φ₀ m
      have h₈ : Ξ.inv.app (T₀.label m) ≫ K.map (F₀.map (Ψ₀.map (e₀ m).hom)) =
        F.map (Ψ.map (Λ.map (e₀ m).hom)) ≫ Ξ.inv.app _ := (Ξ.inv.naturality _).symm
      rw [h₃] at h₇
      rw [← h₇, ← Functor.map_comp_assoc, F.map_comp, Category.assoc, reassoc_of% hΞ, K.map_comp,
        Category.assoc, Functor.comp_map, reassoc_of% h₈]
      simp
    have h₅ : F.map (tensorPowMap c.inv n ≫ (tensorPowIso B C₀ n).hom) ≫ Θ.inv.app _ ≫
        K.map (functionPower F₀ γ₀ n) ≫ η K = functionPower F γ n := by
      rw [F.map_comp, Category.assoc, map_functionPower_comp,
        map_tensorPowMap_comp_functionPower, ← hγ, Iso.inv_hom_id_app_assoc, ← F.map_comp_assoc]
      simp
    have h₆ : F.map (B.map t₀ ≫ a.hom) ≫ β = Θ.inv.app (Ψ₀.obj (T₀.label m) ⊗ tensorPow C₀ n) ≫
        K.map (F₀.map t₀ ≫ β₀) ≫ η K := by
      rw [F.map_comp, Category.assoc, h₂, reassoc_of% h₁, K.map_comp, Category.assoc]
    refine (congrArg (· ≫ β) (F.map_comp _ _)).trans ((Category.assoc _ _ _).trans
      ((congrArg _ h₆).trans ?_))
    rw [ht₀']
    refine (map_product_comp Θ _ _ _ _).trans ?_
    rw [h₄, h₅]

end Transport

end SatakeTheory.MainEquivalence
