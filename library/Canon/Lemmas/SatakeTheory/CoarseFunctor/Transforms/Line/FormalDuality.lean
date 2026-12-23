/-
Left adjoints of inverse images that are right adjoints up to a twist.
-/
import Canon.Lemmas.CategoryTheory.UniversalArrowActions
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Left adjoints that are right adjoints up to a twist

Let `S` be the inverse image along a map `X ⟶ Y`, and let `R₁` and `R₂` be those along the
projections of the fibre product `X ×_Y X`.  If a class of `X` pulled back along both projections
has a combination that comes from the diagonal, then the left adjoint of `S` is a right adjoint
of `S` up to a twist.

## Main results

* `CategoryTheory.nonempty_dualAdjunction`
* `CategoryTheory.Functor.IsUniversalArrowTo.exists_dualArrow`: the counit, for one universal arrow.
-/

noncomputable section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal
open Functor.OplaxMonoidal (δ)

namespace CategoryTheory

/-- Arrows to the unit from two copies of an object that is exchanged with itself by a scalar. -/
private theorem whiskerLeft_comp_rightUnitor {𝒟 k : Type*} [Category* 𝒟] [MonoidalCategory 𝒟]
    [BraidedCategory 𝒟] [Field k] [Preadditive 𝒟] [Linear k 𝒟] [MonoidalPreadditive 𝒟]
    [MonoidalLinear k 𝒟] {M : 𝒟} {c : k} (hM : (β_ M M).hom = c • 𝟙 (M ⊗ M)) (N : 𝒟)
    (z : M ⟶ 𝟙_ 𝒟) :
    (M ⊗ N) ◁ z ≫ (ρ_ (M ⊗ N)).hom = c • ((z ▷ N ≫ (λ_ N).hom) ▷ M ≫ (β_ N M).hom) := by
  have h1 (X : 𝒟) : X ◁ z ≫ (ρ_ X).hom = (β_ X M).hom ≫ z ▷ X ≫ (λ_ X).hom := by
    rw [← BraidedCategory.braiding_naturality_right_assoc, braiding_leftUnitor]
  have h2 : M ◁ z ≫ (ρ_ M).hom = c • (z ▷ M ≫ (λ_ M).hom) := by
    rw [h1, hM, Linear.smul_comp, Category.id_comp]
  calc (M ⊗ N) ◁ z ≫ (ρ_ (M ⊗ N)).hom = (α_ M N M).hom ≫ M ◁ (N ◁ z ≫ (ρ_ N).hom) := by
        simp
    _ = (α_ M N M).hom ≫ M ◁ (β_ N M).hom ≫ (α_ M M N).inv ≫ (M ◁ z ≫ (ρ_ M).hom) ▷ N := by
        rw [h1]
        monoidal
    _ = _ := by
      rw [h2]
      simp only [Linear.comp_smul, MonoidalLinear.smul_whiskerRight, comp_whiskerRight,
        leftUnitor_whiskerRight, Category.assoc, associator_naturality_left_assoc,
        Iso.inv_hom_id_assoc, whisker_exchange_assoc, ← leftUnitor_naturality]

/-- Scalar braidings are kept by braided functors. -/
private theorem braiding_map_self {C D k : Type*} [Category* C] [Category* D] [MonoidalCategory C]
    [MonoidalCategory D] [BraidedCategory C] [BraidedCategory D] [Field k] [Preadditive C]
    [Preadditive D] [Linear k C] [Linear k D] (T : C ⥤ D) [T.Braided] [T.Additive] [T.Linear k]
    {X : C} {c : k} (h : (β_ X X).hom = c • 𝟙 (X ⊗ X)) :
    (β_ (T.obj X) (T.obj X)).hom = c • 𝟙 (T.obj X ⊗ T.obj X) := by
  calc (β_ (T.obj X) (T.obj X)).hom = μ T X X ≫ T.map (β_ X X).hom ≫ δ T X X := by simp
    _ = _ := by simp [h, T.map_smul]

section Arrows

variable {𝒳 ℰ 𝒟 : Type*} [Category* 𝒳] [Category* ℰ] [Category* 𝒟]
  [MonoidalCategory ℰ] [MonoidalCategory 𝒟] {S : 𝒳 ⥤ ℰ} {R₁ R₂ : ℰ ⥤ 𝒟} [R₁.Monoidal]
  {E : ∀ X, R₁.obj (S.obj X) ≅ R₂.obj (S.obj X)}
  (hE : ∀ {X Y} (f : X ⟶ Y), R₁.map (S.map f) ≫ (E Y).hom = (E X).hom ≫ R₂.map (S.map f))

variable (E) in
/-- A universal arrow along one projection of a fibre product, and a tensor factor. -/
private def pullArrow {F : ℰ} {V : 𝒳} (η : F ⟶ S.obj V) (K : ℰ) :
    R₂.obj F ⊗ R₁.obj K ⟶ R₁.obj (S.obj V ⊗ K) :=
  (R₂.map η ≫ (E V).inv) ▷ R₁.obj K ≫ μ R₁ (S.obj V) K

include hE in
private theorem pullArrow_map {F : ℰ} {V V' : 𝒳} (η : F ⟶ S.obj V) (g : V ⟶ V') (K : ℰ) :
    pullArrow E η K ≫ R₁.map (S.map g ▷ K) = pullArrow E (η ≫ S.map g) K := by
  have h : R₂.map (S.map g) ≫ (E V').inv = (E V).inv ≫ R₁.map (S.map g) := by
    rw [Iso.comp_inv_eq, Category.assoc, hE, Iso.inv_hom_id_assoc]
  simp only [pullArrow, Category.assoc, ← μ_natural_left, Functor.map_comp, h,
    ← comp_whiskerRight_assoc]

private theorem pullArrow_comp {F F' : ℰ} {V : 𝒳} (f : F' ⟶ F) (η : F ⟶ S.obj V) (K : ℰ) :
    pullArrow E (f ≫ η) K = R₂.map f ▷ R₁.obj K ≫ pullArrow E η K := by
  simp [pullArrow]

include hE in
/-- Arrows that are given by universal arrows are natural. -/
private theorem map_whiskerRight_comp_eq {P : ℰ} {χ : R₂ ⋙ tensorRight (R₁.obj P) ⟶ R₁} {F F' : ℰ}
    {V V' : 𝒳} {η : F ⟶ S.obj V} {η' : F' ⟶ S.obj V'}
    (hη : R₁.IsUniversalArrowTo (pullArrow E η P)) {γ : S.obj V ⊗ P ⟶ F}
    (hγ : pullArrow E η P ≫ R₁.map γ = χ.app F) {γ' : S.obj V' ⊗ P ⟶ F'}
    (hγ' : pullArrow E η' P ≫ R₁.map γ' = χ.app F') {f : F ⟶ F'} {g : V ⟶ V'}
    (h : f ≫ η' = η ≫ S.map g) : S.map g ▷ P ≫ γ' = γ ≫ f := by
  refine (hη F').injective ?_
  have h1 := χ.naturality f
  dsimp at h1 ⊢
  rw [R₁.map_comp, R₁.map_comp, reassoc_of% pullArrow_map hE, reassoc_of% hγ, ← h, pullArrow_comp,
    Category.assoc, hγ', h1]

variable [MonoidalCategory 𝒳] [S.Monoidal] [R₂.Monoidal]
  (hEt : ∀ X Y, μ R₁ (S.obj X) (S.obj Y) ≫ R₁.map (μ S X Y) ≫ (E (X ⊗ Y)).hom =
    ((E X).hom ⊗ₘ (E Y).hom) ≫ μ R₂ (S.obj X) (S.obj Y) ≫ R₂.map (μ S X Y))

include hE hEt in
/-- The arrow of the other projection, followed by an arrow from a value of `S`. -/
private theorem pull_comp_map {A : ℰ} {V₁ V W : 𝒳} (θ : A ⟶ S.obj V₁) {F : ℰ} (η : F ⟶ S.obj V)
    (w : V₁ ⊗ V ⟶ W) :
    ((R₁.map θ ≫ (E V₁).hom) ▷ R₂.obj F ≫ μ R₂ (S.obj V₁) F) ≫
        R₂.map (S.obj V₁ ◁ η ≫ μ S V₁ V ≫ S.map w) =
      R₁.obj A ◁ (R₂.map η ≫ (E V).inv) ≫ μ R₁ A (S.obj V) ≫
        R₁.map ((θ ▷ S.obj V ≫ μ S V₁ V) ≫ S.map w) ≫ (E W).hom := by
  simp only [Functor.map_comp, Category.assoc, hE, ← μ_natural_left_assoc, ← μ_natural_right_assoc,
    reassoc_of% hEt]
  simp only [← Category.assoc]
  congr 3
  simp [tensorHom_def, whisker_exchange_assoc, whisker_exchange]

include hE hEt in
/-- The product with the class, for the other projection. -/
private theorem whiskerLeft_comp_eq [BraidedCategory ℰ] [BraidedCategory 𝒟] (hR₁ : ∀ X Y,
      μ R₁ X Y ≫ R₁.map (β_ X Y).hom = (β_ (R₁.obj X) (R₁.obj Y)).hom ≫ μ R₁ Y X)
    {P : ℰ} {V₁ V : 𝒳} {θ : P ⟶ S.obj V₁} {F : ℰ} {η : F ⟶ S.obj V}
    (hθ : R₂.IsUniversalArrowTo ((R₁.map θ ≫ (E V₁).hom) ▷ R₂.obj F ≫ μ R₂ (S.obj V₁) F))
    {ζ : S.obj V₁ ⟶ 𝟙_ ℰ} {z : R₁.obj P ⟶ 𝟙_ 𝒟}
    (hz : R₁.map θ ≫ (E V₁).hom ≫ R₂.map ζ = z ≫ ε R₂)
    {χ : R₂ ⋙ tensorRight (R₁.obj P) ⟶ R₁}
    (hχ : χ.app (S.obj V) = (E V).inv ▷ R₁.obj P ≫ R₁.obj (S.obj V) ◁ z ≫
      (ρ_ (R₁.obj (S.obj V))).hom)
    {γ : S.obj V ⊗ P ⟶ F} (hγ : pullArrow E η P ≫ R₁.map γ = χ.app F) {w : V₁ ⊗ V ⟶ V}
    (hw : (θ ▷ S.obj V ≫ μ S V₁ V) ≫ S.map w = (β_ P (S.obj V)).hom ≫ γ ≫ η) :
    S.obj V₁ ◁ η ≫ μ S V₁ V ≫ S.map w = S.obj V₁ ◁ η ≫ ζ ▷ S.obj V ≫ (λ_ (S.obj V)).hom := by
  refine (hθ _).injective ?_
  have h1 := χ.naturality η
  dsimp at h1 ⊢
  rw [pullArrow, Category.assoc] at hγ
  have h2 : R₁.obj (S.obj V) ◁ z ≫ (ρ_ (R₁.obj (S.obj V))).hom ≫ (E V).hom =
      (E V).hom ▷ R₁.obj P ≫ R₂.obj (S.obj V) ◁ z ≫ (ρ_ (R₂.obj (S.obj V))).hom := by
    rw [← rightUnitor_naturality, whisker_exchange_assoc]
  have h3 : ((R₁.map θ ≫ (E V₁).hom) ▷ R₂.obj F ≫ μ R₂ (S.obj V₁) F) ≫
      R₂.map (S.obj V₁ ◁ η ≫ ζ ▷ S.obj V ≫ (λ_ (S.obj V)).hom) =
        R₁.obj P ◁ R₂.map η ≫ z ▷ R₂.obj (S.obj V) ≫ (λ_ (R₂.obj (S.obj V))).hom := by
    simp only [Functor.map_comp, Category.assoc, ← μ_natural_right_assoc, ← μ_natural_left_assoc,
      ← whisker_exchange_assoc]
    rw [← comp_whiskerRight_assoc, Category.assoc, hz]
    simp
  rw [h3, pull_comp_map hE hEt, hw]
  simp only [Functor.map_comp, Category.assoc, reassoc_of% hR₁,
    BraidedCategory.braiding_naturality_right_assoc, reassoc_of% hγ, ← reassoc_of% h1, hχ, h2]
  rw [inv_hom_whiskerRight_assoc, ← BraidedCategory.braiding_naturality_right_assoc,
    ← BraidedCategory.braiding_naturality_left_assoc, braiding_rightUnitor]

/-- An arrow from the unit, followed by a universal arrow. -/
private theorem comp_map_leftUnitor {V₁ V W : 𝒳} {F : ℰ} (η : F ⟶ S.obj V) (u : 𝟙_ 𝒳 ⟶ V₁)
    (w : V₁ ⊗ V ⟶ W) : η ≫ S.map ((λ_ V).inv ≫ u ▷ V ≫ w) =
      (λ_ F).inv ≫ (ε S ≫ S.map u) ▷ F ≫ S.obj V₁ ◁ η ≫ μ S V₁ V ≫ S.map w := by
  simp only [Functor.map_comp, Functor.Monoidal.map_leftUnitor_inv, Category.assoc,
    ← μ_natural_left_assoc, ← whisker_exchange_assoc, comp_whiskerRight]
  simp

variable {k : Type*} [Field k] [BraidedCategory ℰ] [BraidedCategory 𝒟]
  [Preadditive ℰ] [Linear k ℰ] [Preadditive 𝒟] [Linear k 𝒟] [MonoidalPreadditive 𝒟]
  [MonoidalLinear k 𝒟] [R₁.Additive] [R₁.Linear k]

include hE hEt in
/-- The arrow of a tensor product, in terms of the class. -/
private theorem pullArrow_comp_map_eq (hR₁ : ∀ X Y,
      μ R₁ X Y ≫ R₁.map (β_ X Y).hom = (β_ (R₁.obj X) (R₁.obj Y)).hom ≫ μ R₁ Y X)
    {L V₁ U : 𝒳} {c a b : k} (hL : (β_ (R₁.obj (S.obj L)) (R₁.obj (S.obj L))).hom = c • 𝟙 _)
    {h : S.obj L ⟶ 𝟙_ ℰ} {θ : S.obj L ⟶ S.obj V₁} {p : V₁ ⟶ 𝟙_ 𝒳} (hp : θ ≫ S.map p = h ≫ ε S)
    {q : V₁ ⟶ L} (hq : θ ≫ S.map q = 𝟙 (S.obj L)) {z₁ z₂ : R₁.obj (S.obj L) ⟶ 𝟙_ 𝒟}
    (hz₁ : R₁.map h = z₁ ≫ ε R₁) (hz₂ : (E L).hom ≫ R₂.map h = z₂ ≫ ε R₂)
    {χ : R₂ ⋙ tensorRight (R₁.obj (S.obj L)) ⟶ R₁}
    (hχ : χ.app (S.obj (L ⊗ U)) = (E (L ⊗ U)).inv ▷ R₁.obj (S.obj L) ≫
      R₁.obj (S.obj (L ⊗ U)) ◁ (a • z₁ + b • z₂) ≫ (ρ_ (R₁.obj (S.obj (L ⊗ U)))).hom) :
    pullArrow E (θ ▷ S.obj U ≫ μ S V₁ U) (S.obj L) ≫ R₁.map
        (a • (S.map (q ▷ U) ▷ S.obj L ≫ S.obj (L ⊗ U) ◁ h ≫ (ρ_ (S.obj (L ⊗ U))).hom ≫ δ S L U) +
          (b * c) • (S.map (p ▷ U ≫ (λ_ U).hom) ▷ S.obj L ≫ (β_ (S.obj U) (S.obj L)).hom)) =
      χ.app (S.obj L ⊗ S.obj U) := by
  have h1 : χ.app (S.obj L ⊗ S.obj U) = R₂.map (μ S L U) ▷ R₁.obj (S.obj L) ≫
      χ.app (S.obj (L ⊗ U)) ≫ R₁.map (δ S L U) := by
    have h2 := χ.naturality (μ S L U)
    dsimp at h2
    rw [reassoc_of% h2, ← R₁.map_comp]
    simp
  have h2 : (θ ▷ S.obj U ≫ μ S V₁ U) ≫ S.map (q ▷ U) = μ S L U := by
    rw [Category.assoc, ← μ_natural_left, ← comp_whiskerRight_assoc, hq]
    simp
  have h3 : (θ ▷ S.obj U ≫ μ S V₁ U) ≫ S.map (p ▷ U ≫ (λ_ U).hom) =
      h ▷ S.obj U ≫ (λ_ (S.obj U)).hom := by
    rw [Category.assoc, S.map_comp, ← μ_natural_left_assoc, ← comp_whiskerRight_assoc, hp]
    simp
  have h4 : pullArrow E (θ ▷ S.obj U ≫ μ S V₁ U) (S.obj L) ≫ R₁.map
      (S.map (q ▷ U) ▷ S.obj L ≫ S.obj (L ⊗ U) ◁ h ≫ (ρ_ (S.obj (L ⊗ U))).hom ≫ δ S L U) =
        R₂.map (μ S L U) ▷ R₁.obj (S.obj L) ≫ (E (L ⊗ U)).inv ▷ R₁.obj (S.obj L) ≫
          R₁.obj (S.obj (L ⊗ U)) ◁ z₁ ≫ (ρ_ (R₁.obj (S.obj (L ⊗ U)))).hom ≫ R₁.map (δ S L U) := by
    rw [R₁.map_comp, reassoc_of% pullArrow_map hE, h2, pullArrow]
    simp only [Functor.map_comp, ← μ_natural_right_assoc, Category.assoc, hz₁]
    simp
  have h5 : c • (pullArrow E (θ ▷ S.obj U ≫ μ S V₁ U) (S.obj L) ≫ R₁.map
      (S.map (p ▷ U ≫ (λ_ U).hom) ▷ S.obj L ≫ (β_ (S.obj U) (S.obj L)).hom)) =
        R₂.map (μ S L U) ▷ R₁.obj (S.obj L) ≫ (E (L ⊗ U)).inv ▷ R₁.obj (S.obj L) ≫
          R₁.obj (S.obj (L ⊗ U)) ◁ z₂ ≫ (ρ_ (R₁.obj (S.obj (L ⊗ U)))).hom ≫ R₁.map (δ S L U) := by
    have h6 : ((E L).hom ⊗ₘ (E U).hom) ≫ μ R₂ (S.obj L) (S.obj U) ≫
        R₂.map (h ▷ S.obj U ≫ (λ_ (S.obj U)).hom) ≫ (E U).inv =
          z₂ ▷ R₁.obj (S.obj U) ≫ (λ_ (R₁.obj (S.obj U))).hom := by
      rw [R₂.map_comp, Category.assoc, ← μ_natural_left_assoc, tensorHom_def', Category.assoc,
        ← comp_whiskerRight_assoc, hz₂]
      rw [comp_whiskerRight, Category.assoc, ← left_unitality_assoc, whisker_exchange_assoc,
        leftUnitor_naturality_assoc, Iso.hom_inv_id, Category.comp_id]
    rw [← cancel_epi ((((E L).hom ⊗ₘ (E U).hom) ≫ μ R₂ (S.obj L) (S.obj U)) ▷ R₁.obj (S.obj L)),
      R₁.map_comp, reassoc_of% pullArrow_map hE, h3, pullArrow, Category.assoc, hR₁,
      Linear.comp_smul, ← comp_whiskerRight_assoc, Category.assoc, h6, ← comp_whiskerRight_assoc,
      Category.assoc, ← hEt, ← Category.assoc, ← Linear.smul_comp,
      ← whiskerLeft_comp_rightUnitor hL]
    simp only [comp_whiskerRight, Category.assoc, Iso.hom_inv_id_assoc,
      ← whisker_exchange_assoc, rightUnitor_naturality_assoc, rightUnitor_naturality,
      Functor.Monoidal.map_μ_δ, Category.comp_id]
  rw [R₁.map_add, R₁.map_smul, R₁.map_smul, Preadditive.comp_add, Linear.comp_smul, h4,
    Linear.comp_smul, mul_smul, h5, h1, hχ, MonoidalPreadditive.whiskerLeft_add,
    MonoidalLinear.whiskerLeft_smul, MonoidalLinear.whiskerLeft_smul]
  simp only [Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp, Linear.comp_smul,
    Category.assoc]

end Arrows

section Main

variable {𝒳 ℰ 𝒟 : Type*} [Category* 𝒳] [Category* ℰ] [Category* 𝒟] [MonoidalCategory 𝒳]
  [MonoidalCategory ℰ] [MonoidalCategory 𝒟] [SymmetricCategory 𝒳] [SymmetricCategory ℰ]
  [SymmetricCategory 𝒟] {S : 𝒳 ⥤ ℰ} {R₁ R₂ : ℰ ⥤ 𝒟} [S.Braided] [R₁.Braided] [R₂.Braided]
  (e : S ⋙ R₁ ≅ S ⋙ R₂) [NatTrans.IsMonoidal e.hom]

variable {k : Type*} [Field k] [Preadditive 𝒳] [Linear k 𝒳] [MonoidalPreadditive 𝒳] [Preadditive ℰ]
  [Linear k ℰ] [MonoidalPreadditive ℰ] [MonoidalLinear k ℰ] [Preadditive 𝒟] [Linear k 𝒟]
  [MonoidalPreadditive 𝒟] [MonoidalLinear k 𝒟] [S.Additive] [S.Linear k] [R₁.Additive]
  [R₁.Linear k] [R₂.Additive] [R₂.Linear k]

/-- **A left adjoint is a right adjoint up to a twist** if there is a class of the diagonal. -/
theorem nonempty_dualAdjunction
    (hS : ∀ {F V} {η : F ⟶ S.obj V}, S.IsUniversalArrowTo η →
      ∀ K, S.IsUniversalArrowTo (η ▷ S.obj K ≫ μ S V K))
    (hR₁ : ∀ {F V} {η : F ⟶ S.obj V}, S.IsUniversalArrowTo η → ∀ K, R₁.IsUniversalArrowTo
      ((R₂.map η ≫ e.inv.app V) ▷ R₁.obj K ≫ μ R₁ (S.obj V) K))
    (hR₂ : ∀ {F V} {η : F ⟶ S.obj V}, S.IsUniversalArrowTo η → ∀ K, R₂.IsUniversalArrowTo
      ((R₁.map η ≫ e.hom.app V) ▷ R₂.obj K ≫ μ R₂ (S.obj V) K))
    {L : 𝒳} {c : k} (hc : c ≠ 0) (hL : (β_ L L).hom = c • 𝟙 (L ⊗ L)) {h : S.obj L ⟶ 𝟙_ ℰ}
    {V₁ : 𝒳} {θ : S.obj L ⟶ S.obj V₁} (hθ : S.IsUniversalArrowTo θ) {p : V₁ ⟶ 𝟙_ 𝒳}
    (hp : θ ≫ S.map p = h ≫ ε S) {q : V₁ ⟶ L} (hq : θ ≫ S.map q = 𝟙 (S.obj L)) {u : 𝟙_ 𝒳 ⟶ V₁}
    (hup : u ≫ p = 𝟙 (𝟙_ 𝒳)) (huq : u ≫ q = 0) {a b : k} (ha : a ≠ 0) (hb : b ≠ 0)
    {z₁ z₂ : R₁.obj (S.obj L) ⟶ 𝟙_ 𝒟} (hz₁ : R₁.map h = z₁ ≫ ε R₁)
    (hz₂ : e.hom.app L ≫ R₂.map h = z₂ ≫ ε R₂)
    (χ : R₂ ⋙ tensorRight (R₁.obj (S.obj L)) ⟶ R₁)
    (hχ : ∀ U, χ.app (S.obj U) = e.inv.app U ▷ R₁.obj (S.obj L) ≫
      R₁.obj (S.obj U) ◁ (a • z₁ + b • z₂) ≫ (ρ_ (R₁.obj (S.obj U))).hom)
    {A : ℰ ⥤ 𝒳} (adj : A ⊣ S) : Nonempty (S ⋙ tensorRight (S.obj L) ⊣ A) := by
  let E (X : 𝒳) : R₁.obj (S.obj X) ≅ R₂.obj (S.obj X) := e.app X
  have hE {X Y : 𝒳} (f : X ⟶ Y) :
      R₁.map (S.map f) ≫ (E Y).hom = (E X).hom ≫ R₂.map (S.map f) := e.hom.naturality f
  have hEt (X Y : 𝒳) : μ R₁ (S.obj X) (S.obj Y) ≫ R₁.map (μ S X Y) ≫ (E (X ⊗ Y)).hom =
      ((E X).hom ⊗ₘ (E Y).hom) ≫ μ R₂ (S.obj X) (S.obj Y) ≫ R₂.map (μ S X Y) := by
    simpa [E] using NatTrans.IsMonoidal.tensor (τ := e.hom) X Y
  have hEu : ε R₁ ≫ R₁.map (ε S) ≫ (E (𝟙_ 𝒳)).hom = ε R₂ ≫ R₂.map (ε S) := by
    simpa [E] using NatTrans.IsMonoidal.unit (τ := e.hom)
  have hβ (X Y : ℰ) := Functor.LaxBraided.braided (F := R₁) X Y
  have hLL := braiding_map_self R₁ (braiding_map_self S hL)
  have key {F : ℰ} {V : 𝒳} {η : F ⟶ S.obj V} (hη : S.IsUniversalArrowTo η)
      {γ : S.obj V ⊗ S.obj L ⟶ F} (hγ : pullArrow E η (S.obj L) ≫ R₁.map γ = χ.app F) (U : 𝒳) :
      Function.Bijective fun v : U ⟶ V => S.map v ▷ S.obj L ≫ γ := by
    refine ⟨fun v v' h1 => ?_, fun f => ?_⟩
    · obtain ⟨w, hw : (θ ▷ S.obj V ≫ μ S V₁ V) ≫ S.map w = (β_ (S.obj L) (S.obj V)).hom ≫ γ ≫ η⟩ :=
        (hS hθ V V).surjective ((β_ (S.obj L) (S.obj V)).hom ≫ γ ≫ η)
      let ζ : S.obj V₁ ⟶ 𝟙_ ℰ := a • (S.map p ≫ Functor.OplaxMonoidal.η S) + b • (S.map q ≫ h)
      have h2 : R₁.map θ ≫ (E V₁).hom ≫ R₂.map ζ = (a • z₁ + b • z₂) ≫ ε R₂ := by
        have h3 : R₁.map θ ≫ (E V₁).hom ≫ R₂.map (S.map p ≫ Functor.OplaxMonoidal.η S) =
            z₁ ≫ ε R₂ := by
          rw [R₂.map_comp, ← reassoc_of% hE, ← R₁.map_comp_assoc, hp, R₁.map_comp_assoc, hz₁,
            Category.assoc, reassoc_of% hEu, Functor.Monoidal.map_ε_η, Category.comp_id]
        have h4 : R₁.map θ ≫ (E V₁).hom ≫ R₂.map (S.map q ≫ h) = z₂ ≫ ε R₂ := by
          rw [R₂.map_comp, ← reassoc_of% hE, ← R₁.map_comp_assoc, hq, R₁.map_id, Category.id_comp,
            ← hz₂]
          rfl
        simp only [ζ, R₂.map_add, R₂.map_smul, Preadditive.comp_add, Linear.comp_smul, h3, h4,
          Preadditive.add_comp, Linear.smul_comp]
      have h3 := whiskerLeft_comp_eq hE hEt hβ (hR₂ hθ F) h2 (hχ V) hγ hw
      have h4 : (λ_ V).inv ≫ u ▷ V ≫ w = a • 𝟙 V := by
        refine (hη V).injective ?_
        have h5 : (ε S ≫ S.map u) ≫ ζ = a • 𝟙 (𝟙_ ℰ) := by
          simp only [ζ, Preadditive.comp_add, Linear.comp_smul, Category.assoc, ← S.map_comp_assoc,
            hup, huq]
          simp
        rw [comp_map_leftUnitor, h3, ← whisker_exchange_assoc, ← comp_whiskerRight_assoc, h5]
        simp
      have h5 (v : U ⟶ V) : (θ ▷ S.obj U ≫ μ S V₁ U) ≫ S.map (V₁ ◁ v ≫ w) =
          (β_ (S.obj L) (S.obj U)).hom ≫ (S.map v ▷ S.obj L ≫ γ) ≫ η := by
        simp only [Category.assoc] at hw ⊢
        rw [← BraidedCategory.braiding_naturality_right_assoc, ← hw, S.map_comp,
          ← μ_natural_right_assoc, ← whisker_exchange_assoc]
      have h6 : V₁ ◁ v ≫ w = V₁ ◁ v' ≫ w := (hS hθ U V).injective
        ((h5 v).trans ((congrArg (fun x => (β_ (S.obj L) (S.obj U)).hom ≫ x ≫ η) h1).trans
          (h5 v').symm))
      have h7 (v : U ⟶ V) : (λ_ U).inv ≫ u ▷ U ≫ V₁ ◁ v ≫ w = a • v := by
        rw [← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc, h4, Linear.comp_smul,
          Category.comp_id]
      exact (isUnit_iff_ne_zero.2 ha).smul_left_cancel.1 ((h7 v).symm.trans
        ((congrArg (fun x => (λ_ U).inv ≫ u ▷ U ≫ x) h6).trans (h7 v')))
    · obtain ⟨w, hw : (θ ▷ S.obj U ≫ μ S V₁ U) ≫ S.map w = (β_ (S.obj L) (S.obj U)).hom ≫ f ≫ η⟩ :=
        (hS hθ U V).surjective ((β_ (S.obj L) (S.obj U)).hom ≫ f ≫ η)
      have h1 := pullArrow_comp_map_eq hE hEt hβ hLL hp hq hz₁ hz₂ (hχ (L ⊗ U))
      have h2 := map_whiskerRight_comp_eq hE (hR₁ (hS hθ U) (S.obj L)) h1 hγ
        (f := (β_ (S.obj L) (S.obj U)).hom ≫ f) (g := w) (by rw [Category.assoc, hw])
      refine ⟨(b * c)⁻¹ • ((λ_ U).inv ≫ u ▷ U ≫ w), ?_⟩
      have h3 : S.map ((λ_ U).inv ≫ u ▷ U) ▷ S.obj L ≫ S.map (q ▷ U) ▷ S.obj L = 0 := by
        rw [← comp_whiskerRight, ← S.map_comp, Category.assoc, ← comp_whiskerRight, huq]
        simp
      have h4 : S.map ((λ_ U).inv ≫ u ▷ U) ▷ S.obj L ≫ S.map (p ▷ U ≫ (λ_ U).hom) ▷ S.obj L =
          𝟙 (S.obj U ⊗ S.obj L) := by
        rw [← comp_whiskerRight, ← S.map_comp, Category.assoc, ← comp_whiskerRight_assoc, hup]
        simp
      have h5 : S.map ((λ_ U).inv ≫ u ▷ U ≫ w) ▷ S.obj L ≫ γ = (b * c) • f := by
        rw [← Category.assoc, S.map_comp, comp_whiskerRight, Category.assoc, h2]
        simp only [Preadditive.comp_add, Preadditive.add_comp, Linear.comp_smul, Linear.smul_comp,
          Category.assoc, reassoc_of% h3, reassoc_of% h4, SymmetricCategory.symmetry_assoc,
          Limits.zero_comp, smul_zero, zero_add]
      beta_reduce
      rw [S.map_smul, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, h5, smul_smul,
        inv_mul_cancel₀ (mul_ne_zero hb hc), one_smul]
  have hA := adj.isUniversalArrowTo_unit
  choose γ hγ using fun F => (hR₁ (hA F) (S.obj L) F).surjective (χ.app F)
  exact ⟨.mkOfHomEquiv {
    homEquiv U F := (Equiv.ofBijective _ (key (hA F) (hγ F) U)).symm
    homEquiv_naturality_left_symm f g := by simp
    homEquiv_naturality_right {U F F'} f g := by
      have h1 := map_whiskerRight_comp_eq hE (hR₁ (hA F) (S.obj L)) (hγ F) (hγ F')
        (adj.unit.naturality g)
      have h2 := (Equiv.ofBijective _ (key (hA F) (hγ F) U)).apply_symm_apply f
      refine (Equiv.symm_apply_eq _).2 ?_
      simp only [Equiv.ofBijective_apply] at h2 ⊢
      rw [S.map_comp, comp_whiskerRight, Category.assoc, h1, reassoc_of% h2]
      rfl }⟩

end Main

/-- The counit of a left adjoint that has a left adjoint itself, for one universal arrow. -/
theorem Functor.IsUniversalArrowTo.exists_dualArrow {𝒳 ℰ : Type*} [Category* 𝒳] [Category* ℰ]
    {S T : 𝒳 ⥤ ℰ} {A : ℰ ⥤ 𝒳} (a : A ⊣ S) (b : T ⊣ A) {F : ℰ} {V : 𝒳} {ξ : F ⟶ S.obj V}
    (hξ : S.IsUniversalArrowTo ξ) :
    ∃ γ : T.obj V ⟶ F, (∀ U, Function.Bijective fun v : U ⟶ V => T.map v ≫ γ) ∧
      ∀ (f : F ⟶ F) (g : V ⟶ V), f ≫ ξ = ξ ≫ S.map g → T.map g ≫ γ = γ ≫ f := by
  obtain ⟨e, he⟩ := hξ.exists_iso (a.isUniversalArrowTo_unit F)
  refine ⟨T.map e.hom ≫ b.counit.app F, fun U => ?_, fun f g h => ?_⟩
  · have h : (fun v : U ⟶ V => T.map v ≫ T.map e.hom ≫ b.counit.app F) =
        (b.homEquiv _ _).symm ∘ e.homToEquiv := by
      ext v
      simp [Adjunction.homEquiv_counit]
    exact h ▸ ((b.homEquiv _ _).symm.bijective.comp e.homToEquiv.bijective)
  · have h1 : g ≫ e.hom = e.hom ≫ A.map f := by
      refine (hξ _).injective ?_
      have h2 := a.unit.naturality f
      dsimp at h2 ⊢
      rw [S.map_comp, ← reassoc_of% h, he, h2, S.map_comp, reassoc_of% he]
    rw [← T.map_comp_assoc, h1, T.map_comp_assoc, Category.assoc]
    exact congrArg (_ ≫ ·) (b.counit.naturality f)

end CategoryTheory

end
