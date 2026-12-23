/-
Composites of central algebras are unique up to monoidal equivalence compatible with the
central structures.
-/
import Canon.Lemmas.PrTensor.CompositeCentral

/-!
# Uniqueness of composites of central algebras

* `PrTensor.CentralAlg.Composite.exists_monoidal_equivalence`: two composites `E`, `E'` of
  `C` and `D` differ by a cocontinuous linear monoidal equivalence `F : E → E'` that carries
  `c ⊠ d` to `c ⊠ d` and the central structure of `E` to that of `E'`.
-/

universe u

namespace PrTensor

open CategoryTheory MonoidalCategory

open Functor.LaxMonoidal Functor.OplaxMonoidal

open scoped CategoryTheory.Prod MonoidalLeftAction MonoidalRightAction

namespace Transport

section Image

variable {P E E' : Type*} [Category P] [Category E] [Category E']

/-- The component of an isomorphism `U ⋙ F ≅ U'`. -/
private def compApp {U : P ⥤ E} {U' : P ⥤ E'} {F : E ⥤ E'} (θ : U ⋙ F ≅ U') (X : P) :
    F.obj (U.obj X) ≅ U'.obj X :=
  θ.app X

private theorem compApp_naturality {U : P ⥤ E} {U' : P ⥤ E'} {F : E ⥤ E'} (θ : U ⋙ F ≅ U')
    {X Y : P} (f : X ⟶ Y) :
    F.map (U.map f) ≫ (compApp θ Y).hom = (compApp θ X).hom ≫ U'.map f :=
  θ.hom.naturality f

variable [MonoidalCategory P] [MonoidalCategory E] [MonoidalCategory E']
  (U : P ⥤ E) (U' : P ⥤ E') (F : E ⥤ E') (θ : U ⋙ F ≅ U') [U.Monoidal] [U'.Monoidal]

/-- The comparison of tensor products at the image of `U`. -/
private noncomputable def imageTensorIso (X Y : P) :
    F.obj (U.obj X) ⊗ F.obj (U.obj Y) ≅ F.obj (U.obj X ⊗ U.obj Y) :=
  (whiskerRightIso (compApp θ X) (F.obj (U.obj Y)) ≪≫
    whiskerLeftIso (U'.obj X) (compApp θ Y) ≪≫ Functor.Monoidal.μIso U' X Y) ≪≫
    (F.mapIso (Functor.Monoidal.μIso U X Y) ≪≫ compApp θ (X ⊗ Y)).symm

private theorem imageTensorIso_comp (X Y : P) :
    (imageTensorIso U U' F θ X Y).hom ≫ F.map (μ U X Y) ≫ (compApp θ (X ⊗ Y)).hom =
      (compApp θ X).hom ▷ F.obj (U.obj Y) ≫ U'.obj X ◁ (compApp θ Y).hom ≫ μ U' X Y := by
  have h : (imageTensorIso U U' F θ X Y).hom =
      ((compApp θ X).hom ▷ F.obj (U.obj Y) ≫ U'.obj X ◁ (compApp θ Y).hom ≫ μ U' X Y) ≫
        (F.mapIso (Functor.Monoidal.μIso U X Y) ≪≫ compApp θ (X ⊗ Y)).inv := rfl
  have h' := (Iso.eq_comp_inv _).1 h
  exact h'

private theorem imageTensorIso_hom_comp (X Y : P) :
    (imageTensorIso U U' F θ X Y).hom ≫ F.map (μ U X Y) ≫ θ.hom.app (X ⊗ Y) =
      (θ.hom.app X ⊗ₘ θ.hom.app Y) ≫ μ U' X Y := by
  have h : ((compApp θ X).hom ⊗ₘ (compApp θ Y).hom) ≫ μ U' X Y =
      (compApp θ X).hom ▷ F.obj (U.obj Y) ≫ U'.obj X ◁ (compApp θ Y).hom ≫ μ U' X Y := by
    rw [MonoidalCategory.tensorHom_def, Category.assoc]
  exact (imageTensorIso_comp U U' F θ X Y).trans h.symm

private theorem imageTensorIso_naturality_fst {X X' : P} (Y : P) {f : U.obj X ⟶ U.obj X'}
    {f' : U'.obj X ⟶ U'.obj X'} {w : U.obj (X ⊗ Y) ⟶ U.obj (X' ⊗ Y)}
    {w' : U'.obj (X ⊗ Y) ⟶ U'.obj (X' ⊗ Y)}
    (h : F.map f ≫ θ.hom.app X' = θ.hom.app X ≫ f')
    (hw : f ▷ U.obj Y ≫ μ U X' Y = μ U X Y ≫ w)
    (hw' : f' ▷ U'.obj Y ≫ μ U' X' Y = μ U' X Y ≫ w')
    (hθ : F.map w ≫ θ.hom.app (X' ⊗ Y) = θ.hom.app (X ⊗ Y) ≫ w') :
    F.map f ▷ F.obj (U.obj Y) ≫ (imageTensorIso U U' F θ X' Y).hom =
      (imageTensorIso U U' F θ X Y).hom ≫ F.map (f ▷ U.obj Y) := by
  have h₁ : F.map f ≫ (compApp θ X').hom = (compApp θ X).hom ≫ f' := h
  have h₂ : F.map w ≫ (compApp θ (X' ⊗ Y)).hom = (compApp θ (X ⊗ Y)).hom ≫ w' := hθ
  have k := imageTensorIso_comp U U' F θ X Y
  refine (cancel_mono
    (F.mapIso (Functor.Monoidal.μIso U X' Y) ≪≫ compApp θ (X' ⊗ Y)).hom).1 ?_
  change _ ≫ F.map (μ U X' Y) ≫ (compApp θ (X' ⊗ Y)).hom =
    _ ≫ F.map (μ U X' Y) ≫ (compApp θ (X' ⊗ Y)).hom
  simp only [Category.assoc]
  rw [imageTensorIso_comp U U' F θ X' Y, ← F.map_comp_assoc, hw, F.map_comp_assoc, h₂,
    reassoc_of% k, ← hw', ← comp_whiskerRight_assoc, h₁, comp_whiskerRight_assoc,
    whisker_exchange_assoc]

private theorem imageTensorIso_naturality_snd (X : P) {Y Y' : P} {f : U.obj Y ⟶ U.obj Y'}
    {f' : U'.obj Y ⟶ U'.obj Y'} {w : U.obj (X ⊗ Y) ⟶ U.obj (X ⊗ Y')}
    {w' : U'.obj (X ⊗ Y) ⟶ U'.obj (X ⊗ Y')}
    (h : F.map f ≫ θ.hom.app Y' = θ.hom.app Y ≫ f')
    (hw : U.obj X ◁ f ≫ μ U X Y' = μ U X Y ≫ w)
    (hw' : U'.obj X ◁ f' ≫ μ U' X Y' = μ U' X Y ≫ w')
    (hθ : F.map w ≫ θ.hom.app (X ⊗ Y') = θ.hom.app (X ⊗ Y) ≫ w') :
    F.obj (U.obj X) ◁ F.map f ≫ (imageTensorIso U U' F θ X Y').hom =
      (imageTensorIso U U' F θ X Y).hom ≫ F.map (U.obj X ◁ f) := by
  have h₁ : F.map f ≫ (compApp θ Y').hom = (compApp θ Y).hom ≫ f' := h
  have h₂ : F.map w ≫ (compApp θ (X ⊗ Y')).hom = (compApp θ (X ⊗ Y)).hom ≫ w' := hθ
  have h₃ : U'.obj X ◁ F.map f ≫ U'.obj X ◁ (compApp θ Y').hom =
      U'.obj X ◁ (compApp θ Y).hom ≫ U'.obj X ◁ f' := by
    rw [← MonoidalCategory.whiskerLeft_comp, h₁, MonoidalCategory.whiskerLeft_comp]
  have k := imageTensorIso_comp U U' F θ X Y
  refine (cancel_mono
    (F.mapIso (Functor.Monoidal.μIso U X Y') ≪≫ compApp θ (X ⊗ Y')).hom).1 ?_
  change _ ≫ F.map (μ U X Y') ≫ (compApp θ (X ⊗ Y')).hom =
    _ ≫ F.map (μ U X Y') ≫ (compApp θ (X ⊗ Y')).hom
  simp only [Category.assoc]
  rw [imageTensorIso_comp U U' F θ X Y', ← F.map_comp_assoc, hw, F.map_comp_assoc, h₂,
    reassoc_of% k, ← hw', whisker_exchange_assoc, reassoc_of% h₃]

private theorem associativity_image (m : ∀ x y, F.obj x ⊗ F.obj y ≅ F.obj (x ⊗ y))
    (hm : ∀ X Y, (m (U.obj X) (U.obj Y)).hom = (imageTensorIso U U' F θ X Y).hom) (X Y Z : P)
    (n₁ : F.map (μ U X Y) ▷ F.obj (U.obj Z) ≫ (m (U.obj (X ⊗ Y)) (U.obj Z)).hom =
      (m (U.obj X ⊗ U.obj Y) (U.obj Z)).hom ≫ F.map (μ U X Y ▷ U.obj Z))
    (n₂ : F.obj (U.obj X) ◁ F.map (μ U Y Z) ≫ (m (U.obj X) (U.obj (Y ⊗ Z))).hom =
      (m (U.obj X) (U.obj Y ⊗ U.obj Z)).hom ≫ F.map (U.obj X ◁ μ U Y Z)) :
    (m (U.obj X) (U.obj Y)).hom ▷ F.obj (U.obj Z) ≫ (m (U.obj X ⊗ U.obj Y) (U.obj Z)).hom ≫
        F.map (α_ (U.obj X) (U.obj Y) (U.obj Z)).hom =
      (α_ (F.obj (U.obj X)) (F.obj (U.obj Y)) (F.obj (U.obj Z))).hom ≫
        F.obj (U.obj X) ◁ (m (U.obj Y) (U.obj Z)).hom ≫
          (m (U.obj X) (U.obj Y ⊗ U.obj Z)).hom := by
  have k : ∀ X Y, (m (U.obj X) (U.obj Y)).hom ≫ F.map (μ U X Y) ≫ (compApp θ (X ⊗ Y)).hom =
      (compApp θ X).hom ▷ F.obj (U.obj Y) ≫ U'.obj X ◁ (compApp θ Y).hom ≫ μ U' X Y :=
    fun X Y => by
      rw [hm]
      exact imageTensorIso_comp U U' F θ X Y
  have hα : μ U X Y ▷ U.obj Z ≫ μ U (X ⊗ Y) Z ≫ U.map (α_ X Y Z).hom =
      (α_ (U.obj X) (U.obj Y) (U.obj Z)).hom ≫ U.obj X ◁ μ U Y Z ≫ μ U X (Y ⊗ Z) := by
    apply Functor.LaxMonoidal.associativity
  have hα' : μ U' X Y ▷ U'.obj Z ≫ μ U' (X ⊗ Y) Z ≫ U'.map (α_ X Y Z).hom =
      (α_ (U'.obj X) (U'.obj Y) (U'.obj Z)).hom ≫ U'.obj X ◁ μ U' Y Z ≫ μ U' X (Y ⊗ Z) := by
    apply Functor.LaxMonoidal.associativity
  have hF : F.map (α_ (U.obj X) (U.obj Y) (U.obj Z)).hom ≫ F.map (U.obj X ◁ μ U Y Z) ≫
      F.map (μ U X (Y ⊗ Z)) = F.map (μ U X Y ▷ U.obj Z) ≫ F.map (μ U (X ⊗ Y) Z) ≫
        F.map (U.map (α_ X Y Z).hom) := by
    simp only [← F.map_comp]
    rw [hα]
  have k₁ := k (X ⊗ Y) Z
  have k₂ := k X (Y ⊗ Z)
  have k₃ : (m (U.obj X) (U.obj Y)).hom ▷ F.obj (U.obj Z) ≫
      F.map (μ U X Y) ▷ F.obj (U.obj Z) ≫ (compApp θ (X ⊗ Y)).hom ▷ F.obj (U.obj Z) =
        ((compApp θ X).hom ▷ F.obj (U.obj Y)) ▷ F.obj (U.obj Z) ≫
          (U'.obj X ◁ (compApp θ Y).hom) ▷ F.obj (U.obj Z) ≫ μ U' X Y ▷ F.obj (U.obj Z) := by
    simp only [← comp_whiskerRight]
    rw [k X Y]
  have k₄ : U'.obj X ◁ (m (U.obj Y) (U.obj Z)).hom ≫ U'.obj X ◁ F.map (μ U Y Z) ≫
      U'.obj X ◁ (compApp θ (Y ⊗ Z)).hom =
        U'.obj X ◁ ((compApp θ Y).hom ▷ F.obj (U.obj Z)) ≫
          U'.obj X ◁ (U'.obj Y ◁ (compApp θ Z).hom) ≫ U'.obj X ◁ μ U' Y Z := by
    simp only [← MonoidalCategory.whiskerLeft_comp]
    rw [k Y Z]
  refine (cancel_mono (F.mapIso (whiskerLeftIso (U.obj X) (Functor.Monoidal.μIso U Y Z)) ≪≫
    F.mapIso (Functor.Monoidal.μIso U X (Y ⊗ Z)) ≪≫ compApp θ (X ⊗ Y ⊗ Z)).hom).1 ?_
  change _ ≫ F.map (U.obj X ◁ μ U Y Z) ≫ F.map (μ U X (Y ⊗ Z)) ≫
      (compApp θ (X ⊗ Y ⊗ Z)).hom =
    _ ≫ F.map (U.obj X ◁ μ U Y Z) ≫ F.map (μ U X (Y ⊗ Z)) ≫ (compApp θ (X ⊗ Y ⊗ Z)).hom
  simp only [Category.assoc]
  rw [reassoc_of% hF, ← reassoc_of% n₁, compApp_naturality θ (α_ X Y Z).hom, reassoc_of% k₁,
    reassoc_of% k₃, ← whisker_exchange_assoc, hα', associator_naturality_right_assoc,
    associator_naturality_middle_assoc, associator_naturality_left_assoc]
  rw [← reassoc_of% n₂, k₂, whisker_exchange_assoc, whisker_exchange_assoc, reassoc_of% k₄]

/-- The comparison of units. -/
private noncomputable def unitComparison : 𝟙_ E' ≅ F.obj (𝟙_ E) :=
  Functor.Monoidal.εIso U' ≪≫
    (F.mapIso (Functor.Monoidal.εIso U) ≪≫ compApp θ (𝟙_ P)).symm

private theorem unitComparison_hom :
    (unitComparison U U' F θ).hom = ε U' ≫ θ.inv.app (𝟙_ P) ≫ F.map (η U) :=
  rfl

private theorem unitComparison_comp :
    (unitComparison U U' F θ).hom ≫ F.map (ε U) ≫ (compApp θ (𝟙_ P)).hom = ε U' := by
  have h : (unitComparison U U' F θ).hom =
      ε U' ≫ (F.mapIso (Functor.Monoidal.εIso U) ≪≫ compApp θ (𝟙_ P)).inv := rfl
  have h' := (Iso.eq_comp_inv _).1 h
  exact h'

private theorem left_unitality_image (m : ∀ x y, F.obj x ⊗ F.obj y ≅ F.obj (x ⊗ y))
    (hm : ∀ X Y, (m (U.obj X) (U.obj Y)).hom = (imageTensorIso U U' F θ X Y).hom) (X : P)
    (n : F.map (ε U) ▷ F.obj (U.obj X) ≫ (m (U.obj (𝟙_ P)) (U.obj X)).hom =
      (m (𝟙_ E) (U.obj X)).hom ≫ F.map (ε U ▷ U.obj X)) :
    (λ_ (F.obj (U.obj X))).hom = (unitComparison U U' F θ).hom ▷ F.obj (U.obj X) ≫
      (m (𝟙_ E) (U.obj X)).hom ≫ F.map (λ_ (U.obj X)).hom := by
  have k : (m (U.obj (𝟙_ P)) (U.obj X)).hom ≫ F.map (μ U (𝟙_ P) X) ≫
      (compApp θ (𝟙_ P ⊗ X)).hom = (compApp θ (𝟙_ P)).hom ▷ F.obj (U.obj X) ≫
        U'.obj (𝟙_ P) ◁ (compApp θ X).hom ≫ μ U' (𝟙_ P) X := by
    rw [hm]
    exact imageTensorIso_comp U U' F θ (𝟙_ P) X
  have hu : (λ_ (U.obj X)).hom = ε U ▷ U.obj X ≫ μ U (𝟙_ P) X ≫ U.map (λ_ X).hom := by
    apply Functor.LaxMonoidal.left_unitality
  have hu' : (λ_ (U'.obj X)).hom = ε U' ▷ U'.obj X ≫ μ U' (𝟙_ P) X ≫ U'.map (λ_ X).hom := by
    apply Functor.LaxMonoidal.left_unitality
  have hF : F.map (λ_ (U.obj X)).hom = F.map (ε U ▷ U.obj X) ≫ F.map (μ U (𝟙_ P) X) ≫
      F.map (U.map (λ_ X).hom) := by
    rw [hu, F.map_comp, F.map_comp]
  have he : (unitComparison U U' F θ).hom ▷ F.obj (U.obj X) ≫
      F.map (ε U) ▷ F.obj (U.obj X) ≫ (compApp θ (𝟙_ P)).hom ▷ F.obj (U.obj X) =
        ε U' ▷ F.obj (U.obj X) := by
    simp only [← comp_whiskerRight]
    rw [unitComparison_comp U U' F θ]
  rw [← cancel_mono (compApp θ X).hom, hF]
  simp only [Category.assoc]
  rw [← reassoc_of% n, compApp_naturality θ (λ_ X).hom, reassoc_of% k, reassoc_of% he,
    ← whisker_exchange_assoc, ← hu', leftUnitor_naturality]

private theorem right_unitality_image (m : ∀ x y, F.obj x ⊗ F.obj y ≅ F.obj (x ⊗ y))
    (hm : ∀ X Y, (m (U.obj X) (U.obj Y)).hom = (imageTensorIso U U' F θ X Y).hom) (X : P)
    (n : F.obj (U.obj X) ◁ F.map (ε U) ≫ (m (U.obj X) (U.obj (𝟙_ P))).hom =
      (m (U.obj X) (𝟙_ E)).hom ≫ F.map (U.obj X ◁ ε U)) :
    (ρ_ (F.obj (U.obj X))).hom = F.obj (U.obj X) ◁ (unitComparison U U' F θ).hom ≫
      (m (U.obj X) (𝟙_ E)).hom ≫ F.map (ρ_ (U.obj X)).hom := by
  have k : (m (U.obj X) (U.obj (𝟙_ P))).hom ≫ F.map (μ U X (𝟙_ P)) ≫
      (compApp θ (X ⊗ 𝟙_ P)).hom = (compApp θ X).hom ▷ F.obj (U.obj (𝟙_ P)) ≫
        U'.obj X ◁ (compApp θ (𝟙_ P)).hom ≫ μ U' X (𝟙_ P) := by
    rw [hm]
    exact imageTensorIso_comp U U' F θ X (𝟙_ P)
  have hu : (ρ_ (U.obj X)).hom = U.obj X ◁ ε U ≫ μ U X (𝟙_ P) ≫ U.map (ρ_ X).hom := by
    apply Functor.LaxMonoidal.right_unitality
  have hu' : (ρ_ (U'.obj X)).hom = U'.obj X ◁ ε U' ≫ μ U' X (𝟙_ P) ≫ U'.map (ρ_ X).hom := by
    apply Functor.LaxMonoidal.right_unitality
  have hF : F.map (ρ_ (U.obj X)).hom = F.map (U.obj X ◁ ε U) ≫ F.map (μ U X (𝟙_ P)) ≫
      F.map (U.map (ρ_ X).hom) := by
    rw [hu, F.map_comp, F.map_comp]
  have he : U'.obj X ◁ (unitComparison U U' F θ).hom ≫ U'.obj X ◁ F.map (ε U) ≫
      U'.obj X ◁ (compApp θ (𝟙_ P)).hom = U'.obj X ◁ ε U' := by
    simp only [← MonoidalCategory.whiskerLeft_comp]
    rw [unitComparison_comp U U' F θ]
  rw [← cancel_mono (compApp θ X).hom, hF]
  simp only [Category.assoc]
  rw [← reassoc_of% n, compApp_naturality θ (ρ_ X).hom, reassoc_of% k, whisker_exchange_assoc,
    whisker_exchange_assoc, reassoc_of% he, ← hu', rightUnitor_naturality]

private theorem halfBraiding_image [F.Monoidal]
    (hμ : ∀ X Y, μ F (U.obj X) (U.obj Y) = (imageTensorIso U U' F θ X Y).hom)
    {W : P} (b : HalfBraiding W) (X : P) {z : E} (h : HalfBraiding z) (c : U.obj W ⟶ z)
    {z' : E'} (h' : HalfBraiding z') (c' : U'.obj W ⟶ z') (e : F.obj z ⟶ z')
    (hb : c ▷ U.obj X ≫ (h.β (U.obj X)).hom =
      (μ U W X ≫ U.map (b.β X).hom ≫ δ U X W) ≫ U.obj X ◁ c)
    (hb' : c' ▷ U'.obj X ≫ (h'.β (U'.obj X)).hom =
      (μ U' W X ≫ U'.map (b.β X).hom ≫ δ U' X W) ≫ U'.obj X ◁ c')
    (he : F.map c ≫ e = θ.hom.app W ≫ c') :
    F.map c ▷ F.obj (U.obj X) ≫ e ▷ F.obj (U.obj X) ≫ (h'.β (F.obj (U.obj X))).hom =
      F.map c ▷ F.obj (U.obj X) ≫ μ F z (U.obj X) ≫ F.map (h.β (U.obj X)).hom ≫
        δ F (U.obj X) z ≫ F.obj (U.obj X) ◁ e := by
  have he' : F.map c ≫ e = (compApp θ W).hom ≫ c' := he
  simp only [Category.assoc] at hb hb'
  have k : ∀ X Y, μ F (U.obj X) (U.obj Y) ≫ F.map (μ U X Y) ≫ (compApp θ (X ⊗ Y)).hom =
      (compApp θ X).hom ▷ F.obj (U.obj Y) ≫ U'.obj X ◁ (compApp θ Y).hom ≫ μ U' X Y :=
    fun X Y => by
      rw [hμ]
      exact imageTensorIso_comp U U' F θ X Y
  have k₁ := k X W
  have k₂ := k W X
  have d₀ : μ U' X W ≫ δ U' X W = 𝟙 _ := (Functor.Monoidal.μIso U' X W).hom_inv_id
  have d₁ : δ F (U.obj X) (U.obj W) ≫ μ F (U.obj X) (U.obj W) = 𝟙 _ :=
    (Functor.Monoidal.μIso F (U.obj X) (U.obj W)).inv_hom_id
  have d₂ : F.map (δ U X W) ≫ F.map (μ U X W) = 𝟙 _ :=
    (F.mapIso (Functor.Monoidal.μIso U X W)).inv_hom_id
  have k₃ : (compApp θ X).hom ▷ F.obj (U.obj W) ≫ U'.obj X ◁ (compApp θ W).hom =
      μ F (U.obj X) (U.obj W) ≫ F.map (μ U X W) ≫ (compApp θ (X ⊗ W)).hom ≫ δ U' X W := by
    rw [reassoc_of% k₁, d₀, Category.comp_id]
  have kd : F.map (δ U X W) ≫ δ F (U.obj X) (U.obj W) ≫
      (compApp θ X).hom ▷ F.obj (U.obj W) ≫ U'.obj X ◁ (compApp θ W).hom =
        (compApp θ (X ⊗ W)).hom ≫ δ U' X W := by
    rw [k₃, reassoc_of% d₁, reassoc_of% d₂]
  have jn := compApp_naturality θ (b.β X).hom
  have hL : (F.map c ▷ F.obj (U.obj X) ≫ e ▷ F.obj (U.obj X) ≫
      (h'.β (F.obj (U.obj X))).hom) ≫ (compApp θ X).hom ▷ z' =
        (compApp θ W).hom ▷ F.obj (U.obj X) ≫ U'.obj W ◁ (compApp θ X).hom ≫ μ U' W X ≫
          U'.map (b.β X).hom ≫ δ U' X W ≫ U'.obj X ◁ c' := by
    simp only [Category.assoc]
    rw [← HalfBraiding.naturality, ← comp_whiskerRight_assoc, he', comp_whiskerRight_assoc,
      ← whisker_exchange_assoc, hb']
  have hR : (F.map c ▷ F.obj (U.obj X) ≫ μ F z (U.obj X) ≫ F.map (h.β (U.obj X)).hom ≫
      δ F (U.obj X) z ≫ F.obj (U.obj X) ◁ e) ≫ (compApp θ X).hom ▷ z' =
        (compApp θ W).hom ▷ F.obj (U.obj X) ≫ U'.obj W ◁ (compApp θ X).hom ≫ μ U' W X ≫
          U'.map (b.β X).hom ≫ δ U' X W ≫ U'.obj X ◁ c' := by
    simp only [Category.assoc]
    rw [μ_natural_left_assoc, ← F.map_comp_assoc, hb]
    simp only [F.map_comp, Category.assoc]
    rw [← δ_natural_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, he',
      MonoidalCategory.whiskerLeft_comp_assoc, whisker_exchange, whisker_exchange_assoc,
      reassoc_of% kd, reassoc_of% jn, reassoc_of% k₂]
  exact (cancel_mono ((compApp θ X).hom ▷ z')).1 (hL.trans hR.symm)

end Image

end Transport

namespace CentralAlg

attribute [local instance] endofunctorMonoidalCategory sectLMonoidal sectRMonoidal
attribute [local instance] CentralAlg.leftAction CentralAlg.rightAction

attribute [local instance] CentralAlg.Composite.monoidal

variable {k : Type u} [Field k] {A₁ A₂ A₃ : BrTensCat k} {C : CentralAlg A₁ A₂}
  {D : CentralAlg A₂ A₃} {E E' : CentralAlg A₁ A₃}

namespace Composite

/-- The tensor product of a composite carries the balancing in the first pair to a word. -/
theorem balancing_whiskerRight (cC : Composite C D E) (a : A₂.carrier) (c : C.carrier)
    (d : D.carrier) (Y : C.carrier × D.carrier) :
    balancingHom cC.balanced a c d ▷ (Functor.uncurry.obj cC.balanced.functor).obj Y ≫
        μ (Functor.uncurry.obj cC.balanced.functor) (c, (D.left.obj a).1 ⊗ d) Y =
      μ (Functor.uncurry.obj cC.balanced.functor) (c ⊗ (C.right.obj a).1, d) Y ≫
        Transport.word (Functor.uncurry.obj cC.balanced.functor) (balancingHom cC.balanced a)
          ((α_ c (C.right.obj a).1 Y.1).hom ≫ c ◁ ((C.right.obj a).2.β Y.1).hom ≫
            (α_ c Y.1 (C.right.obj a).1).inv)
          (α_ (D.left.obj a).1 d Y.2).inv :=
  cC.balancing_tensor_left c Y.1 a d Y.2

/-- The tensor product of a composite carries the balancing in the second pair to a word. -/
theorem whiskerLeft_balancing (cC : Composite C D E) (X : C.carrier × D.carrier)
    (a : A₂.carrier) (c : C.carrier) (d : D.carrier) :
    (Functor.uncurry.obj cC.balanced.functor).obj X ◁ balancingHom cC.balanced a c d ≫
        μ (Functor.uncurry.obj cC.balanced.functor) X (c, (D.left.obj a).1 ⊗ d) =
      μ (Functor.uncurry.obj cC.balanced.functor) X (c ⊗ (C.right.obj a).1, d) ≫
        Transport.word (Functor.uncurry.obj cC.balanced.functor) (balancingHom cC.balanced a)
          (α_ X.1 c (C.right.obj a).1).inv
          ((α_ (D.left.obj a).1 X.2 d).inv ≫ ((D.left.obj a).2.β X.2).hom ▷ d ≫
            (α_ X.2 (D.left.obj a).1 d).hom) :=
  cC.balancing_tensor_right X.1 c a X.2 d

section Comparison

variable (cC : Composite C D E) (cC' : Composite C D E') {F : E.carrier ⥤ E'.carrier}
  (θ : Functor.uncurry.obj cC.balanced.functor ⋙ F ≅ Functor.uncurry.obj cC'.balanced.functor)
  (hθ : ∀ (a : A₂.carrier) (c : C.carrier) (d : D.carrier),
    F.map (balancingHom cC.balanced a c d) ≫ θ.hom.app (c, (D.left.obj a).1 ⊗ d) =
      θ.hom.app (c ⊗ (C.right.obj a).1, d) ≫ balancingHom cC'.balanced a c d)

include hθ

/-- A comparison carries the words at the balancing to the words. -/
theorem map_word {X c : C.carrier} {d Y : D.carrier} (a : A₂.carrier)
    (f : X ⟶ c ⊗ (C.right.obj a).1) (g : (D.left.obj a).1 ⊗ d ⟶ Y) :
    F.map (Transport.word (Functor.uncurry.obj cC.balanced.functor)
        (balancingHom cC.balanced a) f g) ≫ θ.hom.app (c, Y) =
      θ.hom.app (X, d) ≫ Transport.word (Functor.uncurry.obj cC'.balanced.functor)
        (balancingHom cC'.balanced a) f g :=
  (congrArg (· ≫ _) ((F.map_comp _ _).trans (congrArg (_ ≫ ·) (F.map_comp _ _)))).trans
    (Transport.square₃ (θ.hom.naturality (f ×ₘ 𝟙 d)).symm (hθ a c d).symm
      (θ.hom.naturality (𝟙 c ×ₘ g)).symm).symm

/-- A comparison of composites carries the tensor product to the tensor product. -/
theorem exists_tensorIso (hF : IsCocontinuousLinear k F) :
    ∃ ν : (F ⋙ curriedTensor E'.carrier ⋙ (Functor.whiskeringLeft _ _ _).obj F) ≅
        curriedTensor E.carrier ⋙ (Functor.whiskeringRight _ _ _).obj F,
      ∀ X Y, (ν.hom.app ((Functor.uncurry.obj cC.balanced.functor).obj X)).app
          ((Functor.uncurry.obj cC.balanced.functor).obj Y) =
        (Transport.imageTensorIso (Functor.uncurry.obj cC.balanced.functor)
          (Functor.uncurry.obj cC'.balanced.functor) F θ X Y).hom := by
  have hb := cC.isRelativeDeligneKellyProduct
  have := cC'.isRelativeDeligneKellyProduct.isLocallyPresentable
  have hT := E.toTensCat.isPrTensor.isCocontinuousBilinear_curriedTensor
  have hT' := E'.toTensCat.isPrTensor.isCocontinuousBilinear_curriedTensor
  let U := Functor.uncurry.obj cC.balanced.functor
  let U' := Functor.uncurry.obj cC'.balanced.functor
  have hmap : ∀ {X X' : C.carrier × D.carrier} (f : X ⟶ X') (Y : C.carrier × D.carrier),
      F.map (U.map f) ▷ F.obj (U.obj Y) ≫ (Transport.imageTensorIso U U' F θ X' Y).hom =
        (Transport.imageTensorIso U U' F θ X Y).hom ≫ F.map (U.map f ▷ U.obj Y) :=
    fun f Y => Transport.imageTensorIso_naturality_fst U U' F θ Y (θ.hom.naturality f)
      (μ_natural_left U f Y) (μ_natural_left U' f Y) (θ.hom.naturality (f ▷ Y))
  have hmap' : ∀ (X : C.carrier × D.carrier) {Y Y' : C.carrier × D.carrier} (g : Y ⟶ Y'),
      F.obj (U.obj X) ◁ F.map (U.map g) ≫ (Transport.imageTensorIso U U' F θ X Y').hom =
        (Transport.imageTensorIso U U' F θ X Y).hom ≫ F.map (U.obj X ◁ U.map g) :=
    fun X _ _ g => Transport.imageTensorIso_naturality_snd U U' F θ X (θ.hom.naturality g)
      (μ_natural_right U X g) (μ_natural_right U' X g) (θ.hom.naturality (X ◁ g))
  obtain ⟨ν, hν⟩ := exists_iso₂ hb hb
    (F₁ := F ⋙ curriedTensor E'.carrier ⋙ (Functor.whiskeringLeft _ _ _).obj F)
    (F₂ := curriedTensor E.carrier ⋙ (Functor.whiskeringRight _ _ _).obj F)
    ⟨fun x => hF.comp k (hT'.1 (F.obj x)), fun y => hF.comp k (hT'.2 (F.obj y))⟩
    ⟨fun x => (hT.1 x).comp k hF, fun y => (hT.2 y).comp k hF⟩
    (fun c d c' d' => Transport.imageTensorIso U U' F θ (c, d) (c', d'))
    (fun {c₁ c₂} f d c' d' => by
      have h := hmap (f ×ₘ 𝟙 d) (c', d')
      rw [uncurry_map_fst] at h
      exact h)
    (fun c {d₁ d₂} g c' d' => by
      have h := hmap (𝟙 c ×ₘ g) (c', d')
      rw [uncurry_map_snd] at h
      exact h)
    (fun c a d c' d' => Transport.imageTensorIso_naturality_fst U U' F θ (c', d') (hθ a c d)
      (cC.balancing_whiskerRight a c d (c', d')) (cC'.balancing_whiskerRight a c d (c', d'))
      (map_word cC cC' θ hθ a _ _))
    (fun c d {c₁ c₂} f d' => by
      have h := hmap' (c, d) (f ×ₘ 𝟙 d')
      rw [uncurry_map_fst] at h
      exact h)
    (fun c d c' {d₁ d₂} g => by
      have h := hmap' (c, d) (𝟙 c' ×ₘ g)
      rw [uncurry_map_snd] at h
      exact h)
    (fun c d c' a d' => Transport.imageTensorIso_naturality_snd U U' F θ (c, d) (hθ a c' d')
      (cC.whiskerLeft_balancing (c, d) a c' d') (cC'.whiskerLeft_balancing (c, d) a c' d')
      (map_word cC cC' θ hθ a _ _))
  exact ⟨ν, fun X Y => hν X.1 X.2 Y.1 Y.2⟩

/-- A comparison of composites is monoidal, compatibly with the identification of the objects
`c ⊠ d`. -/
theorem exists_monoidal (hF : IsCocontinuousLinear k F) :
    ∃ (_ : F.Monoidal), NatTrans.IsMonoidal θ.hom ∧
      ∀ X Y, μ F ((Functor.uncurry.obj cC.balanced.functor).obj X)
          ((Functor.uncurry.obj cC.balanced.functor).obj Y) =
        (Transport.imageTensorIso (Functor.uncurry.obj cC.balanced.functor)
          (Functor.uncurry.obj cC'.balanced.functor) F θ X Y).hom := by
  obtain ⟨ν, hν⟩ := exists_tensorIso cC cC' θ hθ hF
  have hb := cC.isRelativeDeligneKellyProduct
  have := cC'.isRelativeDeligneKellyProduct.isLocallyPresentable
  have hT := E.toTensCat.isPrTensor.isCocontinuousBilinear_curriedTensor
  have hT' := E'.toTensCat.isPrTensor.isCocontinuousBilinear_curriedTensor
  let U := Functor.uncurry.obj cC.balanced.functor
  let U' := Functor.uncurry.obj cC'.balanced.functor
  let m : ∀ x y, F.obj x ⊗ F.obj y ≅ F.obj (x ⊗ y) := fun x y => (ν.app x).app y
  have hm : ∀ X Y, (m (U.obj X) (U.obj Y)).hom = (Transport.imageTensorIso U U' F θ X Y).hom := hν
  have n₁ : ∀ {x x' : E.carrier} (f : x ⟶ x') (y : E.carrier),
      F.map f ▷ F.obj y ≫ (m x' y).hom = (m x y).hom ≫ F.map (f ▷ y) :=
    fun f y => congrArg (fun t => NatTrans.app t y) (ν.hom.naturality f)
  have n₂ : ∀ (x : E.carrier) {y y' : E.carrier} (g : y ⟶ y'),
      F.obj x ◁ F.map g ≫ (m x y').hom = (m x y).hom ≫ F.map (x ◁ g) :=
    fun x _ _ g => (ν.hom.app x).naturality g
  let l (x y z : E.carrier) := (m x y).hom ▷ F.obj z ≫ (m (x ⊗ y) z).hom ≫
    F.map (α_ x y z).hom
  let r (x y z : E.carrier) := (α_ (F.obj x) (F.obj y) (F.obj z)).hom ≫
    F.obj x ◁ (m y z).hom ≫ (m x (y ⊗ z)).hom
  have h₁ : ∀ X Y z, l (U.obj X) (U.obj Y) z = r (U.obj X) (U.obj Y) z := fun X Y =>
    hb.hom_ext_app (hF.comp k (hT'.1 _)) (((hT.1 _).comp k (hT.1 _)).comp k hF)
      (θ := { app := fun z => l (U.obj X) (U.obj Y) z
              naturality := fun z z' g => by
                change (F.obj _ ⊗ F.obj _) ◁ F.map g ≫ l _ _ z' =
                  l _ _ z ≫ F.map (U.obj X ◁ U.obj Y ◁ g)
                simp only [l, Category.assoc]
                rw [whisker_exchange_assoc, reassoc_of% n₂, ← F.map_comp, ← F.map_comp,
                  associator_naturality_right] })
      (θ' := { app := fun z => r (U.obj X) (U.obj Y) z
               naturality := fun z z' g => by
                change (F.obj _ ⊗ F.obj _) ◁ F.map g ≫ r _ _ z' =
                  r _ _ z ≫ F.map (U.obj X ◁ U.obj Y ◁ g)
                simp only [r, Category.assoc]
                rw [associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
                  n₂, MonoidalCategory.whiskerLeft_comp_assoc, n₂] })
      (fun c d => Transport.associativity_image U U' F θ m hm X Y (c, d) (n₁ _ _) (n₂ _ _))
  have h₂ : ∀ X y z, l (U.obj X) y z = r (U.obj X) y z := fun X y z =>
    hb.hom_ext_app ((hF.comp k (hT'.1 _)).comp k (hT'.2 (F.obj z)))
      (((hT.2 z).comp k (hT.1 _)).comp k hF)
      (θ := { app := fun y => l (U.obj X) y z
              naturality := fun y y' g => by
                change (F.obj _ ◁ F.map g) ▷ F.obj z ≫ l _ y' z = l _ y z ≫ F.map (U.obj X ◁ g ▷ z)
                simp only [l, Category.assoc]
                rw [← comp_whiskerRight_assoc, n₂, comp_whiskerRight_assoc, reassoc_of% n₁,
                  ← F.map_comp, ← F.map_comp, associator_naturality_middle] })
      (θ' := { app := fun y => r (U.obj X) y z
               naturality := fun y y' g => by
                change (F.obj _ ◁ F.map g) ▷ F.obj z ≫ r _ y' z = r _ y z ≫ F.map (U.obj X ◁ g ▷ z)
                simp only [r, Category.assoc]
                rw [associator_naturality_middle_assoc,
                  ← MonoidalCategory.whiskerLeft_comp_assoc, n₁,
                  MonoidalCategory.whiskerLeft_comp_assoc, n₂] })
      (fun c d => h₁ X (c, d) z) y
  have h₃ : ∀ x y z, l x y z = r x y z := fun x y z =>
    hb.hom_ext_app ((hF.comp k (hT'.2 (F.obj y))).comp k (hT'.2 (F.obj z)))
      (((hT.2 _).comp k hF))
      (θ := { app := fun x => l x y z
              naturality := fun x x' g => by
                change (F.map g ▷ F.obj y) ▷ F.obj z ≫ l x' y z = l x y z ≫ F.map (g ▷ (y ⊗ z))
                simp only [l, Category.assoc]
                rw [← comp_whiskerRight_assoc, n₁, comp_whiskerRight_assoc, reassoc_of% n₁,
                  ← F.map_comp, ← F.map_comp, associator_naturality_left] })
      (θ' := { app := fun x => r x y z
               naturality := fun x x' g => by
                change (F.map g ▷ F.obj y) ▷ F.obj z ≫ r x' y z = r x y z ≫ F.map (g ▷ (y ⊗ z))
                simp only [r, Category.assoc]
                rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, n₁] })
      (fun c d => h₂ (c, d) y z) x
  let e := Transport.unitComparison U U' F θ
  have hleft : ∀ x, (λ_ (F.obj x)).hom = e.hom ▷ F.obj x ≫ (m (𝟙_ _) x).hom ≫
      F.map (λ_ x).hom := fun x =>
    hb.hom_ext_app (hF.comp k (hT'.1 (𝟙_ _))) hF
      (θ := { app := fun x => (λ_ (F.obj x)).hom
              naturality := fun _ _ g => leftUnitor_naturality _ })
      (θ' := { app := fun x => e.hom ▷ F.obj x ≫ (m (𝟙_ _) x).hom ≫ F.map (λ_ x).hom
               naturality := fun x x' g => by
                change 𝟙_ _ ◁ F.map g ≫ _ = _ ≫ F.map g
                simp only [Category.assoc]
                rw [whisker_exchange_assoc, reassoc_of% n₂, ← F.map_comp, ← F.map_comp,
                  leftUnitor_naturality] })
      (fun c d => Transport.left_unitality_image U U' F θ m hm (c, d) (n₁ _ _)) x
  have hright : ∀ x, (ρ_ (F.obj x)).hom = F.obj x ◁ e.hom ≫ (m x (𝟙_ _)).hom ≫
      F.map (ρ_ x).hom := fun x =>
    hb.hom_ext_app (hF.comp k (hT'.2 (𝟙_ _))) hF
      (θ := { app := fun x => (ρ_ (F.obj x)).hom
              naturality := fun _ _ g => rightUnitor_naturality _ })
      (θ' := { app := fun x => F.obj x ◁ e.hom ≫ (m x (𝟙_ _)).hom ≫ F.map (ρ_ x).hom
               naturality := fun x x' g => by
                change F.map g ▷ 𝟙_ _ ≫ _ = _ ≫ F.map g
                simp only [Category.assoc]
                rw [← whisker_exchange_assoc, reassoc_of% n₁, ← F.map_comp, ← F.map_comp,
                  rightUnitor_naturality] })
      (fun c d => Transport.right_unitality_image U U' F θ m hm (c, d) (n₂ _ _)) x
  let inst : F.Monoidal := Functor.CoreMonoidal.toMonoidal
    { εIso := e
      μIso := m
      μIso_hom_natural_left := n₁
      μIso_hom_natural_right := fun x g => n₂ x g
      associativity := h₃
      left_unitality := hleft
      right_unitality := hright }
  refine ⟨inst, ⟨?_, fun X Y => ?_⟩, hν⟩
  · change (ε _ ≫ F.map (ε U)) ≫ θ.hom.app _ = ε U'
    have he : ε F = ε U' ≫ θ.inv.app (𝟙_ _) ≫ F.map (η U) :=
      Transport.unitComparison_hom U U' F θ
    rw [he]
    simp only [Category.assoc, ← F.map_comp_assoc, Functor.Monoidal.η_ε]
    exact (congrArg (ε U' ≫ ·) ((congrArg (θ.inv.app _ ≫ ·)
      ((congrArg (· ≫ _) (F.map_id _)).trans (Category.id_comp _))).trans
        (θ.inv_hom_id_app _))).trans (Category.comp_id _)
  · change (μ F (U.obj X) (U.obj Y) ≫ F.map (μ U X Y)) ≫ θ.hom.app _ = _
    exact (Category.assoc _ _ _).trans ((congrArg (· ≫ _) (hν X Y)).trans
      (Transport.imageTensorIso_hom_comp U U' F θ X Y))

end Comparison

/-- A morphism commutes with half-braidings carried along a functor as soon as it does at the
objects `c ⊠ d`. -/
theorem comm_of_app_functor (cC : Composite C D E) {F : E.carrier ⥤ E'.carrier}
    [F.Monoidal] (hF : IsCocontinuousLinear k F) (hE' : IsLocallyPresentable.{u} E'.carrier)
    {z : E.carrier} {z' : E'.carrier} (h : HalfBraiding z) (h' : HalfBraiding z')
    (e : F.obj z ⟶ z')
    (he : ∀ X, e ▷ F.obj ((Functor.uncurry.obj cC.balanced.functor).obj X) ≫
        (h'.β (F.obj ((Functor.uncurry.obj cC.balanced.functor).obj X))).hom =
      μ F z ((Functor.uncurry.obj cC.balanced.functor).obj X) ≫
        F.map (h.β ((Functor.uncurry.obj cC.balanced.functor).obj X)).hom ≫
          δ F ((Functor.uncurry.obj cC.balanced.functor).obj X) z ≫
            F.obj ((Functor.uncurry.obj cC.balanced.functor).obj X) ◁ e) (q : E.carrier) :
    e ▷ F.obj q ≫ (h'.β (F.obj q)).hom =
      μ F z q ≫ F.map (h.β q).hom ≫ δ F q z ≫ F.obj q ◁ e := by
  have hT' := E'.toTensCat.isPrTensor.isCocontinuousBilinear_curriedTensor
  exact cC.isRelativeDeligneKellyProduct.hom_ext_app (hF.comp k (hT'.1 (F.obj z)))
    (hF.comp k (hT'.2 z'))
    (θ := { app := fun q => e ▷ F.obj q ≫ (h'.β (F.obj q)).hom
            naturality := fun q q' g => by
              change F.obj z ◁ F.map g ≫ _ = (_ ≫ _) ≫ F.map g ▷ z'
              rw [whisker_exchange_assoc, HalfBraiding.naturality, Category.assoc] })
    (θ' := { app := fun q => μ F z q ≫ F.map (h.β q).hom ≫ δ F q z ≫ F.obj q ◁ e
             naturality := fun q q' g => by
              change F.obj z ◁ F.map g ≫ _ = _ ≫ F.map g ▷ z'
              simp only [Category.assoc]
              rw [μ_natural_right_assoc, ← F.map_comp_assoc, HalfBraiding.naturality,
                F.map_comp_assoc, ← δ_natural_left_assoc, whisker_exchange] })
    (fun c d => he (c, d)) q

/-- Composites are unique: two composites `E` and `E'` of `C` and `D` differ by a cocontinuous
linear monoidal equivalence `F : E → E'` that carries `c ⊠ d` to `c ⊠ d`, compatibly with the
balancing, and the central functor of `E` to that of `E'`, compatibly with the half-braidings.
-/
theorem exists_monoidal_equivalence (cC : Composite C D E) (cC' : Composite C D E') :
    ∃ (F : E.carrier ⥤ E'.carrier) (_ : F.Monoidal),
      F.IsEquivalence ∧ IsCocontinuousLinear k F ∧
      (∃ θ : Functor.uncurry.obj cC.balanced.functor ⋙ F ≅
          Functor.uncurry.obj cC'.balanced.functor,
        NatTrans.IsMonoidal θ.hom ∧
        ∀ (c : C.carrier) (a : A₂.carrier) (d : D.carrier),
          F.map (cC.balanced.balancing c a d).hom ≫ θ.hom.app (c, a ⊙ₗ d) =
            θ.hom.app (c ⊙ᵣ a, d) ≫ (cC'.balanced.balancing c a d).hom) ∧
      ∃ e : (E.functor ⋙ Center.forget E.carrier) ⋙ F ≅ E'.functor ⋙ Center.forget E'.carrier,
        NatTrans.IsMonoidal e.hom ∧
        ∀ (p : A₁.carrier × A₃.bop.carrier) (q : E.carrier),
          e.hom.app p ▷ F.obj q ≫ ((E'.functor.obj p).2.β (F.obj q)).hom =
            μ F (E.functor.obj p).1 q ≫ F.map ((E.functor.obj p).2.β q).hom ≫
              δ F q (E.functor.obj p).1 ≫ F.obj q ◁ e.hom.app p := by
  obtain ⟨G, hF, ⟨φ⟩⟩ := cC.isRelativeDeligneKellyProduct.exists_equivalence
    cC'.isRelativeDeligneKellyProduct
  let U := Functor.uncurry.obj cC.balanced.functor
  let U' := Functor.uncurry.obj cC'.balanced.functor
  let θ : U ⋙ G.functor ≅ U' := Functor.uncurry.mapIso (TensorCat.BalancedFunctor.functorIso φ)
    |> fun t => NatIso.ofComponents (fun X => t.app X) (fun {X Y} f =>
      (congrArg (· ≫ _) (G.functor.map_comp _ _)).trans (t.hom.naturality f))
  have hθ : ∀ (a : A₂.carrier) (c : C.carrier) (d : D.carrier),
      G.functor.map (balancingHom cC.balanced a c d) ≫ θ.hom.app (c, (D.left.obj a).1 ⊗ d) =
        θ.hom.app (c ⊗ (C.right.obj a).1, d) ≫ balancingHom cC'.balanced a c d :=
    fun a c d => φ.hom.comm c a d
  obtain ⟨mon, hmon, hμ⟩ := exists_monoidal cC cC' θ hθ hF
  refine ⟨G.functor, mon, inferInstance, hF, ⟨θ, hmon, fun c a d => hθ a c d⟩, ?_⟩
  let Φ := (C.left ⋙ Center.forget C.carrier).prod (D.right ⋙ Center.forget D.carrier)
  have := cC.centralIso_isMonoidal
  have := cC'.centralIso_isMonoidal
  let e : (E.functor ⋙ Center.forget E.carrier) ⋙ G.functor ≅
      E'.functor ⋙ Center.forget E'.carrier :=
    Functor.isoWhiskerRight cC.centralIso.symm G.functor ≪≫ Functor.associator Φ U G.functor ≪≫
      Functor.isoWhiskerLeft Φ θ ≪≫ cC'.centralIso
  refine ⟨e, ?_, fun p => comm_of_app_functor cC hF
    cC'.isRelativeDeligneKellyProduct.isLocallyPresentable _ _ _ fun X => ?_⟩
  · have : NatTrans.IsMonoidal (Functor.whiskerLeft Φ θ.hom) := by
      rw [← Functor.id_hcomp]
      infer_instance
    have : NatTrans.IsMonoidal cC.centralIso.symm.hom :=
      inferInstanceAs (NatTrans.IsMonoidal cC.centralIso.inv)
    exact inferInstanceAs (NatTrans.IsMonoidal
      (Functor.whiskerRight cC.centralIso.symm.hom G.functor ≫
        (Functor.associator Φ U G.functor).hom ≫ Functor.whiskerLeft Φ θ.hom ≫
          cC'.centralIso.hom))
  · have he : G.functor.map (cC.centralIso.hom.app p) ≫ e.hom.app p =
        θ.hom.app (Φ.obj p) ≫ cC'.centralIso.hom.app p := by
      simp [e, ← G.functor.map_comp_assoc]
      exact Category.id_comp _
    have hb : cC.centralIso.hom.app p ▷ U.obj X ≫ ((E.functor.obj p).2.β (U.obj X)).hom =
        (TensorCat.imageHalfBraiding U (MonoidalPresentation.pairCenter p).2 X).hom ≫
          U.obj X ◁ cC.centralIso.hom.app p :=
      (cC.centralIso_halfBraiding p X.1 X.2).trans
        ((congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm)
    have hb' : cC'.centralIso.hom.app p ▷ U'.obj X ≫ ((E'.functor.obj p).2.β (U'.obj X)).hom =
        (TensorCat.imageHalfBraiding U' (MonoidalPresentation.pairCenter p).2 X).hom ≫
          U'.obj X ◁ cC'.centralIso.hom.app p :=
      (cC'.centralIso_halfBraiding p X.1 X.2).trans
        ((congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm)
    exact (cancel_epi ((G.functor.map (cC.centralIso.hom.app p)) ▷
      G.functor.obj (U.obj X))).1 (Transport.halfBraiding_image U U' G.functor θ hμ
        (MonoidalPresentation.pairCenter p).2 X (E.functor.obj p).2 _ (E'.functor.obj p).2 _
        (e.hom.app p) hb hb' he)

end Composite

end CentralAlg

end PrTensor
