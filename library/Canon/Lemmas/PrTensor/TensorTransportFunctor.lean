/-
A functor under two monoidal functors that is monoidal on their images.
-/
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
import Canon.Lemmas.PrTensor.TensorTransport
import Canon.Lemmas.TensorCat.TCSep.CenterDense

/-!
# A functor between the targets of two monoidal functors

Let `U : W ⥤ P` and `U' : W ⥤ P'` be monoidal functors, `F : P ⥤ P'` a functor and
`θ : U ⋙ F ≅ U'`.

* `CategoryTheory.Transport.imageTensorIso`: the isomorphism
  `F (U X) ⊗ F (U Y) ≅ F (U X ⊗ U Y)` given by `θ`.
* `Transport.imageTensorIso_naturality_fst`, `imageTensorIso_naturality_snd`: it commutes with
  every morphism on the image that `θ` and the two tensorators respect.
* `Transport.associativity_image`, `left_unitality_image`, `right_unitality_image`: a family
  that agrees with it on the image satisfies the laws of a monoidal functor there.
* `Transport.halfBraiding_image`: on the image, `F` carries the image of a half-braiding in
  `P` to its image in `P'`.
-/

namespace CategoryTheory.Transport

open MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

variable {W : Type*} [Category W] [MonoidalCategory W] {P : Type*} [Category P]
  [MonoidalCategory P] {P' : Type*} [Category P'] [MonoidalCategory P']
  (U : W ⥤ P) [U.Monoidal] (U' : W ⥤ P') [U'.Monoidal] (F : P ⥤ P') (θ : U ⋙ F ≅ U')

/-- The product of two values of `F` at the image, as the value at the product. -/
noncomputable def imageTensorIso (X Y : W) :
    F.obj (U.obj X) ⊗ F.obj (U.obj Y) ≅ F.obj (U.obj X ⊗ U.obj Y) :=
  tensorIso (θ.app X) (θ.app Y) ≪≫ Functor.Monoidal.μIso U' X Y ≪≫ (θ.app (X ⊗ Y)).symm ≪≫
    F.mapIso (Functor.Monoidal.μIso U X Y).symm

/-- The defining square of the product of two values. -/
@[reassoc]
theorem imageTensorIso_hom_comp (X Y : W) :
    (imageTensorIso U U' F θ X Y).hom ≫ F.map (μ U X Y) ≫ θ.hom.app (X ⊗ Y) =
      (θ.hom.app X ⊗ₘ θ.hom.app Y) ≫ μ U' X Y := by
  simp [imageTensorIso, ← F.map_comp_assoc]

/-- The product of two values followed by the image of the tensorator. -/
@[reassoc]
theorem imageTensorIso_hom_comp_map_μ (X Y : W) :
    (imageTensorIso U U' F θ X Y).hom ≫ F.map (μ U X Y) =
      (θ.hom.app X ⊗ₘ θ.hom.app Y) ≫ μ U' X Y ≫ θ.inv.app (X ⊗ Y) := by
  simp [imageTensorIso, ← F.map_comp]

/-- The product of two values commutes with a morphism of the first that `θ` and the
tensorators respect. -/
theorem imageTensorIso_naturality_fst {X X' : W} (Y : W) {h : U.obj X ⟶ U.obj X'}
    {h' : U'.obj X ⟶ U'.obj X'} {K : U.obj (X ⊗ Y) ⟶ U.obj (X' ⊗ Y)}
    {K' : U'.obj (X ⊗ Y) ⟶ U'.obj (X' ⊗ Y)} (e : F.map h ≫ θ.hom.app X' = θ.hom.app X ≫ h')
    (eK : h ▷ U.obj Y ≫ μ U X' Y = μ U X Y ≫ K)
    (eK' : h' ▷ U'.obj Y ≫ μ U' X' Y = μ U' X Y ≫ K')
    (e' : F.map K ≫ θ.hom.app (X' ⊗ Y) = θ.hom.app (X ⊗ Y) ≫ K') :
    F.map h ▷ F.obj (U.obj Y) ≫ (imageTensorIso U U' F θ X' Y).hom =
      (imageTensorIso U U' F θ X Y).hom ≫ F.map (h ▷ U.obj Y) := by
  rw [← cancel_mono (F.map (μ U X' Y) ≫ θ.hom.app (X' ⊗ Y)), Category.assoc, Category.assoc,
    imageTensorIso_hom_comp, ← F.map_comp_assoc, eK, F.map_comp_assoc, e',
    imageTensorIso_hom_comp_assoc, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
    Category.id_comp, e, ← Category.comp_id (θ.hom.app Y), ← tensorHom_comp_tensorHom_assoc,
    Category.comp_id, tensorHom_id, eK']

/-- The product of two values commutes with a morphism of the second that `θ` and the
tensorators respect. -/
theorem imageTensorIso_naturality_snd (X : W) {Y Y' : W} {h : U.obj Y ⟶ U.obj Y'}
    {h' : U'.obj Y ⟶ U'.obj Y'} {K : U.obj (X ⊗ Y) ⟶ U.obj (X ⊗ Y')}
    {K' : U'.obj (X ⊗ Y) ⟶ U'.obj (X ⊗ Y')} (e : F.map h ≫ θ.hom.app Y' = θ.hom.app Y ≫ h')
    (eK : U.obj X ◁ h ≫ μ U X Y' = μ U X Y ≫ K)
    (eK' : U'.obj X ◁ h' ≫ μ U' X Y' = μ U' X Y ≫ K')
    (e' : F.map K ≫ θ.hom.app (X ⊗ Y') = θ.hom.app (X ⊗ Y) ≫ K') :
    F.obj (U.obj X) ◁ F.map h ≫ (imageTensorIso U U' F θ X Y').hom =
      (imageTensorIso U U' F θ X Y).hom ≫ F.map (U.obj X ◁ h) := by
  rw [← cancel_mono (F.map (μ U X Y') ≫ θ.hom.app (X ⊗ Y')), Category.assoc, Category.assoc,
    imageTensorIso_hom_comp, ← F.map_comp_assoc, eK, F.map_comp_assoc, e',
    imageTensorIso_hom_comp_assoc, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
    Category.id_comp, e, ← Category.comp_id (θ.hom.app X), ← tensorHom_comp_tensorHom_assoc,
    Category.comp_id, id_tensorHom, eK']

variable (ν : ∀ x y, F.obj x ⊗ F.obj y ≅ F.obj (x ⊗ y))
  (hν : ∀ X Y, (ν (U.obj X) (U.obj Y)).hom = (imageTensorIso U U' F θ X Y).hom)

include hν

/-- On the image the comparison is compatible with the associators. -/
theorem associativity_image (X Y Z : W)
    (hnat₁ : F.map (μ U X Y) ▷ F.obj (U.obj Z) ≫ (ν (U.obj (X ⊗ Y)) (U.obj Z)).hom =
      (ν (U.obj X ⊗ U.obj Y) (U.obj Z)).hom ≫ F.map (μ U X Y ▷ U.obj Z))
    (hnat₂ : F.obj (U.obj X) ◁ F.map (μ U Y Z) ≫ (ν (U.obj X) (U.obj (Y ⊗ Z))).hom =
      (ν (U.obj X) (U.obj Y ⊗ U.obj Z)).hom ≫ F.map (U.obj X ◁ μ U Y Z)) :
    (ν (U.obj X) (U.obj Y)).hom ▷ F.obj (U.obj Z) ≫ (ν (U.obj X ⊗ U.obj Y) (U.obj Z)).hom ≫
        F.map (α_ (U.obj X) (U.obj Y) (U.obj Z)).hom =
      (α_ (F.obj (U.obj X)) (F.obj (U.obj Y)) (F.obj (U.obj Z))).hom ≫
        F.obj (U.obj X) ◁ (ν (U.obj Y) (U.obj Z)).hom ≫
          (ν (U.obj X) (U.obj Y ⊗ U.obj Z)).hom := by
  rw [← cancel_mono (F.map (U.obj X ◁ μ U Y Z) ≫ F.map (μ U X (Y ⊗ Z)) ≫
    θ.hom.app (X ⊗ Y ⊗ Z))]
  trans (((θ.hom.app X ⊗ₘ θ.hom.app Y) ≫ μ U' X Y) ⊗ₘ θ.hom.app Z) ≫ μ U' (X ⊗ Y) Z ≫
      U'.map (α_ X Y Z).hom
  · have hα := θ.hom.naturality (α_ X Y Z).hom
    dsimp at hα
    simp only [Category.assoc]
    rw [← F.map_comp_assoc, ← F.map_comp_assoc, Category.assoc,
      ← Functor.LaxMonoidal.associativity, F.map_comp_assoc, F.map_comp_assoc, hα,
      ← reassoc_of% hnat₁, hν, hν, imageTensorIso_hom_comp_assoc, ← tensorHom_id,
      ← tensorHom_id, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc,
      Category.id_comp, Category.id_comp, Category.assoc, imageTensorIso_hom_comp]
  · simp only [Category.assoc]
    rw [← reassoc_of% hnat₂, hν, hν, imageTensorIso_hom_comp, ← id_tensorHom, ← id_tensorHom,
      tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, Category.id_comp,
      Category.id_comp, Category.assoc, imageTensorIso_hom_comp,
      ← Category.comp_id (θ.hom.app Z), ← tensorHom_comp_tensorHom_assoc, tensorHom_id,
      Functor.LaxMonoidal.associativity, associator_naturality_assoc, Category.comp_id,
      ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.comp_id]

/-- The comparison of units. -/
noncomputable def unitComparison : 𝟙_ P' ≅ F.obj (𝟙_ P) :=
  Functor.Monoidal.εIso U' ≪≫ (θ.app (𝟙_ W)).symm ≪≫ F.mapIso (Functor.Monoidal.εIso U).symm

omit hν in
theorem unitComparison_hom :
    (unitComparison U U' F θ).hom = ε U' ≫ θ.inv.app (𝟙_ W) ≫ F.map (η U) := by
  simp [unitComparison]

/-- On the image the comparison is compatible with the left unitors. -/
theorem left_unitality_image (X : W)
    (hnat : F.map (η U) ▷ F.obj (U.obj X) ≫ (ν (𝟙_ P) (U.obj X)).hom =
      (ν (U.obj (𝟙_ W)) (U.obj X)).hom ≫ F.map (η U ▷ U.obj X)) :
    (λ_ (F.obj (U.obj X))).hom = (unitComparison U U' F θ).hom ▷ F.obj (U.obj X) ≫
      (ν (𝟙_ P) (U.obj X)).hom ≫ F.map (λ_ (U.obj X)).hom := by
  have hl := θ.hom.naturality (λ_ X).hom
  dsimp at hl
  have h₁ : η U ▷ U.obj X ≫ (λ_ (U.obj X)).hom = μ U (𝟙_ W) X ≫ U.map (λ_ X).hom := by
    rw [Functor.LaxMonoidal.left_unitality U X, Functor.Monoidal.whiskerRight_η_ε_assoc]
  rw [← cancel_mono (θ.hom.app X), Category.assoc, Category.assoc, unitComparison_hom,
    comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc, reassoc_of% hnat,
    ← F.map_comp_assoc, h₁, F.map_comp_assoc, hl, hν, imageTensorIso_hom_comp_assoc,
    ← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
    tensorHom_comp_tensorHom_assoc]
  simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id, Category.id_comp]
  refine (leftUnitor_naturality (θ.hom.app X)).symm.trans ?_
  rw [Functor.LaxMonoidal.left_unitality, tensorHom_def']
  simp

/-- On the image the comparison is compatible with the right unitors. -/
theorem right_unitality_image (X : W)
    (hnat : F.obj (U.obj X) ◁ F.map (η U) ≫ (ν (U.obj X) (𝟙_ P)).hom =
      (ν (U.obj X) (U.obj (𝟙_ W))).hom ≫ F.map (U.obj X ◁ η U)) :
    (ρ_ (F.obj (U.obj X))).hom = F.obj (U.obj X) ◁ (unitComparison U U' F θ).hom ≫
      (ν (U.obj X) (𝟙_ P)).hom ≫ F.map (ρ_ (U.obj X)).hom := by
  have hr := θ.hom.naturality (ρ_ X).hom
  dsimp at hr
  have h₁ : U.obj X ◁ η U ≫ (ρ_ (U.obj X)).hom = μ U X (𝟙_ W) ≫ U.map (ρ_ X).hom := by
    rw [Functor.LaxMonoidal.right_unitality U X, Functor.Monoidal.whiskerLeft_η_ε_assoc]
  rw [← cancel_mono (θ.hom.app X), Category.assoc, Category.assoc, unitComparison_hom,
    MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    Category.assoc, reassoc_of% hnat, ← F.map_comp_assoc, h₁, F.map_comp_assoc, hr, hν,
    imageTensorIso_hom_comp_assoc, ← id_tensorHom, ← id_tensorHom,
    tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc]
  simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id, Category.id_comp]
  refine (rightUnitor_naturality (θ.hom.app X)).symm.trans ?_
  rw [Functor.LaxMonoidal.right_unitality, tensorHom_def]
  simp

omit hν in
/-- On the image, `F` carries the half-braiding of a central object to its half-braiding,
along morphisms to objects with half-braidings that agree with these on the image. -/
theorem halfBraiding_image [F.Monoidal] (hμ : ∀ X Y,
      μ F (U.obj X) (U.obj Y) = (imageTensorIso U U' F θ X Y).hom)
    {w : W} (b : HalfBraiding w) (X : W) {z : P} (hz : HalfBraiding z) (i : U.obj w ⟶ z)
    {z' : P'} (hz' : HalfBraiding z') (i' : U'.obj w ⟶ z') (e : F.obj z ⟶ z')
    (hi : i ▷ U.obj X ≫ (hz.β (U.obj X)).hom =
      (TensorCat.imageHalfBraiding U b X).hom ≫ U.obj X ◁ i)
    (hi' : i' ▷ U'.obj X ≫ (hz'.β (U'.obj X)).hom =
      (TensorCat.imageHalfBraiding U' b X).hom ≫ U'.obj X ◁ i')
    (he : F.map i ≫ e = θ.hom.app w ≫ i') :
    F.map i ▷ F.obj (U.obj X) ≫ e ▷ F.obj (U.obj X) ≫ (hz'.β (F.obj (U.obj X))).hom =
      F.map i ▷ F.obj (U.obj X) ≫ μ F z (U.obj X) ≫ F.map (hz.β (U.obj X)).hom ≫
        δ F (U.obj X) z ≫ F.obj (U.obj X) ◁ e := by
  have hθ := θ.inv.naturality (b.β X).hom
  dsimp at hθ
  have hd : θ.inv.app (X ⊗ w) ≫ F.map (δ U X w) ≫ δ F (U.obj X) (U.obj w) =
      δ U' X w ≫ (θ.inv.app X ⊗ₘ θ.inv.app w) := by
    rw [← cancel_mono (μ F (U.obj X) (U.obj w)), Category.assoc, Category.assoc,
      Category.assoc, Functor.Monoidal.δ_μ, Category.comp_id, hμ,
      ← cancel_mono (F.map (μ U X w) ≫ θ.hom.app (X ⊗ w))]
    simp only [Category.assoc, imageTensorIso_hom_comp]
    simp [← F.map_comp_assoc]
  have hβ : (hz'.β (F.obj (U.obj X))).hom =
      z' ◁ θ.hom.app X ≫ (hz'.β (U'.obj X)).hom ≫ θ.inv.app X ▷ z' := by
    rw [HalfBraiding.naturality_assoc, ← comp_whiskerRight, Iso.hom_inv_id_app]
    simp
  trans (θ.hom.app w ⊗ₘ θ.hom.app X) ≫ (TensorCat.imageHalfBraiding U' b X).hom ≫
      (θ.inv.app X ⊗ₘ i')
  · rw [← comp_whiskerRight_assoc, he, hβ, comp_whiskerRight_assoc, ← whisker_exchange_assoc,
      reassoc_of% hi']
    simp [tensorHom_def, whisker_exchange]
  · rw [μ_natural_left_assoc, ← F.map_comp_assoc, hi, F.map_comp_assoc,
      ← δ_natural_right_assoc, ← MonoidalCategory.whiskerLeft_comp, he,
      TensorCat.imageHalfBraiding_hom, TensorCat.imageHalfBraiding_hom, F.map_comp, F.map_comp,
      hμ]
    simp only [Category.assoc]
    rw [imageTensorIso_hom_comp_map_μ_assoc, ← reassoc_of% hθ, reassoc_of% hd]
    simp [tensorHom_def, ← MonoidalCategory.whiskerLeft_comp]

end CategoryTheory.Transport
