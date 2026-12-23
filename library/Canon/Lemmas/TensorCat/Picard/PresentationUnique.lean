/-
The categorical group of a class of bimodule categories is unique.
-/
import Canon.Lemmas.CategoricalGroup.MonoidalOfTensorator
import Canon.Lemmas.TensorCat.Picard.Nerve.Naming

/-!
# Uniqueness of the presented categorical group

Two categorical groups presented by one closed class of bimodule categories are monoidally
equivalent; in particular neither the chosen composites nor the choice of unitors matters.

* `TensorCat.BimodClass.GroupPresentation.exists_monoidalEquivalence`: the equivalence.
* `TensorCat.exists_brauerPicard_monoidalEquivalence`: `BrPic(C)` is unique.
-/

noncomputable section

namespace TensorCat.BimodClass.GroupPresentation

open CategoryTheory MonoidalCategory FinBimodCat

universe w t v₁ u₁ v₂ u₂

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k}
  {S : BimodClass.{w, w, w + 1, t} k C}
  {P : Type u₁} [Category.{v₁} P] [MonoidalCategory P]
  {P' : Type u₂} [Category.{v₂} P'] [MonoidalCategory P']
  (pres : S.GroupPresentation P) (pres' : S.GroupPresentation P')

/-- The object of the second presentation naming the same bimodule category. -/
private def mapObj (X : P) : P' :=
  pres'.name (pres.obj X)

/-- The morphisms `g` of the second presentation that name the same equivalence as `f`. -/
private def Corresponds {X Y : P} (f : X ⟶ Y)
    (g : mapObj pres pres' X ⟶ mapObj pres pres' Y) : Prop :=
  Nonempty (pres'.map g ≫ pres'.nameHom (pres.obj Y) ≅ pres'.nameHom (pres.obj X) ≫ pres.map f)

variable {pres pres'}

/-- An equivalence can be cancelled on the right. -/
private theorem nonempty_iso_of_comp_right {M N L : FinBimodCat k C C} {f g : M ⟶ N} {h : N ⟶ L}
    (hh : h.toFunctor.IsEquivalence) (e : f ≫ h ≅ g ≫ h) : Nonempty (f ≅ g) := by
  obtain ⟨J, ⟨η⟩, -⟩ := exists_inverse_of_isEquivalence h hh
  exact ⟨(Bicategory.rightUnitor _).symm ≪≫ Bicategory.whiskerLeftIso f η.symm ≪≫
    (Bicategory.associator _ _ _).symm ≪≫ Bicategory.whiskerRightIso e J ≪≫
    Bicategory.associator _ _ _ ≪≫ Bicategory.whiskerLeftIso g η ≪≫ Bicategory.rightUnitor _⟩

/-- An equivalence can be cancelled on the left. -/
private theorem nonempty_iso_of_comp_left {M N L : FinBimodCat k C C} {f g : N ⟶ L} {h : M ⟶ N}
    (hh : h.toFunctor.IsEquivalence) (e : h ≫ f ≅ h ≫ g) : Nonempty (f ≅ g) := by
  obtain ⟨J, -, ⟨η⟩⟩ := exists_inverse_of_isEquivalence h hh
  exact ⟨(Bicategory.leftUnitor _).symm ≪≫ Bicategory.whiskerRightIso η.symm f ≪≫
    Bicategory.associator _ _ _ ≪≫ Bicategory.whiskerLeftIso J e ≪≫
    (Bicategory.associator _ _ _).symm ≪≫ Bicategory.whiskerRightIso η g ≪≫
    Bicategory.leftUnitor _⟩

private theorem existsUnique_corresponds {X Y : P} (f : X ⟶ Y) :
    ∃! g, Corresponds pres pres' f g := by
  obtain ⟨J, hJ, -, ⟨η⟩⟩ := S.exists_inverse (pres'.isEquiv_nameHom (pres.obj Y))
  obtain ⟨g, ⟨e⟩⟩ := pres'.map_surjective (pres'.nameHom (pres.obj X) ≫ pres.map f ≫ J)
    ((pres'.isEquiv_nameHom _).comp ((pres.map_isEquiv f).comp hJ))
  refine ⟨g, ⟨Bicategory.whiskerRightIso e _ ≪≫ Bicategory.associator _ _ _ ≪≫
    Bicategory.whiskerLeftIso _ (Bicategory.associator _ _ _ ≪≫
      Bicategory.whiskerLeftIso _ η ≪≫ Bicategory.rightUnitor _)⟩, ?_⟩
  rintro g' ⟨e'⟩
  refine pres'.map_injective ?_
  exact nonempty_iso_of_comp_right (pres'.isEquiv_nameHom (pres.obj Y)).2
    (e' ≪≫ (Bicategory.whiskerRightIso e _ ≪≫ Bicategory.associator _ _ _ ≪≫
      Bicategory.whiskerLeftIso _ (Bicategory.associator _ _ _ ≪≫
        Bicategory.whiskerLeftIso _ η ≪≫ Bicategory.rightUnitor _)).symm)

private theorem corresponds_id (X : P) : Corresponds pres pres' (𝟙 X) (𝟙 _) := by
  obtain ⟨i⟩ := pres'.map_id (mapObj pres pres' X)
  obtain ⟨i'⟩ := pres.map_id X
  exact ⟨Bicategory.whiskerRightIso i _ ≪≫ Bicategory.leftUnitor _ ≪≫
    (Bicategory.rightUnitor _).symm ≪≫ Bicategory.whiskerLeftIso _ i'.symm⟩

private theorem Corresponds.comp {X Y Z : P} {f : X ⟶ Y} {f₂ : Y ⟶ Z} {g g₂}
    (h : Corresponds pres pres' f g) (h₂ : Corresponds pres pres' f₂ g₂) :
    Corresponds pres pres' (f ≫ f₂) (g ≫ g₂) := by
  obtain ⟨e⟩ := h
  obtain ⟨e₂⟩ := h₂
  obtain ⟨c⟩ := pres.map_comp f f₂
  obtain ⟨c'⟩ := pres'.map_comp g g₂
  exact ⟨Bicategory.whiskerRightIso c' _ ≪≫ Bicategory.associator _ _ _ ≪≫
    Bicategory.whiskerLeftIso _ e₂ ≪≫ (Bicategory.associator _ _ _).symm ≪≫
    Bicategory.whiskerRightIso e _ ≪≫ Bicategory.associator _ _ _ ≪≫
    Bicategory.whiskerLeftIso _ c.symm⟩

variable (pres pres')

/-- The comparison functor. -/
private def comparison : P ⥤ P' where
  obj := mapObj pres pres'
  map f := (existsUnique_corresponds f).exists.choose
  map_id X := (existsUnique_corresponds (𝟙 X)).unique
    (existsUnique_corresponds _).exists.choose_spec (corresponds_id X)
  map_comp f g := (existsUnique_corresponds (f ≫ g)).unique
    (existsUnique_corresponds _).exists.choose_spec
    ((existsUnique_corresponds f).exists.choose_spec.comp
      (existsUnique_corresponds g).exists.choose_spec)

private theorem comparison_spec {X Y : P} (f : X ⟶ Y) :
    Corresponds pres pres' f ((comparison pres pres').map f) :=
  (existsUnique_corresponds f).exists.choose_spec

private theorem isEquivalence_comparison :
    (comparison pres pres').IsEquivalence where
  faithful := ⟨fun {X Y f g} h => pres.map_injective (by
    obtain ⟨e⟩ := comparison_spec pres pres' f
    obtain ⟨e'⟩ := comparison_spec pres pres' g
    exact nonempty_iso_of_comp_left (pres'.isEquiv_nameHom _).2
      (e.symm ≪≫ Bicategory.whiskerRightIso (eqToIso (congrArg pres'.map h)) _ ≪≫ e'))⟩
  full := ⟨fun {X Y} g => by
    obtain ⟨J, hJ, -, ⟨η⟩⟩ := S.exists_inverse (pres'.isEquiv_nameHom (pres.obj X))
    obtain ⟨η'⟩ : Nonempty (pres'.nameHom (pres.obj X) ≫ J ≅ 𝟙 _) := by
      obtain ⟨J', hJ', ⟨a⟩, -⟩ := S.exists_inverse (pres'.isEquiv_nameHom (pres.obj X))
      exact ⟨Bicategory.whiskerLeftIso _ ((Bicategory.rightUnitor J).symm ≪≫
        Bicategory.whiskerLeftIso J a.symm ≪≫ (Bicategory.associator _ _ _).symm ≪≫
        Bicategory.whiskerRightIso η J' ≪≫ Bicategory.leftUnitor _) ≪≫ a⟩
    obtain ⟨f, ⟨e⟩⟩ := pres.map_surjective (J ≫ pres'.map g ≫ pres'.nameHom (pres.obj Y))
      (hJ.comp ((pres'.map_isEquiv g).comp (pres'.isEquiv_nameHom _)))
    refine ⟨f, (existsUnique_corresponds f).unique (comparison_spec pres pres' f) ?_⟩
    exact ⟨((Bicategory.whiskerLeftIso _ e) ≪≫ (Bicategory.associator _ _ _).symm ≪≫
      Bicategory.whiskerRightIso η' _ ≪≫ Bicategory.leftUnitor _).symm⟩⟩
  essSurj := ⟨fun Z => by
    obtain ⟨X, F, hF⟩ := pres.exists_obj (pres'.obj Z)
    obtain ⟨g, -⟩ := pres'.map_surjective (pres'.nameHom (pres.obj X) ≫ F)
      ((pres'.isEquiv_nameHom _).comp hF)
    have := pres'.isCategoricalGroup.toIsGroupoid
    exact ⟨X, ⟨@asIso _ _ _ _ g (IsGroupoid.all_isIso g)⟩⟩⟩

include pres pres' in
/-- **Two categorical groups presented by one closed class are monoidally equivalent.** -/
theorem exists_monoidalEquivalence :
    ∃ e : P ≌ P', Nonempty e.functor.Monoidal := by
  have := pres'.isCategoricalGroup
  have := pres'.isCategoricalGroup.toIsGroupoid
  let F := comparison pres pres'
  have := isEquivalence_comparison pres pres'
  have hN : ∀ X Y : P, ∃ f, pres'.Names (pres.tensor X Y) (pres'.nameHom (pres.obj X))
      (pres'.nameHom (pres.obj Y)) (pres'.nameHom (pres.obj (X ⊗ Y))) f := fun X Y =>
    exists_names (pres.tensor_isComposite X Y) (pres'.isEquiv_nameHom _)
      (pres'.isEquiv_nameHom _) (pres'.isEquiv_nameHom _)
  choose μ₀ hμ using hN
  let μ : ∀ X Y : P, F.obj X ⊗ F.obj Y ⟶ F.obj (X ⊗ Y) := μ₀
  have nat : ∀ {X X' Y Y' : P} (f : X ⟶ X') (g : Y ⟶ Y'),
      (F.map f ⊗ₘ F.map g) ≫ μ X' Y' = μ X Y ≫ F.map (f ⊗ₘ g) := by
    intro X X' Y Y' f g
    obtain ⟨ef⟩ := comparison_spec pres pres' f
    obtain ⟨eg⟩ := comparison_spec pres pres' g
    obtain ⟨efg⟩ := comparison_spec pres pres' (f ⊗ₘ g)
    have h₁ : (pres'.tensor (F.obj X) (F.obj Y)).IsInduced (pres.tensor X' Y')
        (pres'.map (F.map f) ≫ pres'.nameHom _) (pres'.map (F.map g) ≫ pres'.nameHom _)
        (pres'.map (F.map f ⊗ₘ F.map g) ≫ pres'.map (μ X' Y') ≫ pres'.nameHom _) :=
      IsInducedFunctor.comp (pres'.map_tensor _ _) (hμ X' Y')
    have h₂ : (pres'.tensor (F.obj X) (F.obj Y)).IsInduced (pres.tensor X' Y')
        (pres'.nameHom _ ≫ pres.map f) (pres'.nameHom _ ≫ pres.map g)
        ((pres'.map (μ X Y) ≫ pres'.nameHom _) ≫ pres.map (f ⊗ₘ g)) :=
      IsInducedFunctor.comp (hμ X Y) (pres.map_tensor f g)
    obtain ⟨e⟩ := Composite.IsInduced.iso_of_iso h₁ h₂ ef eg
    obtain ⟨c₁⟩ := pres'.map_comp (F.map f ⊗ₘ F.map g) (μ X' Y')
    obtain ⟨c₂⟩ := pres'.map_comp (μ X Y) (F.map (f ⊗ₘ g))
    exact pres'.map_injective (nonempty_iso_of_comp_right (pres'.isEquiv_nameHom _).2
      (Bicategory.whiskerRightIso c₁ _ ≪≫ Bicategory.associator _ _ _ ≪≫ e ≪≫
        Bicategory.associator _ _ _ ≪≫ Bicategory.whiskerLeftIso _ efg.symm ≪≫
        (Bicategory.associator _ _ _).symm ≪≫ Bicategory.whiskerRightIso c₂.symm _))
  have assoc : ∀ X Y Z : P, μ X Y ▷ F.obj Z ≫ μ (X ⊗ Y) Z ≫ F.map (α_ X Y Z).hom =
      (α_ (F.obj X) (F.obj Y) (F.obj Z)).hom ≫ F.obj X ◁ μ Y Z ≫ μ X (Y ⊗ Z) := by
    intro X Y Z
    rw [← tensorHom_id, ← id_tensorHom]
    obtain ⟨i₁⟩ := pres'.map_id (F.obj Z)
    obtain ⟨i₂⟩ := pres'.map_id (F.obj X)
    have h₁ : (pres'.tensor (F.obj X ⊗ F.obj Y) (F.obj Z)).IsInduced (pres.tensor (X ⊗ Y) Z)
        (pres'.map (μ X Y) ≫ pres'.nameHom _) (pres'.nameHom _)
        (pres'.map (μ X Y ⊗ₘ 𝟙 _) ≫ pres'.map (μ (X ⊗ Y) Z) ≫ pres'.nameHom _) :=
      IsInducedFunctor.congr (pres.tensor (X ⊗ Y) Z).isBimoduleBalanced (Iso.refl _)
        (Bicategory.whiskerRightIso i₁ _ ≪≫ Bicategory.leftUnitor _)
        (IsInducedFunctor.comp (pres'.map_tensor _ _) (hμ (X ⊗ Y) Z))
    have h₂ : (pres'.tensor (F.obj X) (F.obj Y ⊗ F.obj Z)).IsInduced (pres.tensor X (Y ⊗ Z))
        (pres'.nameHom _) (pres'.map (μ Y Z) ≫ pres'.nameHom _)
        (pres'.map (𝟙 _ ⊗ₘ μ Y Z) ≫ pres'.map (μ X (Y ⊗ Z)) ≫ pres'.nameHom _) :=
      IsInducedFunctor.congr (pres.tensor X (Y ⊗ Z)).isBimoduleBalanced
        (Bicategory.whiskerRightIso i₂ _ ≪≫ Bicategory.leftUnitor _) (Iso.refl _)
        (IsInducedFunctor.comp (pres'.map_tensor _ _) (hμ X (Y ⊗ Z)))
    obtain ⟨e⟩ := Composite.IsAssociator.nonempty_iso_comp (pres'.map_associator _ _ _)
      (pres.map_associator X Y Z) (hμ X Y) h₁ (hμ Y Z) h₂
    obtain ⟨eα⟩ := comparison_spec pres pres' (α_ X Y Z).hom
    obtain ⟨c₁⟩ := pres'.map_comp (μ (X ⊗ Y) Z) (F.map (α_ X Y Z).hom)
    obtain ⟨c₀⟩ := pres'.map_comp (μ X Y ⊗ₘ 𝟙 _) (μ (X ⊗ Y) Z ≫ F.map (α_ X Y Z).hom)
    obtain ⟨c₂⟩ := pres'.map_comp (α_ (F.obj X) (F.obj Y) (F.obj Z)).hom
      ((𝟙 _ ⊗ₘ μ Y Z) ≫ μ X (Y ⊗ Z))
    obtain ⟨c₃⟩ := pres'.map_comp (𝟙 (F.obj X) ⊗ₘ μ Y Z) (μ X (Y ⊗ Z))
    exact pres'.map_injective (nonempty_iso_of_comp_right (pres'.isEquiv_nameHom _).2
      (Bicategory.whiskerRightIso c₀ _ ≪≫ Bicategory.associator _ _ _ ≪≫
        Bicategory.whiskerLeftIso _ (Bicategory.whiskerRightIso c₁ _ ≪≫
          Bicategory.associator _ _ _ ≪≫ Bicategory.whiskerLeftIso _ eα ≪≫
          (Bicategory.associator _ _ _).symm) ≪≫
        (Bicategory.associator _ _ _).symm ≪≫ e ≪≫
        Bicategory.whiskerLeftIso _ ((Bicategory.associator _ _ _).symm ≪≫
          Bicategory.whiskerRightIso c₃.symm _) ≪≫
        (Bicategory.associator _ _ _).symm ≪≫ Bicategory.whiskerRightIso c₂.symm _))
  obtain ⟨Φ, -⟩ := IsCategoricalGroup.exists_coreMonoidal F (fun X Y => asIso (μ X Y))
    (fun {X Y} f Z => by simpa using nat f (𝟙 Z))
    (fun {X Y} Z f => by simpa using nat (𝟙 Z) f) (fun X Y Z => assoc X Y Z)
  exact ⟨F.asEquivalence, ⟨Φ.toMonoidal⟩⟩

end TensorCat.BimodClass.GroupPresentation

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w v₁ u₁ v₂ u₂

/-- **The Brauer–Picard categorical group is unique**: any two presentations of `BrPic(C)` are
monoidally equivalent. -/
theorem exists_brauerPicard_monoidalEquivalence {k : Type w} [Field k]
    {C : FinTensorCat.{w, w, w + 1} k} {P : Type u₁} [Category.{v₁} P] [MonoidalCategory P]
    {P' : Type u₂} [Category.{v₂} P'] [MonoidalCategory P']
    (pres : BrauerPicardPresentation k C P) (pres' : BrauerPicardPresentation k C P') :
    ∃ e : P ≌ P', Nonempty e.functor.Monoidal :=
  BimodClass.GroupPresentation.exists_monoidalEquivalence pres pres'

end TensorCat

end
