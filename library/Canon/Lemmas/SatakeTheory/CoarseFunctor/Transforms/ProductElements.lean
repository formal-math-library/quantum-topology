import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.ProductLifts

/-!
# Elements of products

The prestack of elements of a product of functors of sets is the fibre product of the prestacks of
elements of the factors.

## Main result

* `SatakeTheory.Transforms.exists_isCartesian_prod`
-/

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack

namespace SatakeTheory.Transforms

variable {k : Type u} [CommRing k] {X : ClassicalPrestack k}

/-- **The elements of a product** of functors form a fibre product. -/
theorem exists_isCartesian_prod (F₁ F₂ : X.obj ⥤ Type u) :
    ∃ (t : (elementsPrestack X (FunctorToTypes.prod F₁ F₂)).toBasedCategory ⥤ᵇ
        (elementsPrestack X F₁).toBasedCategory)
      (a : (elementsPrestack X (FunctorToTypes.prod F₁ F₂)).toBasedCategory ⥤ᵇ
        (elementsPrestack X F₂).toBasedCategory),
      IsCartesian t a (elementsProj X F₁) (elementsProj X F₂) ∧
        a.comp (elementsProj X F₂) = elementsProj X (FunctorToTypes.prod F₁ F₂) := by
  let π := CategoryOfElements.π F₂
  let φ : (FunctorToTypes.prod F₁ F₂).Elements ⥤ (π ⋙ F₁).Elements :=
    { obj e := ⟨⟨e.1, e.2.2⟩, e.2.1⟩
      map f := ⟨⟨f.1, congrArg Prod.snd f.2⟩, congrArg Prod.fst f.2⟩ }
  let ψ : (π ⋙ F₁).Elements ⥤ (FunctorToTypes.prod F₁ F₂).Elements :=
    { obj e := ⟨e.1.1, e.2, e.1.2⟩
      map f := ⟨f.1.1, Prod.ext f.2 f.1.2⟩ }
  let i : nerve (π ⋙ F₁).Elements ≅ nerve (FunctorToTypes.prod F₁ F₂).Elements :=
    ⟨nerveMap ψ, nerveMap φ, rfl, rfl⟩
  exact ⟨⟨CategoryOfElements.map FunctorToTypes.prod.fst, rfl⟩,
    ⟨CategoryOfElements.map FunctorToTypes.prod.snd, rfl⟩,
    (InfinityCat.isPullback_nerve_elementsBaseMap π F₁).flip.of_iso i (Iso.refl _) (Iso.refl _)
      (Iso.refl _) rfl rfl rfl rfl, rfl⟩

end SatakeTheory.Transforms
