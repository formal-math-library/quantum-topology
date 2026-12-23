import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Passage.Basic
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.SlideTwice.Squares

/-!
# A factor passes a tensored 1-morphism

A factor passes `f ⊗ 1` by the naturality of exchanges. These passages are natural in `f` and
respect composites and identities.

## Main definitions

* `passMap`: the passage.

## Main results

* `isNatural_passMap_comp`, `isNatural_passMap_id`: passages respect composites and identities.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategory BicatSquare

universe w v u

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {p q r : M}

/-- A factor passes a 1-morphism tensored with what follows. -/
abbrev passMap (f : p ⟶ q) (x z : M) :
    BicatSquare (swapHead x p z) (swapHead x q z) (tensorHom (𝟙 x) (tensorHom f (𝟙 z)))
      (tensorHom f (𝟙 (tensorObj x z))) :=
  (swapElbowSquare f x z).symm

/-- The passage as the square of exchanges with an identity contracted. -/
theorem passMap_eq (f : p ⟶ q) (x z : M) :
    passMap f x z = changeSides (Iso.refl _) (tensorIso (Iso.refl f) (tensorId x z))
      (swapHeadNat (𝟙 x) f (𝟙 z)) := by
  ext
  simp [passMap, swapElbowSquare]

/-- Passages are natural in the 1-morphism. -/
theorem isNatural_passMap {f g : p ⟶ q} (η : f ⟶ g) (x z : M) :
    IsNatural (passMap f x z) (passMap g x z)
      (tensorHom₂ (𝟙 (𝟙 x)) (tensorHom₂ η (𝟙 (𝟙 z)))) (tensorHom₂ η (𝟙 (𝟙 (tensorObj x z)))) := by
  rw [passMap_eq, passMap_eq]
  refine (swapHeadNat_natural (𝟙 (𝟙 x)) η (𝟙 (𝟙 z))).changeSides (by simp) ?_
  simp
  erw [← tensor.map₂_comp, ← tensor.map₂_comp]
  simp [HomFunctor.tensorHom₂_id]

/-- The passage of a composite is the composite of the passages. -/
theorem isNatural_passMap_comp (f : p ⟶ q) (g : q ⟶ r) (x z : M) :
    IsNatural (passComp (passMap f x z) (passMap g x z)) (passMap (f ≫ g) x z)
      (tensorHom₂ (𝟙 (𝟙 x)) (compTensorRight f g z).hom)
      (compTensorRight f g (tensorObj x z)).hom := by
  simp only [passMap_eq, passComp, comp_changeSides_left, comp_changeSides_right,
    changeSides_changeSides]
  have h₀ := (isNatural_changeSides ((swapHeadNat (𝟙 x) f (𝟙 z)).comp
      (swapHeadNat (𝟙 x) g (𝟙 z)))
    (tensorComp (𝟙 x) (tensorHom f (𝟙 z)) (𝟙 x) (tensorHom g (𝟙 z)) ≪≫
      tensorIso (Iso.refl _) (tensorComp f (𝟙 z) g (𝟙 z)))
    (tensorComp f (tensorHom (𝟙 x) (𝟙 z)) g (tensorHom (𝟙 x) (𝟙 z)) ≪≫
      tensorIso (Iso.refl _) (tensorComp (𝟙 x) (𝟙 z) (𝟙 x) (𝟙 z))))
  rw [← swapHeadNat_comp] at h₀
  have h := h₀.trans (swapHeadNat_natural (λ_ (𝟙 x)).hom (𝟙 (f ≫ g)) (λ_ (𝟙 z)).hom)
  refine h.changeSides ?_ ?_
  · simp
    erw [← tensor.map₂_comp, ← tensor.map₂_comp]
    simp
  · have k₁ := HomFunctor.tensorComp_natural (𝟙 f) (tensorId x z).hom (𝟙 g) (tensorId x z).hom
    have k₂ : tensorHom₂ (ρ_ (𝟙 x)).hom (ρ_ (𝟙 z)).hom =
        (tensorComp (𝟙 x) (𝟙 z) (𝟙 x) (𝟙 z)).inv ≫
          tensorHom (𝟙 x) (𝟙 z) ◁ (tensorId x z).hom ≫ (ρ_ _).hom :=
      tensor.map₂_right_unitor (𝟙 x ×ₘ 𝟙 z : (x, z) ⟶ (x, z))
    simp [k₂] at k₁ ⊢
    rw [whisker_exchange_assoc]
    erw [reassoc_of% k₁, ← tensor.map₂_comp, ← tensor.map₂_comp]
    simp
    erw [← tensor.map₂_comp]
    simp
    congr 2
    rw [← leftUnitor_naturality, ← rightUnitor_naturality, whisker_exchange_assoc, unitors_equal]

/-- The passage of an identity is empty. -/
theorem isNatural_passMap_id (x z : M) :
    IsNatural (passMap (𝟙 p) x z) (passId (swapHead x p z))
      (tensorHom₂ (𝟙 (𝟙 x)) (tensorId p z).hom) (tensorId p (tensorObj x z)).hom := by
  rw [passMap_eq, swapHeadNat_id, changeSides_changeSides]
  refine (isNatural_refl _).changeSides ?_ ?_
  · simp
    erw [← tensor.map₂_comp]
    simp
    exact (congrArg (_ ≫ ·) (tensor.map₂_id _)).trans (Category.comp_id _)
  · simp

end Canon.SymmetricMonoidalBicategoryData
