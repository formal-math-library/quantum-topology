import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square.Cubes
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.ExchangeComposites
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Passage.Basic
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.Slide

/-!
# A factor passes 1-morphisms behind another factor

A factor passes `y ⊗ f` by exchanging with `y` and passing `f` behind it. This respects 2-cells,
composites and identities.

## Main definitions

* `BicatSquare.passUnder`: a passage behind another factor.
-/

namespace Canon.BicatSquare

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategoryData
open SymmetricMonoidalBicategory

universe w v u

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {x p q r : M}
  {p' q' r' : M} {i : tensorObj x p ⟶ p'} {j : tensorObj x q ⟶ q'} {k : tensorObj x r ⟶ r'}
  {f f₁ : p ⟶ q} {g g₁ : p' ⟶ q'} {f' : q ⟶ r} {g' : q' ⟶ r'}

/-- A passage behind a factor. -/
abbrev passUnder (y : M) (s : BicatSquare i j (tensorHom (𝟙 x) f) g) :
    BicatSquare (swapHead x y p ≫ tensorHom (𝟙 y) i) (swapHead x y q ≫ tensorHom (𝟙 y) j)
      (tensorHom (𝟙 x) (tensorHom (𝟙 y) f)) (tensorHom (𝟙 y) g) :=
  paste (swapHeadNat (𝟙 x) (𝟙 y) f) (tensor (BicatSquare.id (𝟙 y)) s)

/-- Natural passages are natural behind a factor. -/
theorem IsNatural.passUnder {s : BicatSquare i j (tensorHom (𝟙 x) f) g}
    {s₁ : BicatSquare i j (tensorHom (𝟙 x) f₁) g₁} {η : f ⟶ f₁} {η' : g ⟶ g₁} (y : M)
    (h : IsNatural s s₁ (tensorHom₂ (𝟙 (𝟙 x)) η) η') :
    IsNatural (BicatSquare.passUnder y s) (BicatSquare.passUnder y s₁)
      (tensorHom₂ (𝟙 (𝟙 x)) (tensorHom₂ (𝟙 (𝟙 y)) η)) (tensorHom₂ (𝟙 (𝟙 y)) η') :=
  (swapHeadNat_natural _ _ η).paste ((isNatural_id (𝟙 (𝟙 y))).tensor h)

/-- A composite of passages behind a factor. -/
theorem isNatural_passUnder_comp (y : M) (s : BicatSquare i j (tensorHom (𝟙 x) f) g)
    (s' : BicatSquare j k (tensorHom (𝟙 x) f') g') :
    IsNatural (passComp (passUnder y s) (passUnder y s')) (passUnder y (passComp s s'))
      (tensorHom₂ (𝟙 (𝟙 x)) (compTensorLeft y f f').hom) (compTensorLeft y g g').hom := by
  have hN := (swapHeadNat_symm_paste x y f f').isNatural_symm
  rw [paste_symm] at hN
  simp only [Iso.symm_symm_eq] at hN
  have h₁ := isNatural_changeSides
    ((tensor (BicatSquare.id (𝟙 y)) s).comp (tensor (BicatSquare.id (𝟙 y)) s'))
    (tensorComp (𝟙 y) (tensorHom (𝟙 x) f) (𝟙 y) (tensorHom (𝟙 x) f'))
    (tensorComp (𝟙 y) g (𝟙 y) g')
  rw [← tensor_comp, BicatSquare.id_comp] at h₁
  have h₂ := (isNatural_id (λ_ (𝟙 y)).hom).tensor
    (isNatural_changeSides (s.comp s') (compTensorLeft x f f') (Iso.refl _))
  have hT := h₁.trans h₂
  have hp : (tensorComp (𝟙 y) (tensorHom (𝟙 x) f) (𝟙 y) (tensorHom (𝟙 x) f')).hom ≫
      tensorHom₂ (λ_ (𝟙 y)).hom (compTensorLeft x f f').hom =
        (compTensorLeftTwice y x f f').hom := by
    simp
    erw [← SymmetricMonoidalBicategoryData.tensor.map₂_comp]
    simp
  rw [hp] at hT
  have h := hN.paste hT
  rw [comp_paste] at h
  convert (isNatural_changeSides _ (compTensorLeft x _ _) (Iso.refl _)).inv_cells.trans h using 1
  · simp
    erw [← SymmetricMonoidalBicategoryData.tensor.map₂_comp_assoc]
    simp
    exact ((congrArg (· ≫ _) (SymmetricMonoidalBicategoryData.tensor.map₂_id _)).trans
      (Category.id_comp _)).symm
  · simp

/-- An empty passage behind a factor. -/
theorem isNatural_passUnder_id (y : M) (i : tensorObj x p ⟶ p') :
    IsNatural (passUnder y (passId i)) (passId (swapHead x y p ≫ tensorHom (𝟙 y) i))
      (tensorHom₂ (𝟙 (𝟙 x)) (tensorId y p).hom) (tensorId y p').hom := by
  have h₀ : tensor (BicatSquare.id (𝟙 y))
      (BicatSquare.changeSides (tensorId x p).symm (Iso.refl _) (idSides i)) =
    BicatSquare.changeSides
      ((tensorId y (tensorObj x p)).symm ≪≫ tensorIso (Iso.refl _) (tensorId x p).symm)
      (tensorId y p').symm (idSides (tensorHom (𝟙 y) i)) := by
    rw [BicatSquare.id_id, ← changeSides_refl (idSides (𝟙 y)), tensor_changeSides, tensor_idSides,
      changeSides_changeSides]
    congr 1
    ext
    simp
    exact (congrArg (_ ≫ ·) (SymmetricMonoidalBicategoryData.tensor.map₂_id _)).trans
      (Category.comp_id _)
  simp only [passUnder]
  rw [h₀, swapHeadNat_id, paste_changeSides_idSides]
  · refine (isNatural_refl _).changeSides ?_ (by simp)
    simp
    erw [← SymmetricMonoidalBicategoryData.tensor.map₂_comp]
    simp
    exact (congrArg (_ ≫ ·) (SymmetricMonoidalBicategoryData.tensor.map₂_id _)).trans
      (Category.comp_id _)
  · ext
    simp

end Canon.BicatSquare
