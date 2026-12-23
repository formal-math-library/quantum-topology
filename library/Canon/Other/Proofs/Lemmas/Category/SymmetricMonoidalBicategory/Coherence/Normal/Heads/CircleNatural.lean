import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.ElbowExchangeNatural
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.RemovesAppend

/-!
# A circle commutes with what follows it

The cell that removes an inserted pair at once is natural in the 1-morphism that follows. The two
interchanges of the elbows with a 1-morphism carry it past a circle.

## Main definitions

* `circleHeadNat`: a circle at the head commutes with a 1-morphism.

## Main results

* `circleHeadNat_comp`, `circleHeadNat_natural`: composites and 2-cells.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory SymmetricMonoidalBicategory

universe w v u

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a b z z' : M}

/-- A pair inserted and removed at the head commutes with what follows. -/
def circleHeadNat (e : tensorObj a b ⟶ unit) (c : unit ⟶ tensorObj a b) (h : z ⟶ z') :
    h ≫ coevHead c z' ≫ evHead e z' ≅ (coevHead c z ≫ evHead e z) ≫ h :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso (coevHeadNat c h) _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ (evHeadNat e h) ≪≫ (α_ _ _ _).symm

/-- A circle passes a composite in two steps. -/
theorem circleHeadNat_comp {z₀ : M} (e : tensorObj a b ⟶ unit) (c : unit ⟶ tensorObj a b)
    (u : z₀ ⟶ z) (h : z ⟶ z') :
    circleHeadNat e c (u ≫ h) =
      α_ _ _ _ ≪≫ whiskerLeftIso u (circleHeadNat e c h) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (circleHeadNat e c u) h ≪≫ α_ _ _ _ := by
  have h := congrArg Iso.hom (circle_trans
    (tensorComp (𝟙 a) (tensorHom (𝟙 b) u) (𝟙 a) (tensorHom (𝟙 b) h) ≪≫
      tensorIso (λ_ (𝟙 a)) (compTensorLeft b u h))
    (coevHeadNat c u) (coevHeadNat c h) (evHeadNat e u) (evHeadNat e h) (Iso.refl _))
  simp only [circleHeadNat, coevHeadNat_comp, evHeadNat_comp]
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.refl_hom,
    id_whiskerRight, Category.comp_id] at h ⊢
  exact h

/-- A circle passes a 2-cell naturally. -/
theorem circleHeadNat_natural (e : tensorObj a b ⟶ unit) (c : unit ⟶ tensorObj a b)
    {h h' : z ⟶ z'} (η : h ⟶ h') :
    η ▷ (coevHead c z' ≫ evHead e z') ≫ (circleHeadNat e c h').hom =
      (circleHeadNat e c h).hom ≫ (coevHead c z ≫ evHead e z) ◁ η := by
  have h₁ := coevHeadNat_natural c η
  have h₂ := evHeadNat_natural e η
  simp only [BicatSquare.IsNatural] at h₁ h₂
  simp only [circleHeadNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Category.assoc]
  rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, h₁,
    comp_whiskerRight_assoc, associator_naturality_middle_assoc,
    ← Bicategory.whiskerLeft_comp_assoc, h₂, Bicategory.whiskerLeft_comp_assoc,
    associator_inv_naturality_right]

end Canon.SymmetricMonoidalBicategoryData
