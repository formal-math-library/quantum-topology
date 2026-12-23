import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square.TransportNatural
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.ExchangeNatural
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.TensorFunctor

/-!
# Structure squares against squares

The squares of the associator, of the left unitor, of the braiding and of the exchange commute
with squares in their arguments: the two ways round each cube agree.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory SymmetricMonoidalBicategory HomFunctor

universe w v u

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  {a a' b b' c c' d d' x x' y y' : M} {u : a ⟶ b} {v : a' ⟶ b'} {f : a ⟶ a'} {g : b ⟶ b'}
  {u₂ : c ⟶ d} {v₂ : c' ⟶ d'} {f₂ : c ⟶ c'} {g₂ : d ⟶ d'}
  {u₃ : x ⟶ y} {v₃ : x' ⟶ y'} {f₃ : x ⟶ x'} {g₃ : y ⟶ y'}

/-- The associator squares commute with squares in the three arguments. -/
theorem isCompatible_associatorNat_squares (s : BicatSquare u v f g)
    (t : BicatSquare u₂ v₂ f₂ g₂) (r : BicatSquare u₃ v₃ f₃ g₃) :
    BicatSquare.IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.tensor s t) r) (associatorNat g g₂ g₃))
      (BicatSquare.paste (associatorNat f f₂ f₃) (BicatSquare.tensor s (BicatSquare.tensor t r)))
      (associatorNat u u₂ u₃) (associatorNat v v₂ v₃) := by
  apply BicatSquare.IsNatural.isCompatible_paste
  have h : BicatSquare.IsNatural (associatorNat (f ≫ v) (f₂ ≫ v₂) (f₃ ≫ v₃))
      (associatorNat (u ≫ g) (u₂ ≫ g₂) (u₃ ≫ g₃)) (tensorHom₂ (tensorHom₂ s.hom t.hom) r.hom)
      (tensorHom₂ s.hom (tensorHom₂ t.hom r.hom)) :=
    isTransformation.associatorNat_natural s.hom t.hom r.hom
  rw [isTransformation.associatorNat_comp', isTransformation.associatorNat_comp'] at h
  convert (BicatSquare.isNatural_changeSides _ _ _).trans
    (h.trans (BicatSquare.isNatural_changeSides _ _ _).inv_cells) using 1
  all_goals
    simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Category.assoc,
      PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv,
      Iso.refl_hom, Iso.refl_inv]
    erw [← reassoc_of% (tensorHom₂_comp _ _ _ _), ← reassoc_of% (tensorHom₂_comp _ _ _ _)]
    simp

/-- The exchange squares commute with squares in the three arguments. -/
theorem isCompatible_swapHeadNat_squares (s : BicatSquare u v f g)
    (t : BicatSquare u₂ v₂ f₂ g₂) (r : BicatSquare u₃ v₃ f₃ g₃) :
    BicatSquare.IsCompatible
      (BicatSquare.paste (BicatSquare.tensor s (BicatSquare.tensor t r)) (swapHeadNat g g₂ g₃))
      (BicatSquare.paste (swapHeadNat f f₂ f₃) (BicatSquare.tensor t (BicatSquare.tensor s r)))
      (swapHeadNat u u₂ u₃) (swapHeadNat v v₂ v₃) := by
  apply BicatSquare.IsNatural.isCompatible_paste
  have h := swapHeadNat_natural s.hom t.hom r.hom
  rw [swapHeadNat_comp, swapHeadNat_comp] at h
  convert (BicatSquare.isNatural_changeSides _ _ _).trans
    (h.trans (BicatSquare.isNatural_changeSides _ _ _).inv_cells) using 1
  all_goals
    simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Category.assoc,
      PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv,
      Iso.refl_hom, Iso.refl_inv]
    erw [← reassoc_of% (tensorHom₂_comp _ _ _ _), ← reassoc_of% (tensorHom₂_comp _ _ _ _)]
    simp

/-- The braiding squares commute with squares in the two arguments. -/
theorem isCompatible_braidingNat_squares (s : BicatSquare u v f g)
    (t : BicatSquare u₂ v₂ f₂ g₂) :
    BicatSquare.IsCompatible
      (BicatSquare.paste (BicatSquare.tensor s t) (braidingNat g g₂))
      (BicatSquare.paste (braidingNat f f₂) (BicatSquare.tensor t s))
      (braidingNat u u₂) (braidingNat v v₂) := by
  apply BicatSquare.IsNatural.isCompatible_paste
  have h : BicatSquare.IsNatural (braidingNat (f ≫ v) (f₂ ≫ v₂)) (braidingNat (u ≫ g) (u₂ ≫ g₂))
      (tensorHom₂ s.hom t.hom) (tensorHom₂ t.hom s.hom) :=
    isTransformation.braidingNat_natural s.hom t.hom
  rw [isTransformation.braidingNat_comp', isTransformation.braidingNat_comp'] at h
  convert (BicatSquare.isNatural_changeSides _ _ _).trans
    (h.trans (BicatSquare.isNatural_changeSides _ _ _).inv_cells) using 1
  all_goals simp

/-- The squares of the inverse left unitor commute with squares. -/
theorem isCompatible_leftUnitorNat_mate_squares (s : BicatSquare u v f g) :
    BicatSquare.IsCompatible
      (BicatSquare.paste s (leftUnitorNat g).mate)
      (BicatSquare.paste (leftUnitorNat f).mate
        (BicatSquare.tensor (BicatSquare.id (𝟙 (unit : M))) s))
      (leftUnitorNat u).mate (leftUnitorNat v).mate := by
  apply BicatSquare.IsNatural.isCompatible_paste
  have h₀ : BicatSquare.IsNatural (leftUnitorNat (f ≫ v)).mate (leftUnitorNat (u ≫ g)).mate
      s.hom (tensorHom₂ (𝟙 (𝟙 unit)) s.hom) :=
    BicatSquare.mate_natural _ _ _ _ (isTransformation.leftUnitorNat_natural s.hom)
  rw [isTransformation.leftUnitorNat_comp', isTransformation.leftUnitorNat_comp',
    BicatSquare.mate_changeSides, BicatSquare.mate_changeSides, BicatSquare.mate_comp,
    BicatSquare.mate_comp] at h₀
  convert (BicatSquare.isNatural_changeSides _ _ _).trans
    (h₀.trans (BicatSquare.isNatural_changeSides _ _ _).inv_cells) using 1
  · simp
  · simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Category.assoc,
      PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv,
      Iso.refl_hom, Iso.refl_inv]
    erw [← reassoc_of% (tensorHom₂_comp _ _ _ _), ← reassoc_of% (tensorHom₂_comp _ _ _ _)]
    simp [unitors_equal]

end Canon.SymmetricMonoidalBicategoryData
