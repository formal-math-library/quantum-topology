import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory.Transformation
import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square.Natural

/-!
# Naturality of cells at the structure 1-morphisms

Let `θ` and `θ'` be symmetric monoidal transformations and `m` a family of 2-cells between their
components which is compatible with the 2-cells `Π` and `M`. Then `m` is natural at identities,
associators, unitors and braidings, and the 1-morphisms at which it is natural are closed under
composition, tensor products, invertible 2-cells and inverses up to invertible 2-cells.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

namespace Canon.SymmetricMonoidalTransformation

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategoryData

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] [SymmetricMonoidalBicategoryData B]
  {C : Type u₂} [Bicategory.{w₂, v₂} C]

section

variable [SymmetricMonoidalBicategoryData C] {H K : SymmetricMonoidalHomomorphism B C}
  (θ : SymmetricMonoidalTransformation H K)

/-- The naturality square of a transformation, with the images of the 1-morphism as the sides
along which components vary. -/
abbrev square {a b : B} (f : a ⟶ b) :
    BicatSquare (H.map f) (K.map f) (θ.app a) (θ.app b) :=
  (θ.naturality f).symm

/-- The square at an identity is compatible with an identity square. -/
theorem isCompatible_square_id (a : B) :
    BicatSquare.IsCompatible (θ.square (𝟙 a)) (BicatSquare.id (θ.app a)) (H.mapId a)
      (K.mapId a) := by
  simp only [BicatSquare.IsCompatible, Iso.trans_hom, Iso.symm_hom]
  rw [Iso.eq_inv_comp, reassoc_of% (θ.naturality_id a)]
  simp

/-- The square at a composite is compatible with the pasted squares. -/
theorem isCompatible_square_comp {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    BicatSquare.IsCompatible (θ.square (f ≫ g))
      (BicatSquare.paste (θ.square f) (θ.square g)) (H.mapComp f g) (K.mapComp f g) := by
  simp only [BicatSquare.IsCompatible, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  rw [Iso.eq_inv_comp, reassoc_of% (θ.naturality_comp f g)]
  simp

/-- The squares at two 1-morphisms are compatible along an invertible 2-cell between them. -/
theorem isCompatible_square_map₂ {a b : B} {f g : a ⟶ b} (η : f ≅ g) :
    BicatSquare.IsCompatible (θ.square f) (θ.square g) (H.map₂Iso η) (K.map₂Iso η) := by
  simp only [BicatSquare.IsCompatible, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom]
  rw [Iso.eq_inv_comp, ← reassoc_of% (θ.naturality_naturality η.hom), Iso.hom_inv_id,
    Category.comp_id]

end

/-- A family of 2-cells between the components of two transformations is natural at a 1-morphism
when it commutes with their naturality squares there. -/
def IsNaturalAt [SymmetricMonoidalBicategoryData C] {H K : SymmetricMonoidalHomomorphism B C}
    (θ θ' : SymmetricMonoidalTransformation H K) (m : ∀ a, θ.app a ⟶ θ'.app a) {a b : B}
    (f : a ⟶ b) : Prop :=
  BicatSquare.IsNatural (θ.square f) (θ'.square f) (m a) (m b)

/-- A family of 2-cells is compatible with the 2-cells `Π` and `M` of two transformations. -/
structure IsStructureCompatible [SymmetricMonoidalBicategoryData C]
    {H K : SymmetricMonoidalHomomorphism B C} (θ θ' : SymmetricMonoidalTransformation H K)
    (m : ∀ a, θ.app a ⟶ θ'.app a) : Prop where
  /-- Compatibility with `Π`. -/
  tensor : ∀ a b : B, BicatSquare.IsNatural (θ.tensorCell a b) (θ'.tensorCell a b)
    (tensorHom₂ (m a) (m b)) (m (tensorObj a b))
  /-- Compatibility with `M`. -/
  unit : BicatSquare.IsNatural θ.unitSquare θ'.unitSquare (𝟙 (𝟙 unit)) (m unit)

variable [SymmetricMonoidalBicategory C] {H K : SymmetricMonoidalHomomorphism B C}
  {θ θ' : SymmetricMonoidalTransformation H K} {m : ∀ a, θ.app a ⟶ θ'.app a}

/-- Naturality at `f` is the equation of a modification at `f`. -/
theorem isNaturalAt_iff {a b : B} (f : a ⟶ b) :
    IsNaturalAt θ θ' m f ↔
      H.map f ◁ m b ≫ (θ'.naturality f).hom = (θ.naturality f).hom ≫ m a ▷ K.map f :=
  BicatSquare.isNatural_symm_iff

/-- Every family is natural at identities. -/
theorem isNaturalAt_id (a : B) : IsNaturalAt θ θ' m (𝟙 a) :=
  (BicatSquare.isNatural_id (m a)).congr (θ.isCompatible_square_id a).symm
    (θ'.isCompatible_square_id a).symm

/-- Naturality is closed under composition. -/
theorem IsNaturalAt.comp {a b c : B} {f : a ⟶ b} {g : b ⟶ c} (hf : IsNaturalAt θ θ' m f)
    (hg : IsNaturalAt θ θ' m g) : IsNaturalAt θ θ' m (f ≫ g) :=
  (hf.paste hg).congr (θ.isCompatible_square_comp f g).symm
    (θ'.isCompatible_square_comp f g).symm

/-- Naturality is carried along invertible 2-cells. -/
theorem IsNaturalAt.of_iso {a b : B} {f g : a ⟶ b} (η : f ≅ g) (hf : IsNaturalAt θ θ' m f) :
    IsNaturalAt θ θ' m g :=
  BicatSquare.IsNatural.congr (θ.isCompatible_square_map₂ η) (θ'.isCompatible_square_map₂ η) hf

/-- Naturality passes to an inverse up to invertible 2-cells. -/
theorem IsNaturalAt.inverse {a b : B} {f : a ⟶ b} {g : b ⟶ a} (hf : IsNaturalAt θ θ' m f)
    (i : WeakInverse f g) : IsNaturalAt θ θ' m g := by
  have h := (isNaturalAt_id (θ := θ) (θ' := θ') (m := m) a).of_iso i.unit
  exact BicatSquare.IsNatural.of_paste_left
    ((H.mapComp g f).symm ≪≫ H.map₂Iso i.counit ≪≫ H.mapId b) hf
    (BicatSquare.IsNatural.congr (θ.isCompatible_square_comp f g)
      (θ'.isCompatible_square_comp f g) h)

variable (hm : IsStructureCompatible θ θ' m)
include hm

/-- Naturality is closed under tensor products. -/
theorem IsNaturalAt.tensor {a a' b b' : B} {f : a ⟶ a'} {g : b ⟶ b'}
    (hf : IsNaturalAt θ θ' m f) (hg : IsNaturalAt θ θ' m g) :
    IsNaturalAt θ θ' m (tensorHom f g) := by
  have e := (θ.tensorCell_natural f g).isNatural_symm
  have e' := (θ'.tensorCell_natural f g).isNatural_symm
  rw [BicatSquare.paste_symm, BicatSquare.paste_symm, BicatSquare.tensor_symm] at e e'
  have hA := (BicatSquare.IsNatural.tensor hf hg).comp
    (BicatSquare.isNatural_refl (K.tensorComparisonNat f g).symm)
  simp only [whiskerLeft_id, Category.comp_id] at hA
  have h := e.inv_cells.trans (hA.trans e')
  have hT : ∀ x y : B, (θ.tensorCell x y).inv ≫ tensorHom₂ (m x) (m y) ▷
      (K.tensorComparison x y).hom ≫ (θ'.tensorCell x y).hom =
        (H.tensorComparison x y).hom ◁ m (tensorObj x y) := fun x y => by
    rw [hm.tensor x y, Iso.inv_hom_id_assoc]
  rw [hT, hT] at h
  exact h.of_comp_left (H.tensorComparison a b).counit

/-- A compatible family is natural at associators. -/
theorem isNaturalAt_associator (a b c : B) : IsNaturalAt θ θ' m (associator a b c).hom := by
  have h₀ : BicatSquare.IsNatural (associatorNat (θ.app a) (θ.app b) (θ.app c))
      (associatorNat (θ'.app a) (θ'.app b) (θ'.app c)) (tensorHom₂ (tensorHom₂ (m a) (m b)) (m c))
      (tensorHom₂ (m a) (tensorHom₂ (m b) (m c))) :=
    SymmetricMonoidalBicategory.isTransformation.associatorNat_natural (m a) (m b) (m c)
  exact BicatSquare.IsNatural.of_paste_left (H.tensorComparison (tensorObj a b) c).counit
    (hm.tensor (tensorObj a b) c)
    (BicatSquare.IsNatural.of_paste_left
      ((WeakInverse.ofEquivalence (H.tensorComparison a b)).tensorRight (H.obj c)).counit
      ((hm.tensor a b).tensor (BicatSquare.isNatural_id (m c)))
      ((h₀.paste (((BicatSquare.isNatural_id (m a)).tensor (hm.tensor b c)).paste
        (hm.tensor a (tensorObj b c)))).congr (θ.mbta1 a b c) (θ'.mbta1 a b c)))

/-- A compatible family is natural at left unitors. -/
theorem isNaturalAt_leftUnitor (a : B) : IsNaturalAt θ θ' m (leftUnitor a).hom := by
  have h₀ : BicatSquare.IsNatural (leftUnitorNat (θ.app a)) (leftUnitorNat (θ'.app a))
      (tensorHom₂ (𝟙 (𝟙 unit)) (m a)) (m a) :=
    SymmetricMonoidalBicategory.isTransformation.leftUnitorNat_natural (m a)
  exact BicatSquare.IsNatural.of_paste_left (H.tensorComparison unit a).counit (hm.tensor unit a)
    (BicatSquare.IsNatural.of_paste_left
      ((WeakInverse.ofEquivalence H.unitComparison).tensorRight (H.obj a)).counit
      (hm.unit.tensor (BicatSquare.isNatural_id (m a)))
      (h₀.congr (θ.mbta2 a).symm (θ'.mbta2 a).symm))

/-- A compatible family is natural at right unitors. -/
theorem isNaturalAt_rightUnitor (a : B) : IsNaturalAt θ θ' m (rightUnitor a).hom := by
  have h₀ : BicatSquare.IsNatural (rightUnitorNat (θ.app a)) (rightUnitorNat (θ'.app a))
      (m a) (tensorHom₂ (m a) (𝟙 (𝟙 unit))) :=
    SymmetricMonoidalBicategory.isTransformation.rightUnitorNat_natural (m a)
  exact (h₀.paste (((BicatSquare.isNatural_id (m a)).tensor hm.unit).paste
    (hm.tensor a unit))).congr (θ.mbta3 a).symm (θ'.mbta3 a).symm

/-- A compatible family is natural at braidings. -/
theorem isNaturalAt_braiding (a b : B) : IsNaturalAt θ θ' m (braiding a b) := by
  have h₀ : BicatSquare.IsNatural (braidingNat (θ.app a) (θ.app b))
      (braidingNat (θ'.app a) (θ'.app b)) (tensorHom₂ (m a) (m b)) (tensorHom₂ (m b) (m a)) :=
    SymmetricMonoidalBicategory.isTransformation.braidingNat_natural (m a) (m b)
  exact BicatSquare.IsNatural.of_paste_left (H.tensorComparison a b).counit (hm.tensor a b)
    ((h₀.paste (hm.tensor b a)).congr (θ.bta1 a b).symm (θ'.bta1 a b).symm)

end Canon.SymmetricMonoidalTransformation
