import Canon.Other.Proofs.Category.Biequivalence
import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory.FunctorBicategory
import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square.Inverts

/-!
# Transformations with invertible components are equivalences

A symmetric monoidal transformation all whose components have weak inverses has an inverse
transformation: the squares and the cells `Π` and `M` are the squares on the inverses, and each
equation is the exchanged equation of the transformation. So it is an internal equivalence in the
bicategory of homomorphisms.

## Main results

* `SymmetricMonoidalTransformation.inverse`: the inverse transformation.
* `SymmetricMonoidalTransformation.isInternalEquivalence_of_components`: such a transformation is
  an internal equivalence in the bicategory of homomorphisms.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

namespace Canon.SymmetricMonoidalTransformation

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategoryData BicatSquare

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] [SymmetricMonoidalBicategoryData B]
  {C : Type u₂} [Bicategory.{w₂, v₂} C] [SymmetricMonoidalBicategory C]
  {H K : SymmetricMonoidalHomomorphism B C} (θ : SymmetricMonoidalTransformation H K)
  {g : ∀ a, K.obj a ⟶ H.obj a} (i : ∀ a, WeakInverse (θ.app a) (g a))

/-- The square of the inverse transformation. -/
abbrev inverseNaturality {a b : B} (f : a ⟶ b) : BicatSquare (g a) (g b) (K.map f) (H.map f) :=
  invertSides (θ.naturality f) (i a) (i b)

/-- The transpose of the cell `Π` of the inverse transformation. -/
abbrev inverseTensorSquare (a b : B) :
    BicatSquare (tensorHom (g a) (g b)) (g (tensorObj a b))
      (K.tensorComparison a b).hom (H.tensorComparison a b).hom :=
  invertSides (θ.tensorCell a b).symm ((i a).tensor (i b)) (i (tensorObj a b))

/-- The transpose of the cell `M` of the inverse transformation, as a square. -/
abbrev inverseUnitSquare :
    BicatSquare (𝟙 (unit : C)) (g unit) K.unitComparison.hom H.unitComparison.hom :=
  invertSides θ.unitSquare.symm (WeakInverse.id (unit : C)) (i unit)

/-- The transposed `Π` and its inverse invert each other along the cancellations. -/
theorem inverts_tensorCell (a b : B) :
    Inverts (θ.tensorCell a b).symm (inverseTensorSquare θ i a b)
      (tensorCancel (i a).unit.symm (i b).unit.symm) (i (tensorObj a b)).unit.symm := by
  convert inverts_invertSides (θ.tensorCell a b).symm ((i a).tensor (i b)) (i (tensorObj a b))
    using 1
  simp [tensorCancel, tensorIso_symm]

/-- The transposed `M` and its inverse invert each other along the cancellations. -/
theorem inverts_unitCell :
    Inverts θ.unitSquare.symm (inverseUnitSquare θ i) (λ_ (𝟙 (unit : C))) (i unit).unit.symm := by
  convert inverts_invertSides θ.unitSquare.symm (WeakInverse.id (unit : C)) (i unit) using 1
  rfl

/-- The data of the inverse transformation. -/
abbrev inverseData : SymmetricMonoidalTransformationData K.toSymmetricMonoidalHomomorphismData
    H.toSymmetricMonoidalHomomorphismData where
  app := g
  naturality f := inverseNaturality θ i f
  naturality_naturality {a b f f₁} η := by
    have h : IsNatural (θ.naturality f) (θ.naturality f₁) (H.map₂ η) (K.map₂ η) :=
      θ.naturality_naturality η
    exact h.of_inverts (i a).counit (inverts_invertSides _ _ _) (inverts_invertSides _ _ _)
  naturality_id a := by
    have h : IsNatural (θ.naturality (𝟙 a)) (idSides (θ.app a)) (H.mapId a).hom (K.mapId a).hom :=
        by
      have e := θ.naturality_id a
      simp only [IsNatural, Iso.trans_hom, Iso.symm_hom]
      exact e.symm
    have h' := h.of_inverts (i a).counit (inverts_invertSides _ (i a) (i a))
      (inverts_idSides (i a).unit.symm)
    simp only [IsNatural, Iso.trans_hom, Iso.symm_hom] at h'
    exact h'.symm
  naturality_comp {a b c} f f' := by
    have h : IsNatural (θ.naturality (f ≫ f'))
        (BicatSquare.comp (θ.naturality f) (θ.naturality f'))
        (H.mapComp f f').hom (K.mapComp f f').hom := by
      have e := θ.naturality_comp f f'
      simp only [IsNatural, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
      exact e.symm
    have h' := h.of_inverts (i a).counit (inverts_invertSides _ (i a) (i c))
      ((inverts_invertSides (θ.naturality f) (i a) (i b)).comp
        (inverts_invertSides (θ.naturality f') (i b) (i c)))
    simp only [IsNatural, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
      at h'
    exact h'.symm
  tensorCell a b := (inverseTensorSquare θ i a b).symm
  unitCell := ((λ_ _).symm ≪≫ (inverseUnitSquare θ i).symm).symm
  tensorCell_natural {a a' b b'} f f' := by
    have hμ (x x' : B) (k : x ⟶ x') := inverts_invertSides (θ.naturality k) (i x) (i x')
    have h₁ : IsCompatible
        (BicatSquare.paste (BicatSquare.tensor (θ.naturality f) (θ.naturality f'))
        (BicatSquare.tensor (inverseNaturality θ i f) (inverseNaturality θ i f')))
        (BicatSquare.id (tensorHom (H.map f) (H.map f')))
        ((i a).tensor (i b)).unit.symm ((i a').tensor (i b')).unit.symm := by
      have h₀ := (hμ _ _ f).tensor (hμ _ _ f')
      convert h₀ using 1
      simp [Inverts, tensorCancel, tensorIso_symm]
    exact (IsCompatible.invertSides (θ.tensorCell_natural f f').symm h₁
      (hμ _ _ (tensorHom f f'))).symm

/-- The unit square of the inverse transformation, transposed. -/
theorem inverseData_unitSquare_symm :
    (inverseData θ i).unitSquare.symm = inverseUnitSquare θ i := by
  ext; simp

/-- The inverse of a transformation with invertible components. -/
def inverse : SymmetricMonoidalTransformation K H where
  toSymmetricMonoidalTransformationData := inverseData θ i
  mbta1 a b c := by
    have hT := SymmetricMonoidalBicategory.isTransformation (B := C)
    have hA := (inverts_associatorNat hT (i a).unit.symm (i b).unit.symm (i c).unit.symm).comp
      (((inverts_idSides (i a).unit.symm).tensor (inverts_tensorCell θ i b c)).comp
        (inverts_tensorCell θ i a (tensorObj b c)))
    have hB := ((inverts_tensorCell θ i a b).tensor (inverts_idSides (i c).unit.symm)).comp
      ((inverts_tensorCell θ i (tensorObj a b) c).comp (inverts_invertSides
        (θ.naturality (SymmetricMonoidalBicategoryData.associator a b c).hom) (i _) (i _)))
    have e : BicatSquare.IsCompatible _ _ _ _ := θ.mbta1 a b c
    have h := e.isNatural_symm
    simp only [paste_symm, tensor_symm, id_symm, Iso.symm_symm_eq] at h
    have h' := h.of_inverts
      ((((i a).tensor (i b)).tensor (i c)).counit) hA hB
    refine isNatural_symm_iff.1 ?_
    simp only [paste_symm, tensor_symm, id_symm, Iso.symm_symm_eq]
    exact h'
  mbta2 a := by
    have hT := SymmetricMonoidalBicategory.isTransformation (B := C)
    have hA := ((inverts_unitCell θ i).tensor (inverts_idSides (i a).unit.symm)).comp
      ((inverts_tensorCell θ i unit a).comp (inverts_invertSides
        (θ.naturality (SymmetricMonoidalBicategoryData.leftUnitor a).hom) (i _) (i _)))
    have hB := inverts_leftUnitorNat hT (i a).unit.symm
    have e : BicatSquare.IsCompatible _ _ _ _ := θ.mbta2 a
    have h := e.isNatural_symm
    simp only [paste_symm, tensor_symm, id_symm, Iso.symm_symm_eq] at h
    have h' := h.of_inverts
      ((WeakInverse.id (unit : C)).tensor (i a)).counit hA hB
    refine isNatural_symm_iff.1 ?_
    simp only [paste_symm, tensor_symm, id_symm, Iso.symm_symm_eq, inverseData_unitSquare_symm]
    exact h'
  mbta3 a := by
    have hT := SymmetricMonoidalBicategory.isTransformation (B := C)
    have hA := inverts_invertSides
      (θ.naturality (SymmetricMonoidalBicategoryData.rightUnitor a).hom) (i _) (i _)
    have hB := (inverts_rightUnitorNat hT (i a).unit.symm).comp
      (((inverts_idSides (i a).unit.symm).tensor (inverts_unitCell θ i)).comp
        (inverts_tensorCell θ i a unit))
    have e : BicatSquare.IsCompatible _ _ _ _ := θ.mbta3 a
    have h := e.isNatural_symm
    simp only [paste_symm, tensor_symm, id_symm, Iso.symm_symm_eq] at h
    have h' := h.of_inverts (i a).counit hA hB
    refine isNatural_symm_iff.1 ?_
    simp only [paste_symm, tensor_symm, id_symm, Iso.symm_symm_eq, inverseData_unitSquare_symm]
    exact h'
  bta1 a b := by
    have hT := SymmetricMonoidalBicategory.isTransformation (B := C)
    have hA := (inverts_tensorCell θ i a b).comp (inverts_invertSides
      (θ.naturality (SymmetricMonoidalBicategoryData.braiding a b)) (i _) (i _))
    have hB := (inverts_braidingNat hT (i a).unit.symm (i b).unit.symm).comp
      (inverts_tensorCell θ i b a)
    have e : BicatSquare.IsCompatible _ _ _ _ := θ.bta1 a b
    have h := e.isNatural_symm
    simp only [paste_symm, Iso.symm_symm_eq] at h
    have h' := h.of_inverts ((i a).tensor (i b)).counit hA hB
    refine isNatural_symm_iff.1 ?_
    simp only [paste_symm, Iso.symm_symm_eq]
    exact h'

/-- A transformation followed by its inverse is the identity, up to the cancellations of the
components. -/
def unitIso : 𝟙 H ≅ θ.comp (inverse θ i) :=
  (SymmetricMonoidalModification.isoMk (θ := θ.comp (inverse θ i))
    (θ' := SymmetricMonoidalTransformation.id H) (fun a ↦ (i a).unit.symm)
    (fun {a b} f ↦ inverts_invertSides (θ.naturality f) (i a) (i b))
    (fun a b ↦ by
      have h := (inverts_tensorCell θ i a b).isNatural
        (s := θ.tensorCell a b) (s' := (inverseTensorSquare θ i a b).symm)
      have h' : IsNatural
          (BicatSquare.changeSides (tensorComp (θ.app a) (θ.app b) (g a) (g b)) (Iso.refl _)
            (BicatSquare.comp (θ.tensorCell a b) (inverseTensorSquare θ i a b).symm))
          (BicatSquare.changeSides (tensorId (H.obj a) (H.obj b)).symm (Iso.refl _)
            (idSides (H.tensorComparison a b).hom))
          (tensorHom₂ (i a).unit.inv (i b).unit.inv) (i (tensorObj a b)).unit.inv :=
        h.changeSides (by simp [tensorCancel]) (by simp)
      exact h'.symm)
    (by
      have h := (inverts_unitCell θ i).isNatural
        (s := θ.unitSquare) (s' := (inverseUnitSquare θ i).symm)
      simp [IsNatural] at h
      dsimp [SymmetricMonoidalTransformation.comp, SymmetricMonoidalTransformationData.comp,
        SymmetricMonoidalTransformation.id, SymmetricMonoidalTransformationData.id, inverse]
      simp
      have hX : (inverseUnitSquare θ i).inv ≫ θ.unitCell.inv ▷ g unit ≫
          (α_ _ (θ.app unit) (g unit)).hom ≫ H.unitComparison.hom ◁ (i unit).unit.inv =
          (λ_ H.unitComparison.hom).hom ≫ (ρ_ H.unitComparison.hom).inv := by
        rw [← leftUnitor_whiskerRight_assoc, unitors_equal, cancel_epi] at h
        exact h.symm
      rw [← cancel_epi (α_ H.unitComparison.hom (θ.app unit) (g unit)).hom,
        ← cancel_epi (θ.unitCell.inv ▷ g unit), ← cancel_epi (inverseUnitSquare θ i).inv]
      simp [reassoc_of% hX])).symm

/-- The components of the inverse have weak inverses. -/
abbrev inverseWeakInverse (a : B) : WeakInverse ((inverse θ i).app a) (θ.app a) := (i a).symm

/-- A transformation with invertible components has the inverse as its left inverse, too. -/
def counitIso : (inverse θ i).comp θ ≅ 𝟙 K :=
  let t : H ⟶ K := θ
  let t' : K ⟶ H := inverse θ i
  let t'' : H ⟶ K := inverse (inverse θ i) (inverseWeakInverse θ i)
  let e : 𝟙 K ≅ t' ≫ t'' := unitIso (inverse θ i) (inverseWeakInverse θ i)
  let e₀ : 𝟙 H ≅ t ≫ t' := unitIso θ i
  whiskerLeftIso t' ((ρ_ t).symm ≪≫ whiskerLeftIso t e ≪≫ (α_ t t' t'').symm ≪≫
    whiskerRightIso e₀.symm t'' ≪≫ λ_ t'') ≪≫ e.symm

/-- A transformation whose components are internal equivalences is an internal equivalence in the
bicategory of symmetric monoidal homomorphisms. -/
theorem isInternalEquivalence_of_components (hθ : ∀ a, IsInternalEquivalence (θ.app a)) :
    IsInternalEquivalence (B := SymmetricMonoidalHomomorphism B C) θ := by
  choose k hk using hθ
  exact ⟨inverse θ fun a ↦ ⟨(hk a).1.some, (hk a).2.some⟩, ⟨unitIso θ _⟩, ⟨counitIso θ _⟩⟩

end Canon.SymmetricMonoidalTransformation
