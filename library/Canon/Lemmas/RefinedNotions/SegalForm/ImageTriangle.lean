/-
The axiom (HTA2) of the image of a string of arrows under a monoidal homomorphism.
-/
import Canon.Lemmas.RefinedNotions.SegalForm.Image
import Canon.Lemmas.RefinedNotions.SegalForm.Triangle
import Canon.Lemmas.RefinedNotions.SegalForm.UnitAxiom

/-!
# (HTA2) for the image of a string

A monoidal homomorphism `K` carries a string of two arrows, with an identity between them, to such
a string in its target.  The image satisfies (HTA2) if and only if `K` satisfies its own axiom
(HTA2) at the two arrows.

## Main results

* `RefinedNotions.SegalForm.hta2_image_iff`.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ u₀ u₀'

open CategoryTheory Bicategory StatementNotions
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace RefinedNotions.SegalForm

open MonoidalHomomorphismData SymBicatGeneral

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {C : MonoidalBicategory M} {C' : MonoidalBicategory M'}
  (K : MonoidalHomomorphismData C.tensorUnit C'.tensorUnit)

/-- A relation between a pasting of two squares and a square with images of identities as right
legs, after the change of these legs. -/
theorem legsComm_unitLegs_iff {D : Type*} [Bicategory D] (F : M ⥤ᵖ D) {b : M} {a a' a'' : D}
    {p : a ⟶ a'} {q : a' ⟶ a''} {r : a ⟶ a''} {x : a ⟶ F.obj b} {y : a' ⟶ F.obj b}
    {z : a'' ⟶ F.obj b} {k : p ≫ y ≅ x ≫ F.map (𝟙 b)} {l : q ≫ z ≅ y ≫ F.map (𝟙 b)}
    {m : r ≫ z ≅ x ≫ F.map (𝟙 b)} {s : p ≫ q ⟶ r} :
    LegsComm (sqVPaste k l) m s ((F.mapComp (𝟙 b) (𝟙 b)).inv ≫ F.map₂ (λ_ (𝟙 b)).hom) ↔
      LegsComm (sqVPaste (unitLeg F k) (unitLeg F l)) (unitLeg F m) s (λ_ (𝟙 (F.obj b))).hom := by
  have hk := (legsComm_unitLeg F k).sqVPaste (legsComm_unitLeg F l)
  simp only [id_whiskerRight, whiskerLeft_id, Category.id_comp] at hk
  refine LegsComm.congr_right_iff hk (legsComm_unitLeg F m) ?_
  rw [Pseudofunctor.map₂_left_unitor, Iso.inv_hom_id_assoc, Category.assoc, Category.assoc,
    leftUnitor_naturality]

section Unit

variable {x₁ x₂ x₁₂ i : M} {j : C.tensorUnit.unit ⟶ i}

/-- The image of a left unit cell, pasted with a left unit cell of the homomorphism. -/
def imageLeftUnit {n : C.tensorObj i x₂ ⟶ x₂}
    (γ : C.tensorHom j (𝟙 x₂) ≫ n ≅ C.tensorUnit.lApp x₂) :
    C'.tensorHom (K.ι.hom ≫ K.map j) (𝟙 (K.obj x₂)) ≫ mul K n ≅ C'.tensorUnit.lApp (K.obj x₂) :=
  mulLeft K n K.ι.hom j ≪≫
    whiskerLeftIso _ (whiskerLeftIso _ ((K.mapComp _ _).symm ≪≫ K.map₂Iso γ)) ≪≫ K.γFig x₂

/-- The image of a right unit cell, pasted with a right unit cell of the homomorphism. -/
def imageRightUnit {m : C.tensorObj x₁ i ⟶ x₁}
    (δ : C.tensorHom (𝟙 x₁) j ≫ m ≅ C.tensorUnit.rApp x₁) :
    C'.tensorHom (𝟙 (K.obj x₁)) (K.ι.hom ≫ K.map j) ≫ mul K m ≅ C'.tensorUnit.rApp (K.obj x₁) :=
  mulRight K m K.ι.hom j ≪≫
    whiskerLeftIso _ (whiskerLeftIso _ ((K.mapComp _ _).symm ≪≫ K.map₂Iso δ)) ≪≫ K.δ x₁

/-- The square of the image of a left unit cell is the pasting of the square of `γ` and the image
of that of the cell. -/
theorem leftUnitSquare_image {n : C.tensorObj i x₂ ⟶ x₂}
    (γ : C.tensorHom j (𝟙 x₂) ≫ n ≅ C.tensorUnit.lApp x₂) :
    SquareComm (pasteNat (K.γSquare x₂) (K.mapSquare (leftUnitSquare γ)))
      (imageLeg K.toPseudofunctor (leftUnitSquare (imageLeftUnit K γ)))
      (imageEnd n (X₁ := K.ι.hom) (Y₁ := j) (Iso.refl _) (idEnd K x₂)).hom (idEnd K x₂).hom :=
  PseudomonoidImage.core_unit K.toPseudofunctor γ (K.γFig x₂)
    (C'.tensorCompRight K.ι.hom (K.map j) (K.obj x₂))
    (C'.tensorHomIso (Iso.refl (K.map j)) (K.mapId x₂).symm)
    (tensorComparisonNat K.χ.hom j (𝟙 x₂)) _ rfl _ (tensorator_unit_right _ _ _)

/-- The square of the image of a right unit cell is the pasting of the square of `δ` and the image
of that of the cell. -/
theorem rightUnitSquare_image {m : C.tensorObj x₁ i ⟶ x₁}
    (δ : C.tensorHom (𝟙 x₁) j ≫ m ≅ C.tensorUnit.rApp x₁) :
    SquareComm (pasteNat (K.δEndSquare x₁) (K.mapSquare (rightUnitSquare δ)))
      (imageLeg K.toPseudofunctor (rightUnitSquare (imageRightUnit K δ)))
      (imageEnd m (X₂ := K.ι.hom) (Y₂ := j) (idEnd K x₁) (Iso.refl _)).hom (idEnd K x₁).hom := by
  have hmg := tensorator_unit_left (S'' := C'.toTensorAssociator) K.ι.hom (K.map j)
    (K.mapId x₁)
  exact PseudomonoidImage.core_unit K.toPseudofunctor δ (K.δ x₁)
    (C'.tensorCompLeft (K.obj x₁) K.ι.hom (K.map j))
    (C'.tensorHomIso (K.mapId x₁).symm (Iso.refl (K.map j)))
    (tensorComparisonNat K.χ.hom (𝟙 x₁) j) _ rfl _
    (congrArg Iso.inv (Iso.ext (α := whiskerLeftIso _
      (C'.tensorHomIso (K.mapId x₁) (Iso.refl (K.map j))) ≪≫
        tensorator C'.tensor _ _ _ _ ≪≫ C'.tensorHomIso (λ_ (𝟙 _)) (Iso.refl _)) hmg.symm)).symm

/-- A square to the unit end, pasted with the image of a square to the unit end of `c`, compared
with a square to the unit end of the image. -/
theorem unitEndSquare_image (c : C.tensorObj x₁ x₂ ⟶ x₁₂) {Q : M'} {A' : M}
    {p : Q ⟶ C'.tensorObj (K.obj x₁) (K.obj x₂)}
    {q : A' ⟶ C.tensorObj x₁ x₂} {x : Q ⟶ K.obj A'} {y : A' ⟶ x₁₂}
    {z : Q ⟶ K.obj x₁₂} {n : p ≫ K.tensorEnd (𝟙 _) (𝟙 _) ≅ x ≫ K.map q}
    {m : q ≫ mulEnd c (𝟙 _) (𝟙 _) ≅ y ≫ 𝟙 x₁₂}
    {n' : p ≫ mulEnd (mul K c) (𝟙 _) (𝟙 _) ≅ z ≫ 𝟙 (K.obj x₁₂)} {e : x ≫ K.map y ≅ z}
    (h : SquareComm (unitLeg K.toPseudofunctor (pasteNat n (K.mapSquare m))) n' e.hom
      (imageEnd c (idEnd K x₁) (idEnd K x₂)).hom) :
    SquareComm
      (unitLeg K.toPseudofunctor
        (pasteNat (conjSquare n (Iso.refl x) (K.unitEnd x₁ x₂))
          (K.mapSquare (conjSquare m (Iso.refl y) (mulUnitEnd c)))))
      (conjSquare n' (Iso.refl z) (mulUnitEnd (mul K c))) e.hom (𝟙 _) := by
  have hc := ((SquareComm.inv _ _ (SquareComm.pasteNat_conjSquare K.toPseudofunctor n m
      (Iso.refl x) (K.unitEnd x₁ x₂) (Iso.refl y) (mulUnitEnd c))).unitLeg
        K.toPseudofunctor).comp
    (h.comp (conjSquare_squareComm n' (Iso.refl z) (mulUnitEnd (mul K c))))
  have hr := (Iso.inv_comp_eq _).2 ((imageEnd_unitEnd K c).symm.trans (Category.comp_id _).symm)
  have hl : (whiskerRightIso (Iso.refl x) (K.map y) ≪≫
      whiskerLeftIso x (K.map₂Iso (Iso.refl y))).inv ≫ e.hom ≫ (Iso.refl z).hom = e.hom := by
    simp [whiskerLeftIso]
    erw [whiskerLeft_id, Category.id_comp]
  exact (congrArg₂ (SquareComm _ _) hl hr).mp hc

variable (c : C.tensorObj x₁ x₂ ⟶ x₁₂)

/-- The square of `1 ⊗ γ` of the image is the pasting of that of the homomorphism with the image of
that of the string. -/
theorem triangleLast_image {n : C.tensorObj i x₂ ⟶ x₂}
    (γ : C.tensorHom j (𝟙 x₂) ≫ n ≅ C.tensorUnit.lApp x₂) :
    SquareComm
      (unitLeg K.toPseudofunctor (pasteNat (K.unitLast x₁ x₂) (K.mapSquare (triangleLast c γ))))
      (triangleLast (mul K c) (imageLeftUnit K γ))
      (imageEnd c (idEnd K x₁)
        (imageEnd n (X₁ := K.ι.hom) (Y₁ := j) (Iso.refl _) (idEnd K x₂))).hom (𝟙 _) := by
  refine unitEndSquare_image K c ?_
  have h := mulSquare_image K c (idSquare_image K x₁) (leftUnitSquare_image K γ)
  rw [unitLeg_imageLeg, unitLeg_imageLeg] at h
  exact h

/-- The square of `δ ⊗ 1` of the image is the pasting of that of the homomorphism with the image of
that of the string. -/
theorem triangleRight_image {m : C.tensorObj x₁ i ⟶ x₁}
    (δ : C.tensorHom (𝟙 x₁) j ≫ m ≅ C.tensorUnit.rApp x₁) :
    SquareComm
      (unitLeg K.toPseudofunctor (pasteNat (K.unitRight x₁ x₂) (K.mapSquare (triangleRight c δ))))
      (triangleRight (mul K c) (imageRightUnit K δ))
      (imageEnd c (imageEnd m (X₂ := K.ι.hom) (Y₂ := j) (idEnd K x₁) (Iso.refl _))
        (idEnd K x₂)).hom (𝟙 _) := by
  refine unitEndSquare_image K c ?_
  have h := mulSquare_image K c (rightUnitSquare_image K δ) (idSquare_image K x₂)
  rw [unitLeg_imageLeg, unitLeg_imageLeg] at h
  exact h

end Unit

variable {x₁ x₂ x₁₂ i : M} {j : C.tensorUnit.unit ⟶ i} {c : C.tensorObj x₁ x₂ ⟶ x₁₂}
  {m : C.tensorObj x₁ i ⟶ x₁} {n : C.tensorObj i x₂ ⟶ x₂}
  {ω : C.assocApp x₁ i x₂ ≫ C.tensorHom (𝟙 x₁) n ≫ c ≅ C.tensorHom m (𝟙 x₂) ≫ c}
  {γ : C.tensorHom j (𝟙 x₂) ≫ n ≅ C.tensorUnit.lApp x₂}
  {δ : C.tensorHom (𝟙 x₁) j ≫ m ≅ C.tensorUnit.rApp x₁}

/-- The image of a string of two arrows satisfies (HTA2) if and only if the homomorphism satisfies
it at the two arrows. -/
theorem hta2_image_iff {ι : Type u₀} {ι' : Type u₀'} (p q r : (indiscreteTricategory ι C).Obj)
    (p' q' r' : (indiscreteTricategory ι' C').Obj) (hc : Bicategory.IsEquivalence c)
    (h : Trifunctor.hta2Left (𝒯 := indiscreteTricategory ι C) (a := p) (b := q) (c := r) c γ =
      Trifunctor.hta2Right (𝒯 := indiscreteTricategory ι C) (a := p) (b := q) (c := r) ω δ
        (Iso.refl (𝟙 x₁₂))) :
    Trifunctor.hta2Left (𝒯 := indiscreteTricategory ι' C') (a := p') (b := q') (c := r')
          (mul K c) (imageLeftUnit K γ) =
        Trifunctor.hta2Right (𝒯 := indiscreteTricategory ι' C') (a := p') (b := q') (c := r')
          (imageAssoc K ω) (imageRightUnit K δ) (Iso.refl (𝟙 (K.obj x₁₂))) ↔
      K.hta2Left C'.twoUnitors x₁ x₂ = K.hta2Right C.twoUnitors x₁ x₂ := by
  have hM := (K.toPseudofunctor.mapSquare_sqVPaste _ _).comp
    (K.toPseudofunctor.mapSquare_legsComm ((hta2_iff_legsComm C ω γ δ p q r).1 h))
  rw [hta2_iff_legsComm, hta2_iff_triangle,
    ← legsComm_pasteNat_iff (isEquivalence_pseudofunctor_map K.toPseudofunctor hc) hM,
    pasteNat_sqVPaste, legsComm_unitLegs_iff]
  let e := imageEnd c (imageEnd m (X₂ := K.ι.hom) (Y₂ := j) (idEnd K x₁) (Iso.refl _)) (idEnd K x₂)
  have h₁ := (assocSquareAt_image K ω (idEnd K x₁) (X₂ := K.ι.hom) (Y₂ := j) (Iso.refl _)
    (idEnd K x₂)).sqVPaste (triangleLast_image K c γ)
  have h₂ := triangleRight_image K c δ
  exact ⟨LegsComm.congr_ends e.symm (Iso.refl _) (SquareComm.inv e (Iso.refl _) h₁)
    (SquareComm.inv e (Iso.refl _) h₂), LegsComm.congr_ends e (Iso.refl _) h₁ h₂⟩

end RefinedNotions.SegalForm
