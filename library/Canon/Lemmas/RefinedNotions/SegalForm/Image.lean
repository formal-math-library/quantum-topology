/-
The image under a monoidal homomorphism of the associativity cells of a string of arrows.
-/
import Canon.Lemmas.Bicategory.MonoidalTransformationTransport
import Canon.Lemmas.Bicategory.PseudomonoidImagePentagon
import Canon.Lemmas.RefinedNotions.SegalForm.Squares

/-!
# (HTA1) for the image of a string of arrows

Homomorphism data `K` between monoidal bicategories carries comparisons `m : X ⊗ Y ⟶ Z` of the
composites of a string and their associativity cells to `mul K m = χ ≫ K m` and `imageAssoc K ω`,
in which `ω` is pasted with the constraint cell of `K`.  Each of the five squares of (HTA1) for the
image is the pasting of a square of `K` with the image of one of the string.

## Main results

* `RefinedNotions.SegalForm.assocSquareAt_image`: the square of an associativity cell of the image.
* `RefinedNotions.SegalForm.hta1_image_iff`: (HTA1) at the image of a string is that of `K` at its
  four arrows.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂ u₀ u₀'

open CategoryTheory Bicategory StatementNotions MonoidalHomomorphismData SymBicatGeneral
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace RefinedNotions.SegalForm

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {C : MonoidalBicategory M} {C' : MonoidalBicategory M'}
  (K : MonoidalHomomorphismData C.tensorUnit C'.tensorUnit)

/-- The image `χ ≫ K m` of a 1-cell `m` on a tensor product. -/
abbrev mul {x y z : M} (m : C.tensorObj x y ⟶ z) : C'.tensorObj (K.obj x) (K.obj y) ⟶ K.obj z :=
  K.χApp x y ≫ K.map m

/-- The comparison of an identity followed by the image of one. -/
abbrev idEnd (x : M) : 𝟙 (K.obj x) ≫ K.map (𝟙 x) ≅ 𝟙 (K.obj x) :=
  λ_ _ ≪≫ K.mapId x

variable {K} in
/-- An end of `χ` followed by the image of an end of `m`, compared with an end of the image. -/
def imageEnd {x y z : M} (m : C.tensorObj x y ⟶ z) {Q₁ Q₂ : M'} {A' B' : M} {X₁ : Q₁ ⟶ K.obj A'}
    {X₂ : Q₂ ⟶ K.obj B'} {Y₁ : A' ⟶ x} {Y₂ : B' ⟶ y} {Z₁ : Q₁ ⟶ K.obj x} {Z₂ : Q₂ ⟶ K.obj y}
    (e₁ : X₁ ≫ K.map Y₁ ≅ Z₁) (e₂ : X₂ ≫ K.map Y₂ ≅ Z₂) :
    K.tensorEnd X₁ X₂ ≫ K.map (mulEnd m Y₁ Y₂) ≅ mulEnd (mul K m) Z₁ Z₂ :=
  whiskerLeftIso _ (K.mapComp _ _) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (K.χ.hom.endPost (C'.tensorHom X₁ X₂) (Y₁ ×ₘ Y₂)) _ ≪≫ α_ _ _ _ ≪≫
    whiskerRightIso (tensorator C'.tensor X₁ (K.map Y₁) X₂ (K.map Y₂) ≪≫
      C'.tensorHomIso e₁ e₂) _

section Assoc

variable {x₁ x₂ x₃ x₁₂ x₂₃ x₁₂₃ : M} {m : C.tensorObj x₁ x₂ ⟶ x₁₂} {n : C.tensorObj x₂ x₃ ⟶ x₂₃}
  {l : C.tensorObj x₁₂ x₃ ⟶ x₁₂₃} {r : C.tensorObj x₁ x₂₃ ⟶ x₁₂₃}
  (ω : C.assocApp x₁ x₂ x₃ ≫ C.tensorHom (𝟙 x₁) n ≫ r ≅ C.tensorHom m (𝟙 x₃) ≫ l)

variable (l) in
/-- The 2-cell `((g ≫ K f) ⊗ 1) ≫ χ ≫ K l ≅ (g ⊗ 1) ≫ χ ≫ K (f ⊗ 1) ≫ K l` that moves `K f`
past `χ`. -/
def mulLeft {X : M} {Y : M'} (g : Y ⟶ K.obj X) (f : X ⟶ x₁₂) :
    C'.tensorHom (g ≫ K.map f) (𝟙 (K.obj x₃)) ≫ mul K l ≅
      C'.tensorHom g (𝟙 (K.obj x₃)) ≫ K.χApp X x₃ ≫ K.map (C.tensorHom f (𝟙 x₃)) ≫ K.map l :=
  whiskerRightIso (C'.tensorCompRight g (K.map f) (K.obj x₃)) _ ≪⊗≫
    whiskerLeftIso (C'.tensorHom g (𝟙 (K.obj x₃)))
      (whiskerRightIso (TensorComparison.χNatRight K.χ.hom f x₃) (K.map l)) ≪⊗≫ Iso.refl _

variable (r) in
/-- The 2-cell `(1 ⊗ (g ≫ K f)) ≫ χ ≫ K r ≅ (1 ⊗ g) ≫ χ ≫ K (1 ⊗ f) ≫ K r` that moves `K f`
past `χ`. -/
def mulRight {X : M} {Y : M'} (g : Y ⟶ K.obj X) (f : X ⟶ x₂₃) :
    C'.tensorHom (𝟙 (K.obj x₁)) (g ≫ K.map f) ≫ mul K r ≅
      C'.tensorHom (𝟙 (K.obj x₁)) g ≫ K.χApp x₁ X ≫ K.map (C.tensorHom (𝟙 x₁) f) ≫ K.map r :=
  whiskerRightIso (C'.tensorCompLeft (K.obj x₁) g (K.map f)) _ ≪⊗≫
    whiskerLeftIso (C'.tensorHom (𝟙 (K.obj x₁)) g)
      (whiskerRightIso (TensorComparison.χNatLeft K.χ.hom x₁ f) (K.map r)) ≪⊗≫ Iso.refl _

/-- The image of an associativity cell `ω`, pasted with the constraint cell of `K`. -/
def imageAssoc :
    C'.assocApp (K.obj x₁) (K.obj x₂) (K.obj x₃) ≫
        C'.tensorHom (𝟙 (K.obj x₁)) (mul K n) ≫ mul K r ≅
      C'.tensorHom (mul K m) (𝟙 (K.obj x₃)) ≫ mul K l :=
  (mulLeft K l (K.χApp x₁ x₂) m ≪≫
    whiskerLeftIso _ (whiskerLeftIso _
      ((K.mapComp _ _).symm ≪≫ K.map₂Iso ω.symm ≪≫ K.mapComp₃ _ _ _)) ≪⊗≫
    whiskerRightIso (K.ωFig x₁ x₂ x₃).symm (K.map (C.tensorHom (𝟙 x₁) n) ≫ K.map r) ≪⊗≫
    whiskerLeftIso (C'.assocApp (K.obj x₁) (K.obj x₂) (K.obj x₃))
      (mulRight K r (K.χApp x₂ x₃) n).symm).symm

variable (m l) in
/-- The image of the end `(m ⊗ 1) ≫ l` compared with that of the image. -/
def leftEnd :
    K.χLeft x₁ x₂ x₃ ≫ K.map (C.tensorHom m (𝟙 x₃) ≫ l) ≅
      C'.tensorHom (mul K m) (𝟙 (K.obj x₃)) ≫ mul K l :=
  whiskerLeftIso _ (K.mapComp _ _) ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ ((α_ _ _ _).symm ≪≫
      whiskerRightIso (tensorComparisonNat K.χ.hom m (𝟙 x₃)).symm _ ≪≫ α_ _ _ _) ≪≫
    (α_ _ _ _).symm ≪≫
    whiskerRightIso (tensorator C'.tensor _ _ _ _ ≪≫
      C'.tensorHomIso (Iso.refl _) (idEnd K x₃)) _

variable (n r) in
/-- The image of the end `(1 ⊗ n) ≫ r` compared with that of the image. -/
def rightEnd :
    K.χRight x₁ x₂ x₃ ≫ K.map (C.tensorHom (𝟙 x₁) n ≫ r) ≅
      C'.tensorHom (𝟙 (K.obj x₁)) (mul K n) ≫ mul K r :=
  whiskerLeftIso _ (K.mapComp _ _) ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ ((α_ _ _ _).symm ≪≫
      whiskerRightIso (tensorComparisonNat K.χ.hom (𝟙 x₁) n).symm _ ≪≫ α_ _ _ _) ≪≫
    (α_ _ _ _).symm ≪≫
    whiskerRightIso (tensorator C'.tensor _ _ _ _ ≪≫
      C'.tensorHomIso (idEnd K x₁) (Iso.refl _)) _

/-- The square of an associativity cell of the image is the pasting of the square of `K` and the
image of that of `ω`. -/
theorem assocSquare_image :
    SquareComm
      (pasteNat (K.ωSquare x₁ x₂ x₃) (K.mapSquare (assocSquare ω)))
      (imageLeg K.toPseudofunctor (assocSquare (imageAssoc K ω)))
      (leftEnd K m l).hom (rightEnd K n r).hom := by
  exact PseudomonoidImage.core_assoc K.toPseudofunctor ω.symm
    (C'.tensorCompRight (K.χApp x₁ x₂) (K.map m) (K.obj x₃))
    (C'.tensorHomIso (Iso.refl (K.map m)) (K.mapId x₃).symm)
    (tensorComparisonNat K.χ.hom m (𝟙 x₃))
    (C'.tensorCompLeft (K.obj x₁) (K.χApp x₂ x₃) (K.map n))
    (C'.tensorHomIso (K.mapId x₁).symm (Iso.refl (K.map n)))
    (tensorComparisonNat K.χ.hom (𝟙 x₁) n) (K.ω _ _ _) _ rfl _ _
    (tensorator_unit_right _ _ _) (tensorator_unit_left _ _ _)

section

variable {Q₁ Q₂ Q₃ : M'} {A₁ A₂ A₃ : M} {X₁ : Q₁ ⟶ K.obj A₁} {X₂ : Q₂ ⟶ K.obj A₂}
  {X₃ : Q₃ ⟶ K.obj A₃} {Y₁ : A₁ ⟶ x₁} {Y₂ : A₂ ⟶ x₂} {Y₃ : A₃ ⟶ x₃}
  {Z₁ : Q₁ ⟶ K.obj x₁} {Z₂ : Q₂ ⟶ K.obj x₂} {Z₃ : Q₃ ⟶ K.obj x₃}
  (e₁ : X₁ ≫ K.map Y₁ ≅ Z₁) (e₂ : X₂ ≫ K.map Y₂ ≅ Z₂) (e₃ : X₃ ≫ K.map Y₃ ≅ Z₃)

variable (m l) in
/-- The comparison of the nested end at the left, step by step. -/
def stepLeft :
    (C'.tensorHom (C'.tensorHom X₁ X₂) X₃ ≫ K.χLeft A₁ A₂ A₃) ≫
        K.map (C.tensorHom (C.tensorHom Y₁ Y₂) Y₃ ≫ (C.tensorHom m (𝟙 x₃) ≫ l)) ≅
      C'.tensorHom (C'.tensorHom Z₁ Z₂) Z₃ ≫
        (C'.tensorHom (mul K m) (𝟙 (K.obj x₃)) ≫ mul K l) :=
  endStep K.toPseudofunctor
    (pasteNat (C'.tensorNat (tensorComparisonNat K.χ.hom Y₁ Y₂) (idNat (K.map Y₃)))
      (tensorComparisonNat K.χ.hom (C.tensorHom Y₁ Y₂) Y₃))
    (tensorator C'.tensor _ _ _ _ ≪≫
      C'.tensorHomIso (tensorator C'.tensor _ _ _ _ ≪≫ C'.tensorHomIso e₁ e₂) e₃)
    (leftEnd K m l)

variable (n r) in
/-- The comparison of the nested end at the right, step by step. -/
def stepRight :
    (C'.tensorHom X₁ (C'.tensorHom X₂ X₃) ≫ K.χRight A₁ A₂ A₃) ≫
        K.map (C.tensorHom Y₁ (C.tensorHom Y₂ Y₃) ≫ (C.tensorHom (𝟙 x₁) n ≫ r)) ≅
      C'.tensorHom Z₁ (C'.tensorHom Z₂ Z₃) ≫
        (C'.tensorHom (𝟙 (K.obj x₁)) (mul K n) ≫ mul K r) :=
  endStep K.toPseudofunctor
    (pasteNat (C'.tensorNat (idNat (K.map Y₁)) (tensorComparisonNat K.χ.hom Y₂ Y₃))
      (tensorComparisonNat K.χ.hom Y₁ (C.tensorHom Y₂ Y₃)))
    (tensorator C'.tensor _ _ _ _ ≪≫
      C'.tensorHomIso e₁ (tensorator C'.tensor _ _ _ _ ≪≫ C'.tensorHomIso e₂ e₃))
    (rightEnd K n r)

variable (m l) in
/-- The comparison of the nested end at the left is made step by step. -/
theorem splitLeft_imageEnd :
    (whiskerRightIso (K.splitLeft X₁ X₂ X₃) _ ≪≫
        whiskerLeftIso _ (K.map₂Iso (mulSplitLeft m l Y₁ Y₂ Y₃))).hom ≫
      (imageEnd l (imageEnd m e₁ e₂) e₃).hom =
    (stepLeft K m l e₁ e₂ e₃).hom ≫ (mulSplitLeft (mul K m) (mul K l) Z₁ Z₂ Z₃).hom := by
  have hn := core_pasteNat_inv K.χ.hom (b := C'.tensorHom (K.χApp A₁ A₂) (𝟙 (K.obj A₃)))
    (f := ((C.tensorHom Y₁ Y₂) ×ₘ Y₃ : (C.tensorObj A₁ A₂, A₃) ⟶ _))
    (C'.tensorNat (tensorComparisonNat K.χ.hom Y₁ Y₂) (idNat (K.map Y₃)))
  have he : (leftEnd K m l).hom = _ := congrArg Iso.hom (core_move_merge K.χ.hom
    (b := C'.tensorHom (K.χApp x₁ x₂) (𝟙 (K.obj x₃)))
    (g := (m ×ₘ 𝟙 x₃ : (C.tensorObj x₁ x₂, x₃) ⟶ _))
    (K.mapComp (C.tensorHom m (𝟙 x₃)) l)
    (tensorator C'.tensor _ _ _ _ ≪≫
      C'.tensorHomIso (Iso.refl _) (idEnd K x₃)))
  refine Eq.trans ?_ (core_split_step K.χ.hom _ _ _ _ _ _
    (core_map₂_split C.tensor K.toPseudofunctor
      (f := ((C.tensorHom Y₁ Y₂) ×ₘ Y₃ : (C.tensorObj A₁ A₂, A₃) ⟶ _))
      (g := (m ×ₘ 𝟙 x₃ : (C.tensorObj x₁ x₂, x₃) ⟶ _))
      (fg := (mulEnd m Y₁ Y₂ ×ₘ Y₃ : (C.tensorObj A₁ A₂, A₃) ⟶ _))
      (Iso.prod (Iso.refl _) (ρ_ Y₃)).hom l)
    _ _ _ _ _
    (core_split_image C'.tensor
      (P := (C'.tensorObj Q₁ Q₂, Q₃)) (Q := (C'.tensorObj (K.obj A₁) (K.obj A₂), K.obj A₃))
      (Q' := (C'.tensorObj (K.obj x₁) (K.obj x₂), K.obj x₃))
      (R'' := (K.obj x₁₂, K.obj x₃))
      (a := (C'.tensorHom X₁ X₂ ×ₘ X₃)) (b := (K.χApp A₁ A₂ ×ₘ 𝟙 (K.obj A₃)))
      (ga := (C'.tensorHom (K.map Y₁) (K.map Y₂) ×ₘ K.map Y₃))
      (b' := (K.χApp x₁ x₂ ×ₘ 𝟙 (K.obj x₃)))
      (ac := (C'.tensorHom Z₁ Z₂ ×ₘ Z₃))
      (d := (mul K m ×ₘ 𝟙 (K.obj x₃)))
      (Iso.prod (Iso.refl _) (ρ_ X₃)).hom
      (((K.toPseudofunctor.prod K.toPseudofunctor).mapComp
          (C.tensorHom Y₁ Y₂ ×ₘ Y₃ : (C.tensorObj A₁ A₂, A₃) ⟶ _)
          (m ×ₘ 𝟙 x₃ : (C.tensorObj x₁ x₂, x₃) ⟶ _)).inv ≫
        (K.toPseudofunctor.prod K.toPseudofunctor).map₂ (Iso.prod (Iso.refl _) (ρ_ Y₃)).hom) _
      (core_comp_map₂ _ _ _ _ _)
      (Iso.prod (tensorComparisonNat K.χ.hom Y₁ Y₂) (idNat (K.map Y₃))).inv
      (C'.tensorNat (tensorComparisonNat K.χ.hom Y₁ Y₂) (idNat (K.map Y₃))).inv
      (Category.assoc _ _ _)
      (Iso.prod (tensorator C'.tensor _ _ _ _ ≪≫ C'.tensorHomIso e₁ e₂) e₃).hom
      (Iso.prod (Iso.refl _) (idEnd K x₃)).hom
      (Iso.prod (imageEnd m e₁ e₂) e₃).hom (Iso.prod (Iso.refl _) (ρ_ Z₃)).hom ?_)) |>.trans ?_
  rotate_left
  · exact Prod.ext (core_split_fst K.toPseudofunctor (tensorComparisonNat K.χ.hom Y₁ Y₂)
      (tensorator C'.tensor _ _ _ _ ≪≫ C'.tensorHomIso e₁ e₂))
      (core_split_snd K.toPseudofunctor e₃)
  rotate_left
  · rfl
  exact (eq_whisker (core_endStep_hom K.toPseudofunctor
    (pasteNat (C'.tensorNat (tensorComparisonNat K.χ.hom Y₁ Y₂) (idNat (K.map Y₃)))
      (tensorComparisonNat K.χ.hom (C.tensorHom Y₁ Y₂) Y₃))
    (tensorator C'.tensor _ _ _ _ ≪≫
      C'.tensorHomIso (tensorator C'.tensor _ _ _ _ ≪≫ C'.tensorHomIso e₁ e₂) e₃)
    _ hn he) _).symm

variable (n r) in
/-- The comparison of the nested end at the right is made step by step. -/
theorem splitRight_imageEnd :
    (whiskerRightIso (K.splitRight X₁ X₂ X₃) _ ≪≫
        whiskerLeftIso _ (K.map₂Iso (mulSplitRight n r Y₁ Y₂ Y₃))).hom ≫
      (imageEnd r e₁ (imageEnd n e₂ e₃)).hom =
    (stepRight K n r e₁ e₂ e₃).hom ≫ (mulSplitRight (mul K n) (mul K r) Z₁ Z₂ Z₃).hom := by
  have hn := core_pasteNat_inv K.χ.hom (b := C'.tensorHom (𝟙 (K.obj A₁)) (K.χApp A₂ A₃))
    (f := (Y₁ ×ₘ (C.tensorHom Y₂ Y₃) : (A₁, C.tensorObj A₂ A₃) ⟶ _))
    (C'.tensorNat (idNat (K.map Y₁)) (tensorComparisonNat K.χ.hom Y₂ Y₃))
  have he : (rightEnd K n r).hom = _ := congrArg Iso.hom (core_move_merge K.χ.hom
    (b := C'.tensorHom (𝟙 (K.obj x₁)) (K.χApp x₂ x₃))
    (g := (𝟙 x₁ ×ₘ n : (x₁, C.tensorObj x₂ x₃) ⟶ _))
    (K.mapComp (C.tensorHom (𝟙 x₁) n) r)
    (tensorator C'.tensor _ _ _ _ ≪≫
      C'.tensorHomIso (idEnd K x₁) (Iso.refl _)))
  refine Eq.trans ?_ (core_split_step K.χ.hom _ _ _ _ _ _
    (core_map₂_split C.tensor K.toPseudofunctor
      (f := (Y₁ ×ₘ (C.tensorHom Y₂ Y₃) : (A₁, C.tensorObj A₂ A₃) ⟶ _))
      (g := (𝟙 x₁ ×ₘ n : (x₁, C.tensorObj x₂ x₃) ⟶ _))
      (fg := (Y₁ ×ₘ mulEnd n Y₂ Y₃ : (A₁, C.tensorObj A₂ A₃) ⟶ _))
      (Iso.prod (ρ_ Y₁) (Iso.refl _)).hom r)
    _ _ _ _ _
    (core_split_image C'.tensor
      (P := (Q₁, C'.tensorObj Q₂ Q₃)) (Q := (K.obj A₁, C'.tensorObj (K.obj A₂) (K.obj A₃)))
      (Q' := (K.obj x₁, C'.tensorObj (K.obj x₂) (K.obj x₃)))
      (R'' := (K.obj x₁, K.obj x₂₃))
      (a := (X₁ ×ₘ C'.tensorHom X₂ X₃)) (b := (𝟙 (K.obj A₁) ×ₘ K.χApp A₂ A₃))
      (ga := (K.map Y₁ ×ₘ C'.tensorHom (K.map Y₂) (K.map Y₃)))
      (b' := (𝟙 (K.obj x₁) ×ₘ K.χApp x₂ x₃))
      (ac := (Z₁ ×ₘ C'.tensorHom Z₂ Z₃))
      (d := (𝟙 (K.obj x₁) ×ₘ mul K n))
      (Iso.prod (ρ_ X₁) (Iso.refl _)).hom
      (((K.toPseudofunctor.prod K.toPseudofunctor).mapComp
          (Y₁ ×ₘ C.tensorHom Y₂ Y₃ : (A₁, C.tensorObj A₂ A₃) ⟶ _)
          (𝟙 x₁ ×ₘ n : (x₁, C.tensorObj x₂ x₃) ⟶ _)).inv ≫
        (K.toPseudofunctor.prod K.toPseudofunctor).map₂ (Iso.prod (ρ_ Y₁) (Iso.refl _)).hom) _
      (core_comp_map₂ _ _ _ _ _)
      (Iso.prod (idNat (K.map Y₁)) (tensorComparisonNat K.χ.hom Y₂ Y₃)).inv
      (C'.tensorNat (idNat (K.map Y₁)) (tensorComparisonNat K.χ.hom Y₂ Y₃)).inv
      (Category.assoc _ _ _)
      (Iso.prod e₁ (tensorator C'.tensor _ _ _ _ ≪≫ C'.tensorHomIso e₂ e₃)).hom
      (Iso.prod (idEnd K x₁) (Iso.refl _)).hom
      (Iso.prod e₁ (imageEnd n e₂ e₃)).hom (Iso.prod (ρ_ Z₁) (Iso.refl _)).hom ?_)) |>.trans ?_
  rotate_left
  · exact Prod.ext (core_split_snd K.toPseudofunctor e₁)
      (core_split_fst K.toPseudofunctor (tensorComparisonNat K.χ.hom Y₂ Y₃)
        (tensorator C'.tensor _ _ _ _ ≪≫ C'.tensorHomIso e₂ e₃))
  rotate_left
  · rfl
  exact (eq_whisker (core_endStep_hom K.toPseudofunctor
    (pasteNat (C'.tensorNat (idNat (K.map Y₁)) (tensorComparisonNat K.χ.hom Y₂ Y₃))
      (tensorComparisonNat K.χ.hom Y₁ (C.tensorHom Y₂ Y₃)))
    (tensorator C'.tensor _ _ _ _ ≪≫
      C'.tensorHomIso e₁ (tensorator C'.tensor _ _ _ _ ≪≫ C'.tensorHomIso e₂ e₃)) _ hn he)
    _).symm

/-- The transported square of an associativity cell of the image is the pasting of that of `K` and
the image of that of `ω`. -/
theorem assocSquareAt_image :
    SquareComm
      (unitLeg K.toPseudofunctor (pasteNat (K.ωSquareAt X₁ X₂ X₃)
        (K.mapSquare (assocSquareAt ω Y₁ Y₂ Y₃))))
      (assocSquareAt (imageAssoc K ω) Z₁ Z₂ Z₃)
      (imageEnd l (imageEnd m e₁ e₂) e₃).hom (imageEnd r e₁ (imageEnd n e₂ e₃)).hom := by
  have hω : SquareComm
      (pasteNat (pasteNat (C'.tensorNat (tensorComparisonNat K.χ.hom Y₁ Y₂) (idNat (K.map Y₃)))
        (tensorComparisonNat K.χ.hom (C.tensorHom Y₁ Y₂) Y₃))
        (K.mapSquare (C.assocNat Y₁ Y₂ Y₃)))
      (pasteNat (C'.assocNat (K.map Y₁) (K.map Y₂) (K.map Y₃))
        (pasteNat (C'.tensorNat (idNat (K.map Y₁)) (tensorComparisonNat K.χ.hom Y₂ Y₃))
          (tensorComparisonNat K.χ.hom Y₁ (C.tensorHom Y₂ Y₃))))
      (K.ωSquare A₁ A₂ A₃).symm.hom (K.ωSquare x₁ x₂ x₃).symm.hom :=
    (SquareComm.associator_hom _ _ _).comp (K.ω_naturality Y₁ Y₂ Y₃)
  have hn := SquareComm.transpose _ _ _ _ (K.ωSquare A₁ A₂ A₃)
    (K.ωSquare x₁ x₂ x₃) (SquareComm.inv _ _ hω)
  erw [← K.toPseudofunctor.mapSquare_symm] at hn
  have core := SquareComm.endStep K.toPseudofunctor _ _ _ _ _ _ hn
    (assocNat_symm_squareComm C'.toTensorAssociator X₁ X₂ X₃ e₁ e₂ e₃) (assocSquare_image K ω)
  have hpair := SquareComm.inv _ _ (SquareComm.pasteNat_conjSquare K.toPseudofunctor
    (pasteNat (C'.assocNat X₁ X₂ X₃).symm (K.ωSquare A₁ A₂ A₃))
    (pasteNat (C.assocNat Y₁ Y₂ Y₃).symm (assocSquare ω))
    (K.splitLeft X₁ X₂ X₃) (K.splitRight X₁ X₂ X₃) (mulSplitLeft m l Y₁ Y₂ Y₃)
    (mulSplitRight n r Y₁ Y₂ Y₃))
  have h := (hpair.comp (core.comp (conjSquare_squareComm _
    (mulSplitLeft (mul K m) (mul K l) Z₁ Z₂ Z₃)
    (mulSplitRight (mul K n) (mul K r) Z₁ Z₂ Z₃)))).unitLeg K.toPseudofunctor
  rw [unitLeg_conjSquare, unitLeg_pasteNat K.toPseudofunctor (C'.assocNat Z₁ Z₂ Z₃).symm,
    unitLeg_imageLeg] at h
  have hl := (Iso.inv_comp_eq _).2 (splitLeft_imageEnd K m l e₁ e₂ e₃).symm
  have hr := (Iso.inv_comp_eq _).2 (splitRight_imageEnd K n r e₁ e₂ e₃).symm
  exact (congrArg₂ (SquareComm _ _) hl hr).mp h

end

end Assoc

section Mul

variable {x y z : M} (m : C.tensorObj x y ⟶ z)

/-- Tensored squares with identities as right legs are, for the image, the pastings of tensored
squares of `χ` with images of tensored squares. -/
theorem mulSquare_image {Q Q₂ R R₂ : M'} {A₁ A₁' A₂ A₂' : M} {p : Q ⟶ Q₂} {q : R ⟶ R₂}
    {p' : A₁ ⟶ A₁'} {q' : A₂ ⟶ A₂'} {X₁ : Q ⟶ K.obj A₁} {X₁' : Q₂ ⟶ K.obj A₁'}
    {X₂ : R ⟶ K.obj A₂} {X₂' : R₂ ⟶ K.obj A₂'} {Y₁ : A₁ ⟶ x} {Y₁' : A₁' ⟶ x}
    {Y₂ : A₂ ⟶ y} {Y₂' : A₂' ⟶ y} {Z₁ : Q ⟶ K.obj x}
    {Z₁' : Q₂ ⟶ K.obj x} {Z₂ : R ⟶ K.obj y} {Z₂' : R₂ ⟶ K.obj y}
    {e₁ : X₁ ≫ K.map Y₁ ≅ Z₁} {e₁' : X₁' ≫ K.map Y₁' ≅ Z₁'}
    {e₂ : X₂ ≫ K.map Y₂ ≅ Z₂} {e₂' : X₂' ≫ K.map Y₂' ≅ Z₂'}
    {σK : p ≫ X₁' ≅ X₁ ≫ K.map p'} {τK : q ≫ X₂' ≅ X₂ ≫ K.map q'}
    {σH : p' ≫ Y₁' ≅ Y₁ ≫ 𝟙 x} {τH : q' ≫ Y₂' ≅ Y₂ ≫ 𝟙 y}
    {σc : p ≫ Z₁' ≅ Z₁ ≫ K.map (𝟙 x)} {τc : q ≫ Z₂' ≅ Z₂ ≫ K.map (𝟙 y)}
    (hσ : SquareComm (pasteNat σK (K.mapSquare σH)) σc e₁.hom e₁'.hom)
    (hτ : SquareComm (pasteNat τK (K.mapSquare τH)) τc e₂.hom e₂'.hom) :
    SquareComm
      (unitLeg K.toPseudofunctor
        (pasteNat (K.tensorSquare σK τK) (K.mapSquare (mulSquare m σH τH))))
      (mulSquare (mul K m) (unitLeg K.toPseudofunctor σc) (unitLeg K.toPseudofunctor τc))
      (imageEnd m e₁ e₂).hom (imageEnd m e₁' e₂').hom := by
  have h : SquareComm (pasteNat (K.tensorSquare σK τK) (K.mapSquare (mulSquare m σH τH)))
      (pasteNat (C'.tensorNat σc τc)
        (pasteNat (tensorComparisonNat K.χ.hom (𝟙 x) (𝟙 y)) (K.mapSquare (mulNat m))))
      (imageEnd m e₁ e₂).hom (imageEnd m e₁' e₂').hom :=
    (SquareComm.whiskerLeft _ (SquareComm.mapComp_hom K.toPseudofunctor _ _)).comp <|
    (SquareComm.associator_inv _ _ _).comp <|
    (SquareComm.whiskerRight ((SquareComm.associator_hom _ _ _).comp <|
      (SquareComm.whiskerLeft _ (SquareComm.inv _ _ (SymBicatComp.aux2_chiMove K σH τH))).comp
        (SquareComm.associator_inv _ _ _)) _).comp <|
    (SquareComm.associator_hom _ _ _).comp <|
    SquareComm.whiskerRight ((C'.tensorator_squareComm _ _ _ _).comp
      (C'.tensorNat_squareComm hσ hτ)) _
  have h' := h.unitLeg K.toPseudofunctor
  rw [unitLeg_pasteNat K.toPseudofunctor (C'.tensorNat σc τc)] at h'
  have hl : LegsComm (C'.tensorNat σc τc)
      (C'.tensorNat (unitLeg K.toPseudofunctor σc) (unitLeg K.toPseudofunctor τc))
      (𝟙 (C'.tensorHom p q))
      (C'.tensor.map₂ ((K.mapId x).hom ×ₘ (K.mapId y).hom)) := by
    have := C'.tensorNat_legs (legsComm_unitLeg K.toPseudofunctor σc)
      (legsComm_unitLeg K.toPseudofunctor τc)
    erw [C'.tensor.map₂_id] at this
    exact this
  have hm : LegsComm
      (unitLeg K.toPseudofunctor
        (pasteNat (tensorComparisonNat K.χ.hom (𝟙 x) (𝟙 y)) (K.mapSquare (mulNat m))))
      (mulNat (mul K m))
      (C'.tensor.map₂ ((K.mapId x).hom ×ₘ (K.mapId y).hom)) (𝟙 _) :=
    core_mulNat_image K.toPseudofunctor m (C'.tensorIdIso _ _) _
      (tensorComparisonNat K.χ.hom (𝟙 x) (𝟙 y))
      (C.tensorIdIso x y) (K.χ.hom.naturality_id (x, y))
  rw [pasteNat_congr_legs hl hm] at h'
  exact h'

/-- The comparison of the ends of two identities. -/
theorem imageEnd_unitEnd :
    (whiskerRightIso (K.unitEnd x y) _ ≪≫ whiskerLeftIso _ (K.map₂Iso (mulUnitEnd m))).hom =
      (imageEnd m (idEnd K x) (idEnd K y)).hom ≫ (mulUnitEnd (mul K m)).hom := by
  exact core_move_unit K.χ.hom (a₀ := (x, y)) (C'.tensorIdIso _ _).hom
    (K.map₂ (mulUnitEnd m).hom) (K.mapComp _ _).hom (core_map₂_unit _ _ _) _
    (core_merge_unit C'.tensor (a := (K.obj x, K.obj y))
      (f := (K.map (𝟙 x) ×ₘ K.map (𝟙 y) : (K.obj x, K.obj y) ⟶ _))
      (Iso.prod (K.mapId x) (K.mapId y)).hom)

variable (x) in
/-- Identity squares of the image. -/
theorem idSquare_image :
    SquareComm
      (pasteNat (K.idSquare x) (K.mapSquare (Iso.refl (𝟙 x ≫ 𝟙 x))))
      (imageLeg K.toPseudofunctor (Iso.refl (𝟙 (K.obj x) ≫ 𝟙 (K.obj x))))
      (idEnd K x).hom (idEnd K x).hom := by
  refine SquareComm.of_inv_eq _ _ ?_
  simp only [pasteNat, idSquare, imageLeg, Pseudofunctor.mapSquare, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv,
    PrelaxFunctor.map₂Iso_inv, Iso.refl_inv, PrelaxFunctor.map₂_id]
  simp

variable {K m} in
/-- The comparison of ends is natural in the 1-cells. -/
theorem imageEnd_congr {Q₁ Q₂ : M'} {A' B' : M} {X₁ X₁' : Q₁ ⟶ K.obj A'} {X₂ X₂' : Q₂ ⟶ K.obj B'}
    {Y₁ Y₁' : A' ⟶ x} {Y₂ Y₂' : B' ⟶ y} {Z₁ Z₁' : Q₁ ⟶ K.obj x} {Z₂ Z₂' : Q₂ ⟶ K.obj y}
    {e₁ : X₁ ≫ K.map Y₁ ≅ Z₁} {e₁' : X₁' ≫ K.map Y₁' ≅ Z₁'}
    {e₂ : X₂ ≫ K.map Y₂ ≅ Z₂} {e₂' : X₂' ≫ K.map Y₂' ≅ Z₂'} {x₁ : X₁ ≅ X₁'} {x₂ : X₂ ≅ X₂'}
    {y₁ : Y₁ ≅ Y₁'} {y₂ : Y₂ ≅ Y₂'} {z₁ : Z₁ ≅ Z₁'} {z₂ : Z₂ ≅ Z₂'}
    (h₁ : (whiskerRightIso x₁ _ ≪≫ whiskerLeftIso _ (K.map₂Iso y₁)).hom ≫ e₁'.hom =
      e₁.hom ≫ z₁.hom)
    (h₂ : (whiskerRightIso x₂ _ ≪≫ whiskerLeftIso _ (K.map₂Iso y₂)).hom ≫ e₂'.hom =
      e₂.hom ≫ z₂.hom) :
    (whiskerRightIso (K.tensorEndIso x₁ x₂) _ ≪≫
        whiskerLeftIso _ (K.map₂Iso (mulEndIso m y₁ y₂))).hom ≫ (imageEnd m e₁' e₂').hom =
      (imageEnd m e₁ e₂).hom ≫ (mulEndIso (mul K m) z₁ z₂).hom := by
  exact core_move_congr K.χ.hom
    (x := C'.tensorHom X₁ X₂) (f := (Y₁ ×ₘ Y₂ : (A', B') ⟶ _))
    (f' := (Y₁' ×ₘ Y₂' : (A', B') ⟶ _)) (C'.tensorHomIso x₁ x₂).hom (Iso.prod y₁ y₂).hom
    (K.map₂ (mulEndIso m y₁ y₂).hom) _ (K.mapComp _ _).hom (core_map₂_whiskerRight _ _ _) _ _
    (C'.tensorHomIso z₁ z₂).hom
    (core_merge_congr C'.tensor (x := (X₁ ×ₘ X₂ : (Q₁, Q₂) ⟶ _))
      (x' := (X₁' ×ₘ X₂' : (Q₁, Q₂) ⟶ _))
      (f := (K.map Y₁ ×ₘ K.map Y₂ : (K.obj A', K.obj B') ⟶ _))
      (f' := (K.map Y₁' ×ₘ K.map Y₂' : (K.obj A', K.obj B') ⟶ _))
      (z := (Z₁ ×ₘ Z₂ : (Q₁, Q₂) ⟶ _)) (z' := (Z₁' ×ₘ Z₂' : (Q₁, Q₂) ⟶ _)) (Iso.prod x₁ x₂).hom
      (Iso.prod (K.map₂Iso y₁) (K.map₂Iso y₂)).hom (Iso.prod e₁ e₂).hom
      (Iso.prod e₁' e₂').hom (Iso.prod z₁ z₂).hom (Prod.ext h₁ h₂))

end Mul

section Pentagon

variable {x₁ x₂ x₃ x₄ x₁₂ x₂₃ x₃₄ x₁₂₃ x₂₃₄ x₁₂₃₄ : M}
  {χ₀₁₂ : C.tensorObj x₁ x₂ ⟶ x₁₂} {χ₀₁₃ : C.tensorObj x₁ x₂₃ ⟶ x₁₂₃}
  {χ₀₁₄ : C.tensorObj x₁ x₂₃₄ ⟶ x₁₂₃₄} {χ₀₂₃ : C.tensorObj x₁₂ x₃ ⟶ x₁₂₃}
  {χ₀₂₄ : C.tensorObj x₁₂ x₃₄ ⟶ x₁₂₃₄} {χ₀₃₄ : C.tensorObj x₁₂₃ x₄ ⟶ x₁₂₃₄}
  {χ₁₂₃ : C.tensorObj x₂ x₃ ⟶ x₂₃} {χ₁₂₄ : C.tensorObj x₂ x₃₄ ⟶ x₂₃₄}
  {χ₁₃₄ : C.tensorObj x₂₃ x₄ ⟶ x₂₃₄} {χ₂₃₄ : C.tensorObj x₃ x₄ ⟶ x₃₄}
  (ω₀₁₂₃ : C.assocApp x₁ x₂ x₃ ≫ C.tensorHom (𝟙 x₁) χ₁₂₃ ≫ χ₀₁₃ ≅
    C.tensorHom χ₀₁₂ (𝟙 x₃) ≫ χ₀₂₃)
  (ω₀₁₂₄ : C.assocApp x₁ x₂ x₃₄ ≫ C.tensorHom (𝟙 x₁) χ₁₂₄ ≫ χ₀₁₄ ≅
    C.tensorHom χ₀₁₂ (𝟙 x₃₄) ≫ χ₀₂₄)
  (ω₀₁₃₄ : C.assocApp x₁ x₂₃ x₄ ≫ C.tensorHom (𝟙 x₁) χ₁₃₄ ≫ χ₀₁₄ ≅
    C.tensorHom χ₀₁₃ (𝟙 x₄) ≫ χ₀₃₄)
  (ω₀₂₃₄ : C.assocApp x₁₂ x₃ x₄ ≫ C.tensorHom (𝟙 x₁₂) χ₂₃₄ ≫ χ₀₂₄ ≅
    C.tensorHom χ₀₂₃ (𝟙 x₄) ≫ χ₀₃₄)
  (ω₁₂₃₄ : C.assocApp x₂ x₃ x₄ ≫ C.tensorHom (𝟙 x₂) χ₂₃₄ ≫ χ₁₂₄ ≅
    C.tensorHom χ₁₂₃ (𝟙 x₄) ≫ χ₁₃₄)

variable (χ₀₁₂ χ₀₂₃) in
/-- The comparison of the end `(m ⊗ 1) ≫ l` is a comparison of ends. -/
theorem leftEnd_eq :
    leftEnd K χ₀₁₂ χ₀₂₃ =
      imageEnd χ₀₂₃ (X₁ := K.χApp x₁ x₂) (Y₁ := χ₀₁₂) (Iso.refl _) (idEnd K x₃) :=
  core_move_merge K.χ.hom (g := (χ₀₁₂ ×ₘ 𝟙 x₃ : (C.tensorObj x₁ x₂, x₃) ⟶ _)) (K.mapComp _ _) _

variable (χ₁₂₃ χ₀₁₃) in
/-- The comparison of the end `(1 ⊗ n) ≫ r` is a comparison of ends. -/
theorem rightEnd_eq :
    rightEnd K χ₁₂₃ χ₀₁₃ =
      imageEnd χ₀₁₃ (X₂ := K.χApp x₂ x₃) (Y₂ := χ₁₂₃) (idEnd K x₁) (Iso.refl _) :=
  core_move_merge K.χ.hom (g := (𝟙 x₁ ×ₘ χ₁₂₃ : (x₁, C.tensorObj x₂ x₃) ⟶ _)) (K.mapComp _ _) _

/-- The square of `ω ⊗ 1` of the image. -/
theorem pentagonFirst_image :
    SquareComm
      (unitLeg K.toPseudofunctor
        (pasteNat (K.pentagonFirst x₁ x₂ x₃ x₄)
          (K.mapSquare (pentagonFirst C (χ₀₃₄ := χ₀₃₄) ω₀₁₂₃))))
      (pentagonFirst C' (χ₀₃₄ := mul K χ₀₃₄) (imageAssoc K ω₀₁₂₃))
      (imageEnd χ₀₃₄ (leftEnd K χ₀₁₂ χ₀₂₃) (idEnd K x₄)).hom
      (imageEnd χ₀₃₄ (rightEnd K χ₁₂₃ χ₀₁₃) (idEnd K x₄)).hom := by
  have h := mulSquare_image K χ₀₃₄ (assocSquare_image K ω₀₁₂₃) (idSquare_image K x₄)
  rw [unitLeg_imageLeg, unitLeg_imageLeg] at h
  exact h

/-- The square of `1 ⊗ ω` of the image. -/
theorem pentagonLast_image :
    SquareComm
      (unitLeg K.toPseudofunctor
        (pasteNat (K.pentagonLast x₁ x₂ x₃ x₄)
          (K.mapSquare (pentagonLast C (χ₀₁₄ := χ₀₁₄) ω₁₂₃₄))))
      (pentagonLast C' (χ₀₁₄ := mul K χ₀₁₄) (imageAssoc K ω₁₂₃₄))
      (imageEnd χ₀₁₄ (idEnd K x₁) (leftEnd K χ₁₂₃ χ₁₃₄)).hom
      (imageEnd χ₀₁₄ (idEnd K x₁) (rightEnd K χ₂₃₄ χ₁₂₄)).hom := by
  have h := mulSquare_image K χ₀₁₄ (idSquare_image K x₁) (assocSquare_image K ω₁₂₃₄)
  rw [unitLeg_imageLeg, unitLeg_imageLeg] at h
  exact h

/-- The middle square of (HTA1) of the image. -/
theorem pentagonMiddle_image :
    SquareComm
      (unitLeg K.toPseudofunctor
        (pasteNat (K.pentagonMiddle x₁ x₂ x₃ x₄)
          (K.mapSquare (assocSquareAt ω₀₁₃₄ (𝟙 x₁) χ₁₂₃ (𝟙 x₄)))))
      (assocSquareAt (imageAssoc K ω₀₁₃₄) (𝟙 _) (mul K χ₁₂₃) (𝟙 _))
      (imageEnd χ₀₃₄ (rightEnd K χ₁₂₃ χ₀₁₃) (idEnd K x₄)).hom
      (imageEnd χ₀₁₄ (idEnd K x₁) (leftEnd K χ₁₂₃ χ₁₃₄)).hom := by
  rw [leftEnd_eq, rightEnd_eq]
  exact assocSquareAt_image K ω₀₁₃₄ (idEnd K x₁) (X₂ := K.χApp x₂ x₃) (Y₂ := χ₁₂₃)
    (Iso.refl _) (idEnd K x₄)

/-- The second square of (HTA1) of the image. -/
theorem pentagonSecond_image :
    SquareComm
      (unitLeg K.toPseudofunctor
        (pasteNat (K.pentagonSecond x₁ x₂ x₃ x₄)
          (K.mapSquare (pentagonSecond C (χ₀₁₂ := χ₀₁₂) ω₀₂₃₄))))
      (pentagonSecond C' (χ₀₁₂ := mul K χ₀₁₂) (imageAssoc K ω₀₂₃₄))
      (imageEnd χ₀₃₄ (leftEnd K χ₀₁₂ χ₀₂₃) (idEnd K x₄)).hom
      (imageEnd χ₀₂₄ (X₁ := K.χApp x₁ x₂) (Y₁ := χ₀₁₂)
        (X₂ := K.χApp x₃ x₄) (Y₂ := χ₂₃₄) (Iso.refl _) (Iso.refl _)).hom := by
  have hω := assocSquareAt_image K ω₀₂₃₄ (X₁ := K.χApp x₁ x₂) (Y₁ := χ₀₁₂)
    (Iso.refl _) (idEnd K x₃) (idEnd K x₄)
  have hc := SquareComm.pasteNat_conjSquare K.toPseudofunctor
    (K.ωSquareAt (K.χApp x₁ x₂) (𝟙 (K.obj x₃)) (𝟙 (K.obj x₄)))
    (assocSquareAt ω₀₂₃₄ χ₀₁₂ (𝟙 x₃) (𝟙 x₄)) (Iso.refl _)
    (K.tensorEndIso (Iso.refl _) (K.unitEnd x₃ x₄)) (Iso.refl _)
    (mulEndIso χ₀₂₄ (Iso.refl _) (mulUnitEnd χ₂₃₄))
  have h := (((SquareComm.inv _ _ hc).unitLeg K.toPseudofunctor).comp hω).comp
    (conjSquare_squareComm _ (Iso.refl _)
      (mulEndIso (mul K χ₀₂₄) (Iso.refl _) (mulUnitEnd (mul K χ₂₃₄))))
  refine (congrArg₂ (SquareComm _ _) ?_ ?_).mp h
  · rw [leftEnd_eq]
    exact core_refl_end _ _
  · exact core_inv_comp _ (imageEnd_congr (core_refl_congr _ _ _) ((Category.comp_id _).trans
      (imageEnd_unitEnd K χ₂₃₄)))

/-- The fourth square of (HTA1) of the image. -/
theorem pentagonFourth_image :
    SquareComm
      (unitLeg K.toPseudofunctor
        (pasteNat (K.pentagonFourth x₁ x₂ x₃ x₄)
          (K.mapSquare (pentagonFourth C (χ₂₃₄ := χ₂₃₄) ω₀₁₂₄))))
      (pentagonFourth C' (χ₂₃₄ := mul K χ₂₃₄) (imageAssoc K ω₀₁₂₄))
      (imageEnd χ₀₂₄ (X₁ := K.χApp x₁ x₂) (Y₁ := χ₀₁₂)
        (X₂ := K.χApp x₃ x₄) (Y₂ := χ₂₃₄) (Iso.refl _) (Iso.refl _)).hom
      (imageEnd χ₀₁₄ (idEnd K x₁) (rightEnd K χ₂₃₄ χ₁₂₄)).hom := by
  have hω := assocSquareAt_image K ω₀₁₂₄ (X₃ := K.χApp x₃ x₄) (Y₃ := χ₂₃₄)
    (idEnd K x₁) (idEnd K x₂) (Iso.refl _)
  have hc := SquareComm.pasteNat_conjSquare K.toPseudofunctor
    (K.ωSquareAt (𝟙 (K.obj x₁)) (𝟙 (K.obj x₂)) (K.χApp x₃ x₄))
    (assocSquareAt ω₀₁₂₄ (𝟙 x₁) (𝟙 x₂) χ₂₃₄)
    (K.tensorEndIso (K.unitEnd x₁ x₂) (Iso.refl _)) (Iso.refl _)
    (mulEndIso χ₀₂₄ (mulUnitEnd χ₀₁₂) (Iso.refl _)) (Iso.refl _)
  have h := (((SquareComm.inv _ _ hc).unitLeg K.toPseudofunctor).comp hω).comp
    (conjSquare_squareComm _ (mulEndIso (mul K χ₀₂₄) (mulUnitEnd (mul K χ₀₁₂)) (Iso.refl _))
      (Iso.refl _))
  refine (congrArg₂ (SquareComm _ _) ?_ ?_).mp h
  · exact core_inv_comp _ (imageEnd_congr ((Category.comp_id _).trans (imageEnd_unitEnd K χ₀₁₂))
      (core_refl_congr _ _ _))
  · rw [rightEnd_eq]
    exact core_refl_end _ _

/-- A relation between the legs of two pastings comes from one between the legs of their first
squares, if the second end is an equivalence. -/
theorem legsComm_pasteNat_iff {D : Type*} [Bicategory D] {a b c a' b' c' : D} {u u' : a ⟶ a'}
    {v v' : b ⟶ b'} {w w' : c ⟶ c'} {x : a ⟶ b} {x' : a' ⟶ b'} {y : b ⟶ c} {y' : b' ⟶ c'}
    {s : u ⟶ u'} {t : v ⟶ v'} {r : w ⟶ w'} {n : u ≫ x' ≅ x ≫ v} {n' : u' ≫ x' ≅ x ≫ v'}
    {m : v ≫ y' ≅ y ≫ w} {m' : v' ≫ y' ≅ y ≫ w'} (hy : Bicategory.IsEquivalence y')
    (hm : LegsComm m m' t r) :
    LegsComm (pasteNat n m) (pasteNat n' m') s r ↔ LegsComm n n' s t := by
  refine ⟨fun h => ?_, fun h => SymBicatComp.core_pasteNat_natural _ _ _ h hm⟩
  obtain ⟨y'', ⟨η⟩, ⟨ε⟩⟩ := hy
  apply (Bicategory.Equivalence.mkOfAdjointifyCounit η ε).whiskerRight_cancel
  change (s ▷ x' ≫ n'.hom) ▷ y' = (n.hom ≫ x ◁ t) ▷ y'
  unfold LegsComm at h hm
  have h' : (α_ _ _ _).inv ≫ (s ▷ x' ≫ n'.hom) ▷ y' ≫ (α_ _ _ _).hom ≫ x ◁ m'.hom ≫
        (α_ _ _ _).inv =
      (α_ _ _ _).inv ≫ (n.hom ≫ x ◁ t) ▷ y' ≫ (α_ _ _ _).hom ≫ x ◁ m'.hom ≫ (α_ _ _ _).inv := by
    calc
      _ = s ▷ (x' ≫ y') ≫ (pasteNat n' m').hom := by simp [pasteNat]
      _ = (α_ _ _ _).inv ≫ n.hom ▷ y' ≫ (α_ _ _ _).hom ≫ x ◁ (m.hom ≫ y ◁ r) ≫
          (α_ _ _ _).inv := by rw [h]; simp [pasteNat]
      _ = _ := by rw [← hm]; simp
  exact (cancel_mono _).1 ((cancel_epi _).1 h')

/-- (HTA1) at the image of a string is (HTA1) of `K` at its four arrows, if (HTA1) holds at the
string and its comparisons are equivalences. -/
theorem hta1_image_iff {ι : Type u₀} {ι' : Type u₀'} (a b c d e : (indiscreteTricategory ι C).Obj)
    (a' b' c' d' e' : (indiscreteTricategory ι' C').Obj) (h₀₁₄ : Bicategory.IsEquivalence χ₀₁₄)
    (h₁₂₄ : Bicategory.IsEquivalence χ₁₂₄) (h₂₃₄ : Bicategory.IsEquivalence χ₂₃₄)
    (h : Trifunctor.hta1Left (𝒯 := indiscreteTricategory ι C) (a := a) (b := b) (c := c) (d := d)
          (e := e) ω₀₁₂₃ ω₀₁₃₄ ω₁₂₃₄ =
        Trifunctor.hta1Right (𝒯 := indiscreteTricategory ι C) (a := a) (b := b) (c := c) (d := d)
          (e := e) ω₀₁₂₄ ω₀₂₃₄ (Iso.refl (𝟙 x₁₂₃₄))) :
    Trifunctor.hta1Left (𝒯 := indiscreteTricategory ι' C') (a := a') (b := b') (c := c') (d := d')
          (e := e') (imageAssoc K ω₀₁₂₃) (imageAssoc K ω₀₁₃₄) (imageAssoc K ω₁₂₃₄) =
        Trifunctor.hta1Right (𝒯 := indiscreteTricategory ι' C') (a := a') (b := b') (c := c')
          (d := d') (e := e') (imageAssoc K ω₀₁₂₄) (imageAssoc K ω₀₂₃₄)
          (Iso.refl (𝟙 (K.obj x₁₂₃₄))) ↔
      K.hta1Left C'.pentagonator x₁ x₂ x₃ x₄ = K.hta1Right C.pentagonator x₁ x₂ x₃ x₄ := by
  rw [hta1_iff_legsComm] at h ⊢
  rw [hta1Left_eq, hta1Right_eq, Iso.cancel_iso_hom_left, Iso.cancel_iso_hom_right,
    ← legsComm_iff_inv]
  have hM := (K.toPseudofunctor.mapSquare_sqVPaste₃ _ _ _).comp
    ((K.toPseudofunctor.mapSquare_legsComm h).comp
      (LegsComm.inv (K.mapComp _ _).symm (K.mapComp _ _).symm
        (K.toPseudofunctor.mapSquare_sqVPaste _ _)))
  have hY : Bicategory.IsEquivalence
      (K.map (mulEnd χ₀₁₄ (𝟙 x₁) (C.tensorHom (𝟙 x₂) χ₂₃₄ ≫ χ₁₂₄))) :=
    isEquivalence_pseudofunctor_map _ ((isEquivalence_tensorHom _ (.id _)
      ((isEquivalence_tensorHom _ (.id _) h₂₃₄).comp h₁₂₄)).comp h₀₁₄)
  refine Iff.trans ?_ (legsComm_pasteNat_iff hY hM)
  rw [pasteNat_sqVPaste, pasteNat_sqVPaste, pasteNat_sqVPaste]
  refine Iff.trans ?_ (LegsComm.unitLegs₃_iff K.toPseudofunctor rfl).symm
  have h₁ := (pentagonFirst_image K (χ₀₃₄ := χ₀₃₄) ω₀₁₂₃).sqVPaste
    ((pentagonMiddle_image K ω₀₁₃₄).sqVPaste (pentagonLast_image K (χ₀₁₄ := χ₀₁₄) ω₁₂₃₄))
  have h₂ := (pentagonSecond_image K (χ₀₁₂ := χ₀₁₂) ω₀₂₃₄).sqVPaste
    (pentagonFourth_image K (χ₂₃₄ := χ₂₃₄) ω₀₁₂₄)
  exact ⟨LegsComm.congr_ends (imageEnd _ _ _).symm (imageEnd _ _ _).symm (SquareComm.inv _ _ h₁)
    (SquareComm.inv _ _ h₂), LegsComm.congr_ends _ _ h₁ h₂⟩

end Pentagon

end RefinedNotions.SegalForm
