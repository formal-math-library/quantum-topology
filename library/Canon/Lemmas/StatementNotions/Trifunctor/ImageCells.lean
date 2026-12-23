/-
Constraint cells of composites, carried along a monoidal homomorphism.
-/
import Canon.Lemmas.FurtherTheory.Bicategory.ComparisonPasting
import Canon.Lemmas.Supplements.Bicategory.CompositeCells
import Canon.Lemmas.StatementNotions.HomomorphismStrings.Triangles

/-!
# Constraint cells carried along a homomorphism

Let `F` be a homomorphism of bicategories with tensor products, with comparisons
`χ : F X ⊗ F Y ⟶ F (X ⊗ Y)` and `ι : 1 ⟶ F 1`. A 1-morphism `c : X ⊗ Y ⟶ Z`, which makes `Z` a
composite of `X` and `Y`, has the image `χ ≫ F c`. This file carries the constraint cells of such
composites along `F`.

* `StatementNotions.ImageCells.assoc`, `StatementNotions.ImageCells.left`,
  `StatementNotions.ImageCells.right`: the images of the cells of associativity and of the units,
  pasted from those of `F`.
* `StatementNotions.ImageCells.assoc_natural`, `StatementNotions.ImageCells.left_natural`,
  `StatementNotions.ImageCells.right_natural`: they are natural if the cells are.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory TensorComparison SymBicatComp Supplements.CompositeCells
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace StatementNotions.ImageCells

open HomomorphismStrings.ImageString (rightFig)

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {S : TensorAssociator M} {S' : TensorAssociator M'} {F : M ⥤ᵖ M'}
  (χ : (F.prod F).comp S'.tensor ⟶ S.tensor.comp F)

section Moves

variable {P : M'} {X Y : M}

/-- The comparison `χ` moved past `F c`, on the left of an object. -/
def moveLeft (f : P ⟶ F.obj X) (c : X ⟶ Y) (Z : M) :
    S'.tensorHom (f ≫ F.map c) (𝟙 (F.obj Z)) ≫ χApp χ Y Z ≅
      S'.tensorHom f (𝟙 (F.obj Z)) ≫ χApp χ X Z ≫ F.map (S.tensorHom c (𝟙 Z)) :=
  whiskerRightIso (compTensorId S' f (F.map c) (F.obj Z)) _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ (natTensorId χ c Z)

/-- The comparison `χ` moved past `F c`, on the right of an object. -/
def moveRight (Z : M) (f : P ⟶ F.obj X) (c : X ⟶ Y) :
    S'.tensorHom (𝟙 (F.obj Z)) (f ≫ F.map c) ≫ χApp χ Z Y ≅
      S'.tensorHom (𝟙 (F.obj Z)) f ≫ χApp χ Z X ≫ F.map (S.tensorHom (𝟙 Z) c) :=
  whiskerRightIso (idTensorComp S' (F.obj Z) f (F.map c)) _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ (natIdTensor χ Z c)

end Moves

section Cells

variable {X Y Z XY YZ XYZ : M} {c₀₁₂ : S.tensorObj X Y ⟶ XY} {c₀₂₃ : S.tensorObj XY Z ⟶ XYZ}
  {c₁₂₃ : S.tensorObj Y Z ⟶ YZ} {c₀₁₃ : S.tensorObj X YZ ⟶ XYZ}

/-- The image of a cell of associativity: the comparison `χ` is moved past `F c`, and then come the
cell `ω` of the homomorphism and the image of the cell. -/
def assoc (ω : ∀ X Y Z, AssocCell χ X Y Z)
    (e : S.assocApp X Y Z ≫ S.tensorHom (𝟙 X) c₁₂₃ ≫ c₀₁₃ ≅ S.tensorHom c₀₁₂ (𝟙 Z) ≫ c₀₂₃) :
    S'.assocApp (F.obj X) (F.obj Y) (F.obj Z) ≫
        S'.tensorHom (𝟙 (F.obj X)) (χApp χ Y Z ≫ F.map c₁₂₃) ≫ χApp χ X YZ ≫ F.map c₀₁₃ ≅
      S'.tensorHom (χApp χ X Y ≫ F.map c₀₁₂) (𝟙 (F.obj Z)) ≫ χApp χ XY Z ≫ F.map c₀₂₃ :=
  (whiskerLeftIso _ ((α_ _ _ _).symm ≪≫
        whiskerRightIso (moveRight χ X (χApp χ Y Z) c₁₂₃ ≪≫ (α_ _ _ _).symm) _ ≪≫ α_ _ _ _) ≪≫
      (α_ _ _ _).symm) ≪≫
    whiskerRightIso (ωFig χ ω X Y Z ≪≫ (α_ _ _ _).symm) _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ ((F.mapComp₃ _ _ _).symm ≪≫ F.map₂Iso e ≪≫ F.mapComp _ _) ≪≫
    (α_ _ _ _).symm ≪≫
    whiskerRightIso (α_ _ _ _ ≪≫ (moveLeft χ (χApp χ X Y) c₀₁₂ Z).symm) _ ≪≫ α_ _ _ _

end Cells

section Units

variable {U : TensorUnit S} {U' : TensorUnit S'} {ι : U'.unit ⟶ F.obj U.unit} {X I : M}
  {i : U.unit ⟶ I}

/-- The image of a cell of a left unit. -/
def left {c : S.tensorObj I X ⟶ X} (γ : ∀ X, LeftUnitCell χ ι X)
    (e : S.tensorHom i (𝟙 X) ≫ c ≅ U.lApp X) :
    S'.tensorHom (ι ≫ F.map i) (𝟙 (F.obj X)) ≫ χApp χ I X ≫ F.map c ≅ U'.lApp (F.obj X) :=
  ((α_ _ _ _).symm ≪≫ whiskerRightIso (moveLeft χ ι i X ≪≫ (α_ _ _ _).symm) _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ ((F.mapComp _ _).symm ≪≫ F.map₂Iso e) ≪≫ α_ _ _ _) ≪≫ γFig χ ι γ X

/-- The image of a cell of a right unit. -/
def right {c : S.tensorObj X I ⟶ X} (δ : ∀ X, RightUnitCell χ ι X)
    (e : S.tensorHom (𝟙 X) i ≫ c ≅ U.rApp X) :
    S'.tensorHom (𝟙 (F.obj X)) (ι ≫ F.map i) ≫ χApp χ X I ≫ F.map c ≅ U'.rApp (F.obj X) :=
  ((α_ _ _ _).symm ≪≫ whiskerRightIso (moveRight χ X ι i ≪≫ (α_ _ _ _).symm) _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ ((F.mapComp _ _).symm ≪≫ F.map₂Iso e) ≪≫ α_ _ _ _) ≪≫ rightFig δ X

end Units

section Equality

variable {X Y Z XY YZ XYZ X' Y' Z' XY' YZ' XYZ' : M}

/-- The images of equal cells of associativity are equal. -/
theorem assoc_heq (ω : ∀ X Y Z, AssocCell χ X Y Z) (hX : X = X') (hY : Y = Y') (hZ : Z = Z')
    (hXY : XY = XY') (hYZ : YZ = YZ') (hXYZ : XYZ = XYZ') {c₀₁₂ : S.tensorObj X Y ⟶ XY}
    {c₀₂₃ : S.tensorObj XY Z ⟶ XYZ} {c₁₂₃ : S.tensorObj Y Z ⟶ YZ} {c₀₁₃ : S.tensorObj X YZ ⟶ XYZ}
    {c₀₁₂' : S.tensorObj X' Y' ⟶ XY'} {c₀₂₃' : S.tensorObj XY' Z' ⟶ XYZ'}
    {c₁₂₃' : S.tensorObj Y' Z' ⟶ YZ'} {c₀₁₃' : S.tensorObj X' YZ' ⟶ XYZ'} (h₀₁₂ : c₀₁₂ ≍ c₀₁₂')
    (h₀₂₃ : c₀₂₃ ≍ c₀₂₃') (h₁₂₃ : c₁₂₃ ≍ c₁₂₃') (h₀₁₃ : c₀₁₃ ≍ c₀₁₃')
    {e : S.assocApp X Y Z ≫ S.tensorHom (𝟙 X) c₁₂₃ ≫ c₀₁₃ ≅ S.tensorHom c₀₁₂ (𝟙 Z) ≫ c₀₂₃}
    {e' : S.assocApp X' Y' Z' ≫ S.tensorHom (𝟙 X') c₁₂₃' ≫ c₀₁₃' ≅
      S.tensorHom c₀₁₂' (𝟙 Z') ≫ c₀₂₃'} (he : e ≍ e') :
    assoc χ ω e ≍ assoc χ ω e' := by
  subst hX hY hZ hXY hYZ hXYZ
  obtain rfl := eq_of_heq h₀₁₂
  obtain rfl := eq_of_heq h₀₂₃
  obtain rfl := eq_of_heq h₁₂₃
  obtain rfl := eq_of_heq h₀₁₃
  rw [eq_of_heq he]

variable {U : TensorUnit S} {U' : TensorUnit S'} {ι : U'.unit ⟶ F.obj U.unit} {I I' : M}
  {i : U.unit ⟶ I} {i' : U.unit ⟶ I'}

/-- The images of equal cells of a left unit are equal. -/
theorem left_heq (γ : ∀ X, LeftUnitCell χ ι X) (hX : X = X') (hI : I = I') (hi : i ≍ i')
    {c : S.tensorObj I X ⟶ X} {c' : S.tensorObj I' X' ⟶ X'} (hc : c ≍ c')
    {e : S.tensorHom i (𝟙 X) ≫ c ≅ U.lApp X} {e' : S.tensorHom i' (𝟙 X') ≫ c' ≅ U.lApp X'}
    (he : e ≍ e') : left χ γ e ≍ left χ γ e' := by
  subst hX hI
  obtain rfl := eq_of_heq hi
  obtain rfl := eq_of_heq hc
  rw [eq_of_heq he]

/-- The images of equal cells of a right unit are equal. -/
theorem right_heq (δ : ∀ X, RightUnitCell χ ι X) (hX : X = X') (hI : I = I') (hi : i ≍ i')
    {c : S.tensorObj X I ⟶ X} {c' : S.tensorObj X' I' ⟶ X'} (hc : c ≍ c')
    {e : S.tensorHom (𝟙 X) i ≫ c ≅ U.rApp X} {e' : S.tensorHom (𝟙 X') i' ≫ c' ≅ U.rApp X'}
    (he : e ≍ e') : right χ δ e ≍ right χ δ e' := by
  subst hX hI
  obtain rfl := eq_of_heq hi
  obtain rfl := eq_of_heq hc
  rw [eq_of_heq he]

end Equality

section Naturality

/-- The naturality squares of `χ` are natural in the squares. -/
theorem tensorComparisonNat_natural {a a' b b' c c' d d' : M} {p₁ : a ⟶ a'} {x₁' : a' ⟶ c'}
    {x₁ : a ⟶ c} {q₁ : c ⟶ c'} {p₂ : b ⟶ b'} {x₂' : b' ⟶ d'} {x₂ : b ⟶ d} {q₂ : d ⟶ d'}
    (n₁ : p₁ ≫ x₁' ≅ x₁ ≫ q₁) (n₂ : p₂ ≫ x₂' ≅ x₂ ≫ q₂) :
    aux2_IsoNat (pasteNat (S'.tensorNat (F.mapSquare n₁) (F.mapSquare n₂))
        (tensorComparisonNat χ q₁ q₂))
      (pasteNat (tensorComparisonNat χ p₁ p₂) (F.mapSquare (S.tensorNat n₁ n₂)))
      (tensorComparisonNat χ x₁ x₂).hom (tensorComparisonNat χ x₁' x₂').hom := by
  have h := aux2_strongNat χ (p := p₁ ×ₘ p₂) (x' := x₁' ×ₘ x₂') (x := x₁ ×ₘ x₂)
    (q := q₁ ×ₘ q₂) (Iso.prod n₁ n₂)
  rw [comp_mapSquare, comp_mapSquare] at h
  exact h

variable {P P' : M'} {X X' Y Y' Z Z' : M} {p : P ⟶ P'} {g : X ⟶ X'} {g' : Y ⟶ Y'}
  {f : P ⟶ F.obj X} {f' : P' ⟶ F.obj X'} {c : X ⟶ Y} {c' : X' ⟶ Y'}

theorem moveLeft_natural (n₁ : p ≫ f' ≅ f ≫ F.map g) (n₂ : g ≫ c' ≅ c ≫ g') (h : Z ⟶ Z') :
    aux2_IsoNat (pasteNat (S'.tensorNat (pasteNat n₁ (F.mapSquare n₂)) (idNat (F.map h)))
        (tensorComparisonNat χ g' h))
      (pasteNat (S'.tensorNat n₁ (idNat (F.map h)))
        (pasteNat (tensorComparisonNat χ g h) (F.mapSquare (S.tensorNat n₂ (idNat h)))))
      (moveLeft χ f c Z).hom (moveLeft χ f' c' Z').hom := by
  refine aux2_comp (aux2_whiskerRight _ (aux2_comp (aux2_tensorHom S' (aux2_id _)
    (aux2_unitor _)) (aux2_tensorator S' _ _ _ _))) ?_
  refine aux2_comp (aux2_assoc _ _ _) (aux2_whiskerLeft _ ?_)
  exact aux2_comp (aux2_whiskerRight _ (aux2_tensorHom S' (aux2_id _) (aux2_mapId F h)))
    (tensorComparisonNat_natural χ _ _)

theorem moveRight_natural (h : Z ⟶ Z') (n₁ : p ≫ f' ≅ f ≫ F.map g) (n₂ : g ≫ c' ≅ c ≫ g') :
    aux2_IsoNat (pasteNat (S'.tensorNat (idNat (F.map h)) (pasteNat n₁ (F.mapSquare n₂)))
        (tensorComparisonNat χ h g'))
      (pasteNat (S'.tensorNat (idNat (F.map h)) n₁)
        (pasteNat (tensorComparisonNat χ h g) (F.mapSquare (S.tensorNat (idNat h) n₂))))
      (moveRight χ Z f c).hom (moveRight χ Z' f' c').hom := by
  refine aux2_comp (aux2_whiskerRight _ (aux2_comp (aux2_tensorHom S' (aux2_unitor _)
    (aux2_id _)) (aux2_tensorator S' _ _ _ _))) ?_
  refine aux2_comp (aux2_assoc _ _ _) (aux2_whiskerLeft _ ?_)
  exact aux2_comp (aux2_whiskerRight _ (aux2_tensorHom S' (aux2_mapId F h) (aux2_id _)))
    (tensorComparisonNat_natural χ _ _)

end Naturality

section Naturality

variable {X Y Z XY YZ XYZ X' Y' Z' XY' YZ' XYZ' : M} {f : X ⟶ X'} {g : Y ⟶ Y'} {h : Z ⟶ Z'}

section Assoc

variable {f₀₂ : XY ⟶ XY'} {f₁₃ : YZ ⟶ YZ'} {f₀₃ : XYZ ⟶ XYZ'}
  {c₀₁₂ : S.tensorObj X Y ⟶ XY} {c₀₂₃ : S.tensorObj XY Z ⟶ XYZ} {c₁₂₃ : S.tensorObj Y Z ⟶ YZ}
  {c₀₁₃ : S.tensorObj X YZ ⟶ XYZ} {c₀₁₂' : S.tensorObj X' Y' ⟶ XY'}
  {c₀₂₃' : S.tensorObj XY' Z' ⟶ XYZ'} {c₁₂₃' : S.tensorObj Y' Z' ⟶ YZ'}
  {c₀₁₃' : S.tensorObj X' YZ' ⟶ XYZ'}
  {n₀₁₂ : S.tensorHom f g ≫ c₀₁₂' ≅ c₀₁₂ ≫ f₀₂} {n₀₂₃ : S.tensorHom f₀₂ h ≫ c₀₂₃' ≅ c₀₂₃ ≫ f₀₃}
  {n₁₂₃ : S.tensorHom g h ≫ c₁₂₃' ≅ c₁₂₃ ≫ f₁₃} {n₀₁₃ : S.tensorHom f f₁₃ ≫ c₀₁₃' ≅ c₀₁₃ ≫ f₀₃}
  {ω : ∀ X Y Z, AssocCell χ X Y Z}
  {e : S.assocApp X Y Z ≫ S.tensorHom (𝟙 X) c₁₂₃ ≫ c₀₁₃ ≅ S.tensorHom c₀₁₂ (𝟙 Z) ≫ c₀₂₃}
  {e' : S.assocApp X' Y' Z' ≫ S.tensorHom (𝟙 X') c₁₂₃' ≫ c₀₁₃' ≅
    S.tensorHom c₀₁₂' (𝟙 Z') ≫ c₀₂₃'}

/-- The image of a natural cell of associativity is natural. -/
theorem assoc_natural (hω : AssocCellNatural χ ω)
    (he : aux2_IsoNat (pasteNat (S.assocNat f g h) (pasteNat (S.tensorNat (idNat f) n₁₂₃) n₀₁₃))
      (pasteNat (S.tensorNat n₀₁₂ (idNat h)) n₀₂₃) e.hom e'.hom) :
    aux2_IsoNat
      (pasteNat (S'.assocNat (F.map f) (F.map g) (F.map h))
        (pasteNat (S'.tensorNat (idNat (F.map f))
            (pasteNat (tensorComparisonNat χ g h) (F.mapSquare n₁₂₃)))
          (pasteNat (tensorComparisonNat χ f f₁₃) (F.mapSquare n₀₁₃))))
      (pasteNat (S'.tensorNat (pasteNat (tensorComparisonNat χ f g) (F.mapSquare n₀₁₂))
          (idNat (F.map h))) (pasteNat (tensorComparisonNat χ f₀₂ h) (F.mapSquare n₀₂₃)))
      (assoc χ ω e).hom (assoc χ ω e').hom := by
  refine aux2_comp (aux2_comp (aux2_whiskerLeft _ (aux2_comp (aux2_inv (aux2_assoc _ _ _))
    (aux2_comp (aux2_whiskerRight _ (aux2_comp (moveRight_natural χ f _ _)
      (aux2_inv (aux2_assoc _ _ _)))) (aux2_assoc _ _ _)))) (aux2_inv (aux2_assoc _ _ _))) ?_
  refine aux2_comp (aux2_whiskerRight _ (aux2_comp (aux2_inv (hω f g h))
    (aux2_inv (aux2_assoc _ _ _)))) ?_
  refine aux2_comp (aux2_assoc _ _ _) ?_
  refine aux2_comp (aux2_whiskerLeft _ (aux2_comp (aux2_comp
    (aux2_inv (aux2_whiskerLeft _ (aux2_mapComp F _ _))) (aux2_inv (aux2_mapComp F _ _)))
    (aux2_comp (aux2_map₂ F he) (aux2_mapComp F _ _)))) ?_
  refine aux2_comp (aux2_inv (aux2_assoc _ _ _)) ?_
  refine aux2_comp (aux2_whiskerRight _ (aux2_comp (aux2_assoc _ _ _)
    (aux2_inv (moveLeft_natural χ _ _ h)))) ?_
  exact aux2_assoc _ _ _

end Assoc

section Units

variable {U : TensorUnit S} {U' : TensorUnit S'} (ι : U'.unit ⟶ F.obj U.unit)

/-- The naturality square of `ι` at the identity of the unit. -/
abbrev unitNat : 𝟙 U'.unit ≫ ι ≅ ι ≫ F.map (𝟙 U.unit) :=
  λ_ ι ≪≫ (ρ_ ι).symm ≪≫ whiskerLeftIso ι (F.mapId U.unit).symm

variable {ι} {I I' : M} {i : U.unit ⟶ I} {i' : U.unit ⟶ I'} {k : I ⟶ I'}
  {nᵢ : 𝟙 U.unit ≫ i' ≅ i ≫ k}

/-- The image of a natural cell of a left unit is natural. -/
theorem left_natural {c : S.tensorObj I X ⟶ X} {c' : S.tensorObj I' X' ⟶ X'}
    {n : S.tensorHom k f ≫ c' ≅ c ≫ f} {γ : ∀ X, LeftUnitCell χ ι X}
    (hγ : LeftUnitCellNatural χ ι γ) {e : S.tensorHom i (𝟙 X) ≫ c ≅ U.lApp X}
    {e' : S.tensorHom i' (𝟙 X') ≫ c' ≅ U.lApp X'}
    (he : aux2_IsoNat (pasteNat (S.tensorNat nᵢ (idNat f)) n) (U.lNat f) e.hom e'.hom) :
    aux2_IsoNat
      (pasteNat (S'.tensorNat (pasteNat (unitNat ι) (F.mapSquare nᵢ)) (idNat (F.map f)))
        (pasteNat (tensorComparisonNat χ k f) (F.mapSquare n)))
      (U'.lNat (F.map f)) (left χ γ e).hom (left χ γ e').hom := by
  refine aux2_comp (aux2_comp (aux2_inv (aux2_assoc _ _ _)) ?_) (aux2_inv (hγ f))
  refine aux2_comp (aux2_whiskerRight _ (aux2_comp (moveLeft_natural χ _ _ f)
    (aux2_inv (aux2_assoc _ _ _)))) ?_
  refine aux2_comp (aux2_assoc _ _ _) (aux2_comp ?_ (aux2_assoc _ _ _))
  exact aux2_whiskerLeft _ (aux2_comp (aux2_inv (aux2_mapComp F _ _)) (aux2_map₂ F he))

/-- The image of a natural cell of a right unit is natural. -/
theorem right_natural {c : S.tensorObj X I ⟶ X} {c' : S.tensorObj X' I' ⟶ X'}
    {n : S.tensorHom f k ≫ c' ≅ c ≫ f} {δ : ∀ X, RightUnitCell χ ι X}
    (hδ : RightUnitCellNatural χ ι δ) {e : S.tensorHom (𝟙 X) i ≫ c ≅ U.rApp X}
    {e' : S.tensorHom (𝟙 X') i' ≫ c' ≅ U.rApp X'}
    (he : aux2_IsoNat (pasteNat (S.tensorNat (idNat f) nᵢ) n) (U.rNat f) e.hom e'.hom) :
    aux2_IsoNat
      (pasteNat (S'.tensorNat (idNat (F.map f)) (pasteNat (unitNat ι) (F.mapSquare nᵢ)))
        (pasteNat (tensorComparisonNat χ f k) (F.mapSquare n)))
      (U'.rNat (F.map f)) (right χ δ e).hom (right χ δ e').hom := by
  refine aux2_comp (aux2_comp (aux2_inv (aux2_assoc _ _ _)) ?_) (hδ f)
  refine aux2_comp (aux2_whiskerRight _ (aux2_comp (moveRight_natural χ f _ _)
    (aux2_inv (aux2_assoc _ _ _)))) ?_
  refine aux2_comp (aux2_assoc _ _ _) (aux2_comp ?_ (aux2_assoc _ _ _))
  exact aux2_whiskerLeft _ (aux2_comp (aux2_inv (aux2_mapComp F _ _)) (aux2_map₂ F he))

end Units

end Naturality

end StatementNotions.ImageCells
