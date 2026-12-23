/-
The axiom (HTA2) of a trifunctor to a monoidal bicategory as a relation between squares.
-/
import Canon.Lemmas.Bicategory.PseudomonoidSquares
import Canon.Lemmas.RefinedNotions.SegalForm.Squares

/-!
# (HTA2) for strings of arrows as a relation between squares

A string of two arrows in a monoidal bicategory, with an identity between them, has an
associativity cell `ω` and unit cells `γ` and `δ`.  (HTA2) says that the pasting of the square of
`ω` with that of `1 ⊗ γ` commutes with the square of `δ ⊗ 1` and the middle 2-unitor.

## Main results

* `RefinedNotions.SegalForm.hta2_iff_legsComm`: the axiom as a relation between squares.
-/

universe w v u u₀

open CategoryTheory Bicategory StatementNotions
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace RefinedNotions.SegalForm

variable {B : Type u} [Bicategory.{w, v} B]

section Unit

variable {S : TensorAssociator B} {U : TensorUnit S} {x₁ x₂ x₁₂ i : B} {j : U.unit ⟶ i}
  (c : S.tensorObj x₁ x₂ ⟶ x₁₂)

/-- A left unit cell as a square on the left unit equivalence. -/
def leftUnitSquare {n : S.tensorObj i x₂ ⟶ x₂} (γ : S.tensorHom j (𝟙 x₂) ≫ n ≅ U.lApp x₂) :
    U.lApp x₂ ≫ 𝟙 x₂ ≅ mulEnd n j (𝟙 x₂) ≫ 𝟙 x₂ :=
  whiskerRightIso γ.symm (𝟙 x₂)

/-- A right unit cell as a square on the right unit equivalence. -/
def rightUnitSquare {m : S.tensorObj x₁ i ⟶ x₁} (δ : S.tensorHom (𝟙 x₁) j ≫ m ≅ U.rApp x₁) :
    U.rApp x₁ ≫ 𝟙 x₁ ≅ mulEnd m (𝟙 x₁) j ≫ 𝟙 x₁ :=
  whiskerRightIso δ.symm (𝟙 x₁)

/-- The square of `1 ⊗ γ`, from the comparison of the two arrows. -/
def triangleLast {n : S.tensorObj i x₂ ⟶ x₂} (γ : S.tensorHom j (𝟙 x₂) ≫ n ≅ U.lApp x₂) :
    S.tensorHom (𝟙 x₁) (U.lApp x₂) ≫ c ≅ mulEnd c (𝟙 x₁) (mulEnd n j (𝟙 x₂)) ≫ 𝟙 x₁₂ :=
  conjSquare (mulSquare c (Iso.refl (𝟙 x₁ ≫ 𝟙 x₁)) (leftUnitSquare γ)) (Iso.refl _)
    (mulUnitEnd c)

/-- The square of `δ ⊗ 1`, from the comparison of the two arrows. -/
def triangleRight {m : S.tensorObj x₁ i ⟶ x₁} (δ : S.tensorHom (𝟙 x₁) j ≫ m ≅ U.rApp x₁) :
    S.tensorHom (U.rApp x₁) (𝟙 x₂) ≫ c ≅ mulEnd c (mulEnd m (𝟙 x₁) j) (𝟙 x₂) ≫ 𝟙 x₁₂ :=
  conjSquare (mulSquare c (rightUnitSquare δ) (Iso.refl (𝟙 x₂ ≫ 𝟙 x₂))) (Iso.refl _)
    (mulUnitEnd c)

/-- The square of `1 ⊗ γ` is `1 ⊗ γ` whiskered by the comparison. -/
theorem triangleLast_inv {n : S.tensorObj i x₂ ⟶ x₂}
    (γ : S.tensorHom j (𝟙 x₂) ≫ n ≅ U.lApp x₂) :
    (triangleLast c γ).inv = (ρ_ _).hom ≫ (S.tensorHomIso (Iso.refl (𝟙 x₁)) γ).hom ▷ c := by
  simp only [triangleLast, mulSquare, mulNat, mulUnitEnd, leftUnitSquare, conjSquare, pasteNat,
    TensorAssociator.tensorNat, TensorAssociator.tensorHomIso, tensorator,
    TensorAssociator.tensorIdIso, TensorAssociator.tensorHom, Iso.trans_inv, Iso.trans_hom,
    Iso.symm_inv, Iso.symm_hom, whiskerRightIso_inv, whiskerRightIso_hom, whiskerLeftIso_inv,
    PrelaxFunctor.map₂Iso_inv, Iso.refl_inv, id_whiskerRight, Category.id_comp, Category.assoc]
  erw [PseudomonoidSquares.core_map₂_unit_ends S.tensor
    (f := (𝟙 x₁ ×ₘ mulEnd n j (𝟙 x₂) : (x₁, _) ⟶ _)) (g := (𝟙 x₁ ×ₘ U.lApp x₂ : (x₁, _) ⟶ _))
    (Iso.prod (Iso.refl (𝟙 x₁)) γ).hom]
  rotate_left
  · refine Prod.ext ?_ ?_ <;> simp
  simp only [PrelaxFunctor.map₂Iso_hom]
  simp

/-- The square of `δ ⊗ 1` is `δ ⊗ 1` whiskered by the comparison. -/
theorem triangleRight_inv {m : S.tensorObj x₁ i ⟶ x₁}
    (δ : S.tensorHom (𝟙 x₁) j ≫ m ≅ U.rApp x₁) :
    (triangleRight c δ).inv = (ρ_ _).hom ≫ (S.tensorHomIso δ (Iso.refl (𝟙 x₂))).hom ▷ c := by
  simp only [triangleRight, mulSquare, mulNat, mulUnitEnd, rightUnitSquare, conjSquare, pasteNat,
    TensorAssociator.tensorNat, TensorAssociator.tensorHomIso, tensorator,
    TensorAssociator.tensorIdIso, TensorAssociator.tensorHom, Iso.trans_inv, Iso.trans_hom,
    Iso.symm_inv, Iso.symm_hom, whiskerRightIso_inv, whiskerRightIso_hom, whiskerLeftIso_inv,
    PrelaxFunctor.map₂Iso_inv, Iso.refl_inv, id_whiskerRight, Category.id_comp, Category.assoc]
  erw [PseudomonoidSquares.core_map₂_unit_ends S.tensor
    (f := (mulEnd m (𝟙 x₁) j ×ₘ 𝟙 x₂ : (_, x₂) ⟶ _)) (g := (U.rApp x₁ ×ₘ 𝟙 x₂ : (_, x₂) ⟶ _))
    (Iso.prod δ (Iso.refl (𝟙 x₂))).hom]
  rotate_left
  · refine Prod.ext ?_ ?_ <;> simp
  simp only [PrelaxFunctor.map₂Iso_hom]
  simp

end Unit

/-- The two sides of a triangle, over plain cells, with the associativity cell on the other side. -/
theorem core_triangle_sides {D : Type*} [Bicategory D] {P₀ P₁ Q₀ Q₁ R G : D} {a : P₀ ⟶ P₁}
    {X₀ : P₀ ⟶ Q₀} {X₁ : P₁ ⟶ Q₁} {aM : Q₀ ⟶ Q₁} {y₀ : Q₀ ⟶ R} {y₁ : Q₁ ⟶ R} {c : R ⟶ G}
    {L : P₁ ⟶ R} {Rr : P₀ ⟶ R} (N : X₀ ≫ aM ≅ a ≫ X₁) (ω : aM ≫ y₁ ≫ c ≅ y₀ ≫ c)
    (f : X₁ ≫ y₁ ⟶ L) (g : X₀ ≫ y₀ ⟶ Rr) (ν : a ≫ L ⟶ Rr) :
    a ◁ f ▷ c ⊗≫ ν ▷ c =
        𝟙 (a ≫ (X₁ ≫ y₁) ≫ c) ⊗≫ N.inv ▷ (y₁ ≫ c) ⊗≫ X₀ ◁ ω.hom ⊗≫ g ▷ c ⊗≫
          (Rr ≫ c) ◁ 𝟙 (𝟙 G) ⊗≫ 𝟙 (Rr ≫ c) ↔
      X₀ ◁ ω.inv ⊗≫ N.hom ▷ (y₁ ≫ c) ⊗≫ a ◁ f ▷ c ⊗≫ ν ▷ c =
        𝟙 (X₀ ≫ y₀ ≫ c) ⊗≫ g ▷ c := by
  let p : X₀ ≫ y₀ ≫ c ≅ a ≫ (X₁ ≫ y₁) ≫ c :=
    whiskerLeftIso X₀ ω.symm ≪⊗≫ whiskerRightIso N (y₁ ≫ c) ≪⊗≫ Iso.refl _
  have h₁ : X₀ ◁ ω.inv ⊗≫ N.hom ▷ (y₁ ≫ c) ⊗≫ a ◁ f ▷ c ⊗≫ ν ▷ c =
      p.hom ≫ (a ◁ f ▷ c ⊗≫ ν ▷ c) := by
    simp only [p, bicategoricalIsoComp, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
      Iso.symm_hom, Iso.refl_hom]
    bicategory
  have h₂ : 𝟙 (X₀ ≫ y₀ ≫ c) ⊗≫ g ▷ c =
      p.hom ≫ (𝟙 (a ≫ (X₁ ≫ y₁) ≫ c) ⊗≫ N.inv ▷ (y₁ ≫ c) ⊗≫ X₀ ◁ ω.hom ⊗≫ g ▷ c ⊗≫
        (Rr ≫ c) ◁ 𝟙 (𝟙 G) ⊗≫ 𝟙 (Rr ≫ c)) := by
    simp only [p, bicategoricalIsoComp, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
      Iso.symm_hom, Iso.refl_hom]
    symm
    calc
      _ = X₀ ◁ ω.inv ⊗≫ (N.hom ≫ N.inv) ▷ (y₁ ≫ c) ⊗≫ X₀ ◁ ω.hom ⊗≫ g ▷ c := by bicategory
      _ = 𝟙 _ ⊗≫ X₀ ◁ (ω.inv ≫ ω.hom) ⊗≫ g ▷ c := by rw [Iso.hom_inv_id]; bicategory
      _ = _ := by rw [Iso.inv_hom_id]; bicategory
  rw [h₁, h₂, cancel_epi]

section Triangle

variable (M : MonoidalBicategory B) {x₁ x₂ i x₁₂ : B} {j : M.tensorUnit.unit ⟶ i}
  {χ₀₁₂ : M.tensorObj x₁ x₂ ⟶ x₁₂} {χ₀₁₁ : M.tensorObj x₁ i ⟶ x₁} {χ₁₁₂ : M.tensorObj i x₂ ⟶ x₂}
  (ω : M.assocApp x₁ i x₂ ≫ M.tensorHom (𝟙 x₁) χ₁₁₂ ≫ χ₀₁₂ ≅ M.tensorHom χ₀₁₁ (𝟙 x₂) ≫ χ₀₁₂)
  (γ : M.tensorHom j (𝟙 x₂) ≫ χ₁₁₂ ≅ M.tensorUnit.lApp x₂)
  (δ : M.tensorHom (𝟙 x₁) j ≫ χ₀₁₁ ≅ M.tensorUnit.rApp x₁)

/-- (HTA2) at a string of two arrows is the relation of two pastings of squares with the middle
2-unitor. -/
theorem hta2_iff_legsComm {ι : Type u₀} (a b c : (indiscreteTricategory ι M).Obj) :
    Trifunctor.hta2Left (𝒯 := indiscreteTricategory ι M) (a := a) (b := b) (c := c) χ₀₁₂ γ =
        Trifunctor.hta2Right (𝒯 := indiscreteTricategory ι M) (a := a) (b := b) (c := c) ω δ
          (Iso.refl (𝟙 x₁₂)) ↔
      LegsComm (sqVPaste (assocSquareAt ω (𝟙 x₁) j (𝟙 x₂)) (triangleLast χ₀₁₂ γ))
        (triangleRight χ₀₁₂ δ) (M.twoUnitors.middleApp x₁ x₂).hom (λ_ (𝟙 x₁₂)).hom := by
  refine Iff.trans (b := unitLeft M γ = unitRight M ω δ) (by rw [Iso.ext_iff]; rfl) ?_
  have h := PseudomonoidSquares.core_triangle
    (M.assocNat (𝟙 x₁) j (𝟙 x₂)) ω.symm
    (tensorator M.tensor (M.tensorHom (𝟙 x₁) j) χ₀₁₁ (𝟙 x₂) (𝟙 x₂) ≪≫
      M.tensorHomIso (Iso.refl _) (ρ_ (𝟙 x₂)))
    (tensorator M.tensor (𝟙 x₁) (𝟙 x₁) (M.tensorHom j (𝟙 x₂)) χ₁₁₂ ≪≫
      M.tensorHomIso (ρ_ (𝟙 x₁)) (Iso.refl _))
    (M.tensorHomIso (Iso.refl (𝟙 x₁)) γ) (M.tensorHomIso δ (Iso.refl (𝟙 x₂)))
    (M.twoUnitors.middleApp x₁ x₂) _ _ (triangleLast_inv χ₀₁₂ γ) (triangleRight_inv χ₀₁₂ δ)
  refine Iff.trans ?_ h.symm
  refine (iff_of_eq ?_).trans (core_triangle_sides (M.assocNat (𝟙 x₁) j (𝟙 x₂)) ω
    ((tensorator M.tensor (𝟙 x₁) (𝟙 x₁) (M.tensorHom j (𝟙 x₂)) χ₁₁₂ ≪≫
      M.tensorHomIso (ρ_ (𝟙 x₁)) (Iso.refl _)).hom ≫ (M.tensorHomIso (Iso.refl (𝟙 x₁)) γ).hom)
    ((tensorator M.tensor (M.tensorHom (𝟙 x₁) j) χ₀₁₁ (𝟙 x₂) (𝟙 x₂) ≪≫
      M.tensorHomIso (Iso.refl _) (ρ_ (𝟙 x₂))).hom ≫ (M.tensorHomIso δ (Iso.refl (𝟙 x₂))).hom)
    (M.twoUnitors.middleApp x₁ x₂).hom)
  have hγ : (M.tensorHomIso (ρ_ (𝟙 x₁)) (Iso.refl (M.tensorHom j (𝟙 x₂) ≫ χ₁₁₂))).hom ≫
      (M.tensorHomIso (Iso.refl (𝟙 x₁)) γ).hom = (M.tensorHomIso (λ_ (𝟙 x₁)) γ).hom := by
    refine (M.tensor.map₂_comp _ _).symm.trans (congrArg M.tensor.map₂ (Prod.ext ?_ ?_))
    · exact (Category.comp_id _).trans unitors_equal.symm
    · exact Category.id_comp _
  have hδ : (M.tensorHomIso (Iso.refl (M.tensorHom (𝟙 x₁) j ≫ χ₀₁₁)) (ρ_ (𝟙 x₂))).hom ≫
      (M.tensorHomIso δ (Iso.refl (𝟙 x₂))).hom = (M.tensorHomIso δ (λ_ (𝟙 x₂))).hom := by
    refine (M.tensor.map₂_comp _ _).symm.trans (congrArg M.tensor.map₂ (Prod.ext ?_ ?_))
    · exact Category.id_comp _
    · exact (Category.comp_id _).trans unitors_equal.symm
  rw [Iso.ext_iff]
  simp only [Iso.trans_hom, Category.assoc, hγ, hδ]
  rfl

end Triangle

end RefinedNotions.SegalForm
