/-
The axiom (HTA1) of a trifunctor to a monoidal bicategory as a relation between squares.
-/
import Canon.Lemmas.Bicategory.PentagonSquares
import Canon.Lemmas.StatementNotions.Trifunctor.Pastings

/-!
# (HTA1) for strings of arrows as a relation between squares

A string of four arrows in a monoidal bicategory has comparisons `m : X ⊗ Y ⟶ Z` of its composites
and associativity cells `ω`.  Each cell is read as a square `assocSquare`, transported along three
1-cells by `assocSquareAt`.  (HTA1) says that the two pastings of five squares commute with the
pentagonator.

## Main results

* `RefinedNotions.SegalForm.hta1_iff_legsComm`: the axiom as a relation between squares.
-/

universe w v u u₀

open CategoryTheory Bicategory StatementNotions
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace RefinedNotions.SegalForm

variable {B : Type u} [Bicategory.{w, v} B] {S : TensorAssociator B}

section Ends

variable {x₁ x₂ x₁₂ : B} (m : S.tensorObj x₁ x₂ ⟶ x₁₂)

/-- The end `(Y ⊗ Z) ≫ m` of two 1-cells. -/
abbrev mulEnd {P Q : B} (Y : P ⟶ x₁) (Z : Q ⟶ x₂) : S.tensorObj P Q ⟶ x₁₂ :=
  S.tensorHom Y Z ≫ m

/-- The end `(1 ⊗ 1) ≫ m` is `m`. -/
def mulUnitEnd : mulEnd m (𝟙 x₁) (𝟙 x₂) ≅ m :=
  whiskerRightIso (S.tensorIdIso x₁ x₂) m ≪≫ λ_ m

/-- The isomorphism of two ends. -/
abbrev mulEndIso {P Q : B} {Y Y' : P ⟶ x₁} {Z Z' : Q ⟶ x₂} (e : Y ≅ Y') (d : Z ≅ Z') :
    mulEnd m Y Z ≅ mulEnd m Y' Z' :=
  whiskerRightIso (S.tensorHomIso e d) m

/-- The square of two identities through `m`. -/
def mulNat : S.tensorHom (𝟙 x₁) (𝟙 x₂) ≫ m ≅ m ≫ 𝟙 x₁₂ :=
  mulUnitEnd m ≪≫ (ρ_ m).symm

/-- The tensor of two squares with identities as right legs, through `m`. -/
def mulSquare {P P' Q Q' : B} {p : P ⟶ P'} {q : Q ⟶ Q'} {X : P ⟶ x₁} {X' : P' ⟶ x₁} {Y : Q ⟶ x₂}
    {Y' : Q' ⟶ x₂} (σ : p ≫ X' ≅ X ≫ 𝟙 x₁) (τ : q ≫ Y' ≅ Y ≫ 𝟙 x₂) :
    S.tensorHom p q ≫ mulEnd m X' Y' ≅ mulEnd m X Y ≫ 𝟙 x₁₂ :=
  pasteNat (S.tensorNat σ τ) (mulNat m)

end Ends

section Assoc

variable {x₁ x₂ x₃ x₁₂ x₂₃ x₁₂₃ : B} {m : S.tensorObj x₁ x₂ ⟶ x₁₂} {n : S.tensorObj x₂ x₃ ⟶ x₂₃}
  {l : S.tensorObj x₁₂ x₃ ⟶ x₁₂₃} {r : S.tensorObj x₁ x₂₃ ⟶ x₁₂₃}
  (ω : S.assocApp x₁ x₂ x₃ ≫ S.tensorHom (𝟙 x₁) n ≫ r ≅ S.tensorHom m (𝟙 x₃) ≫ l)

/-- An associativity cell as a square with the identity as right leg. -/
def assocSquare : S.assocApp x₁ x₂ x₃ ≫ (S.tensorHom (𝟙 x₁) n ≫ r) ≅
    (S.tensorHom m (𝟙 x₃) ≫ l) ≫ 𝟙 x₁₂₃ :=
  ω ≪≫ (ρ_ _).symm

variable (m l) in
/-- The end `(m ⊗ 1) ≫ l` preceded by three 1-cells is a nested end. -/
def mulSplitLeft {P Q R : B} (X : P ⟶ x₁) (Y : Q ⟶ x₂) (Z : R ⟶ x₃) :
    S.tensorHom (S.tensorHom X Y) Z ≫ (S.tensorHom m (𝟙 x₃) ≫ l) ≅ mulEnd l (mulEnd m X Y) Z :=
  (α_ _ _ _).symm ≪≫
    whiskerRightIso (tensorator S.tensor _ _ _ _ ≪≫ S.tensorHomIso (Iso.refl _) (ρ_ Z)) _

variable (n r) in
/-- The end `(1 ⊗ n) ≫ r` preceded by three 1-cells is a nested end. -/
def mulSplitRight {P Q R : B} (X : P ⟶ x₁) (Y : Q ⟶ x₂) (Z : R ⟶ x₃) :
    S.tensorHom X (S.tensorHom Y Z) ≫ (S.tensorHom (𝟙 x₁) n ≫ r) ≅ mulEnd r X (mulEnd n Y Z) :=
  (α_ _ _ _).symm ≪≫
    whiskerRightIso (tensorator S.tensor _ _ _ _ ≪≫ S.tensorHomIso (ρ_ X) (Iso.refl _)) _

/-- The square of an associativity cell transported along three 1-cells. -/
def assocSquareAt {P Q R : B} (X : P ⟶ x₁) (Y : Q ⟶ x₂) (Z : R ⟶ x₃) :
    S.assocApp P Q R ≫ mulEnd r X (mulEnd n Y Z) ≅ mulEnd l (mulEnd m X Y) Z ≫ 𝟙 x₁₂₃ :=
  conjSquare (pasteNat (S.assocNat X Y Z).symm (assocSquare ω)) (mulSplitLeft m l X Y Z)
    (mulSplitRight n r X Y Z)

/-- An associativity cell followed by an identity, as a square. -/
theorem assocSquare_eq : (ω ≪≫ (whiskerLeftIso _ (ρ_ l)).symm) ≪≫ (α_ _ _ _).symm =
    assocSquare ω := by
  ext
  simp [assocSquare]

end Assoc

section Pentagon

variable (M : MonoidalBicategory B) {x₁ x₂ x₃ x₄ x₁₂ x₂₃ x₃₄ x₁₂₃ x₂₃₄ x₁₂₃₄ : B}
  {χ₀₁₂ : M.tensorObj x₁ x₂ ⟶ x₁₂} {χ₀₁₃ : M.tensorObj x₁ x₂₃ ⟶ x₁₂₃}
  {χ₀₁₄ : M.tensorObj x₁ x₂₃₄ ⟶ x₁₂₃₄} {χ₀₂₃ : M.tensorObj x₁₂ x₃ ⟶ x₁₂₃}
  {χ₀₂₄ : M.tensorObj x₁₂ x₃₄ ⟶ x₁₂₃₄} {χ₀₃₄ : M.tensorObj x₁₂₃ x₄ ⟶ x₁₂₃₄}
  {χ₁₂₃ : M.tensorObj x₂ x₃ ⟶ x₂₃} {χ₁₂₄ : M.tensorObj x₂ x₃₄ ⟶ x₂₃₄}
  {χ₁₃₄ : M.tensorObj x₂₃ x₄ ⟶ x₂₃₄} {χ₂₃₄ : M.tensorObj x₃ x₄ ⟶ x₃₄}
  (ω₀₁₂₃ : M.assocApp x₁ x₂ x₃ ≫ M.tensorHom (𝟙 x₁) χ₁₂₃ ≫ χ₀₁₃ ≅
    M.tensorHom χ₀₁₂ (𝟙 x₃) ≫ χ₀₂₃)
  (ω₀₁₂₄ : M.assocApp x₁ x₂ x₃₄ ≫ M.tensorHom (𝟙 x₁) χ₁₂₄ ≫ χ₀₁₄ ≅
    M.tensorHom χ₀₁₂ (𝟙 x₃₄) ≫ χ₀₂₄)
  (ω₀₁₃₄ : M.assocApp x₁ x₂₃ x₄ ≫ M.tensorHom (𝟙 x₁) χ₁₃₄ ≫ χ₀₁₄ ≅
    M.tensorHom χ₀₁₃ (𝟙 x₄) ≫ χ₀₃₄)
  (ω₀₂₃₄ : M.assocApp x₁₂ x₃ x₄ ≫ M.tensorHom (𝟙 x₁₂) χ₂₃₄ ≫ χ₀₂₄ ≅
    M.tensorHom χ₀₂₃ (𝟙 x₄) ≫ χ₀₃₄)
  (ω₁₂₃₄ : M.assocApp x₂ x₃ x₄ ≫ M.tensorHom (𝟙 x₂) χ₂₃₄ ≫ χ₁₂₄ ≅
    M.tensorHom χ₁₂₃ (𝟙 x₄) ≫ χ₁₃₄)

/-- The square of `ω ⊗ 1`. -/
def pentagonFirst : M.tensorHom (M.assocApp x₁ x₂ x₃) (𝟙 x₄) ≫
      mulEnd χ₀₃₄ (M.tensorHom (𝟙 x₁) χ₁₂₃ ≫ χ₀₁₃) (𝟙 x₄) ≅
    mulEnd χ₀₃₄ (M.tensorHom χ₀₁₂ (𝟙 x₃) ≫ χ₀₂₃) (𝟙 x₄) ≫ 𝟙 x₁₂₃₄ :=
  mulSquare χ₀₃₄ (assocSquare ω₀₁₂₃) (Iso.refl (𝟙 x₄ ≫ 𝟙 x₄))

/-- The square of `1 ⊗ ω`. -/
def pentagonLast : M.tensorHom (𝟙 x₁) (M.assocApp x₂ x₃ x₄) ≫
      mulEnd χ₀₁₄ (𝟙 x₁) (M.tensorHom (𝟙 x₂) χ₂₃₄ ≫ χ₁₂₄) ≅
    mulEnd χ₀₁₄ (𝟙 x₁) (M.tensorHom χ₁₂₃ (𝟙 x₄) ≫ χ₁₃₄) ≫ 𝟙 x₁₂₃₄ :=
  mulSquare χ₀₁₄ (Iso.refl (𝟙 x₁ ≫ 𝟙 x₁)) (assocSquare ω₁₂₃₄)

/-- The square of `ω` along the comparison of the first two arrows. -/
def pentagonSecond : M.assocApp (M.tensorObj x₁ x₂) x₃ x₄ ≫ mulEnd χ₀₂₄ χ₀₁₂ χ₂₃₄ ≅
    mulEnd χ₀₃₄ (M.tensorHom χ₀₁₂ (𝟙 x₃) ≫ χ₀₂₃) (𝟙 x₄) ≫ 𝟙 x₁₂₃₄ :=
  conjSquare (assocSquareAt ω₀₂₃₄ χ₀₁₂ (𝟙 x₃) (𝟙 x₄)) (Iso.refl _)
    (mulEndIso χ₀₂₄ (Iso.refl χ₀₁₂) (mulUnitEnd χ₂₃₄))

/-- The square of `ω` along the comparison of the last two arrows. -/
def pentagonFourth : M.assocApp x₁ x₂ (M.tensorObj x₃ x₄) ≫
      mulEnd χ₀₁₄ (𝟙 x₁) (M.tensorHom (𝟙 x₂) χ₂₃₄ ≫ χ₁₂₄) ≅ mulEnd χ₀₂₄ χ₀₁₂ χ₂₃₄ ≫ 𝟙 x₁₂₃₄ :=
  conjSquare (assocSquareAt ω₀₁₂₄ (𝟙 x₁) (𝟙 x₂) χ₂₃₄)
    (mulEndIso χ₀₂₄ (mulUnitEnd χ₀₁₂) (Iso.refl χ₂₃₄)) (Iso.refl _)

theorem pentagonSecond_eq : pentagonSecond M (χ₀₁₂ := χ₀₁₂) ω₀₂₃₄ =
    conjSquare (pasteNat (M.assocNat χ₀₁₂ (𝟙 x₃) (𝟙 x₄)).symm (assocSquare ω₀₂₃₄))
      (mulSplitLeft χ₀₂₃ χ₀₃₄ χ₀₁₂ (𝟙 x₃) (𝟙 x₄))
      ((α_ _ _ _).symm ≪≫ whiskerRightIso ((tensorator M.tensor _ _ _ _ ≪≫
        M.tensorHomIso (ρ_ χ₀₁₂) (Iso.refl _)) ≪≫
          M.tensorHomIso (Iso.refl χ₀₁₂) (mulUnitEnd χ₂₃₄)) χ₀₂₄) := by
  refine (conjSquare_trans _ _ _ _ _).trans ?_
  congr 1
  · exact Iso.trans_refl _
  · exact whiskerRightIso_merge _ _ _

theorem pentagonFourth_eq : pentagonFourth M (χ₂₃₄ := χ₂₃₄) ω₀₁₂₄ =
    conjSquare (pasteNat (M.assocNat (𝟙 x₁) (𝟙 x₂) χ₂₃₄).symm (assocSquare ω₀₁₂₄))
      ((α_ _ _ _).symm ≪≫ whiskerRightIso ((tensorator M.tensor _ _ _ _ ≪≫
        M.tensorHomIso (Iso.refl _) (ρ_ χ₂₃₄)) ≪≫
          M.tensorHomIso (mulUnitEnd χ₀₁₂) (Iso.refl χ₂₃₄)) χ₀₂₄)
      (mulSplitRight χ₁₂₄ χ₀₁₄ (𝟙 x₁) (𝟙 x₂) χ₂₃₄) := by
  refine (conjSquare_trans _ _ _ _ _).trans ?_
  congr 1
  · exact whiskerRightIso_merge _ _ _
  · exact Iso.trans_refl _

/-- An associativity cell against its square, with a reassociated end. -/
theorem assocSquare_inv {x₁ x₂ x₃ x₁₂ x₂₃ x₁₂₃ : B} {m : S.tensorObj x₁ x₂ ⟶ x₁₂}
    {n : S.tensorObj x₂ x₃ ⟶ x₂₃} {l : S.tensorObj x₁₂ x₃ ⟶ x₁₂₃} {r : S.tensorObj x₁ x₂₃ ⟶ x₁₂₃}
    (ω : S.assocApp x₁ x₂ x₃ ≫ S.tensorHom (𝟙 x₁) n ≫ r ≅ S.tensorHom m (𝟙 x₃) ≫ l) :
    (Iso.refl (S.tensorHom m (𝟙 x₃) ≫ l)).hom ▷ 𝟙 x₁₂₃ ≫ (assocSquare ω).inv =
      (α_ _ _ _).hom ≫ (ω ≪≫ (whiskerLeftIso _ (ρ_ l)).symm).symm.hom ≫
        S.assocApp x₁ x₂ x₃ ◁ (Iso.refl (S.tensorHom (𝟙 x₁) n ≫ r)).hom := by
  simp [assocSquare]

theorem assocImageLeft_eq :
    assocImageLeft M (τ₁ := 𝟙 _) (τ₂ := 𝟙 _) (τ₃ := 𝟙 _)
        ((mulNat χ₀₃₄).inv ≫ (Iso.refl (M.tensorHom (𝟙 x₁₂₃) (𝟙 x₄))).hom ▷ χ₀₃₄)
        ((mulNat χ₀₁₄).inv ≫ (Iso.refl (M.tensorHom (𝟙 x₁) (𝟙 x₂₃₄))).hom ▷ χ₀₁₄)
        (ω₀₁₂₃ ≪≫ (whiskerLeftIso _ (ρ_ χ₀₂₃)).symm) (ω₀₁₃₄ ≪≫ (whiskerLeftIso _ (ρ_ χ₀₃₄)).symm)
        (ω₁₂₃₄ ≪≫ (whiskerLeftIso _ (ρ_ χ₁₃₄)).symm) =
      (whiskerLeftIso _ (α_ _ _ _).symm ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (mulSplitLeft χ₀₂₃ χ₀₃₄ χ₀₁₂ (𝟙 x₃) (𝟙 x₄))
          (𝟙 x₁₂₃₄ ≫ 𝟙 x₁₂₃₄ ≫ 𝟙 x₁₂₃₄)).hom ≫
      ((sqVPaste (pentagonFirst M (χ₀₃₄ := χ₀₃₄) ω₀₁₂₃)
          (sqVPaste (assocSquareAt ω₀₁₃₄ (𝟙 x₁) χ₁₂₃ (𝟙 x₄))
            (pentagonLast M (χ₀₁₄ := χ₀₁₄) ω₁₂₃₄))).inv ≫
        (M.pentagonator.app x₁ x₂ x₃ x₄).hom ▷
          mulEnd χ₀₁₄ (𝟙 x₁) (M.tensorHom (𝟙 x₂) χ₂₃₄ ≫ χ₁₂₄)) ≫
      (α_ _ _ _ ≪≫ whiskerLeftIso _ (whiskerLeftIso _
        (mulSplitRight χ₁₂₄ χ₀₁₄ (𝟙 x₁) (𝟙 x₂) χ₂₃₄).symm)).hom := by
  unfold assocSquareAt
  rw [← assocSquare_eq]
  exact core_pentagonLeft _ _ _ _ (mulNat χ₀₃₄) (Iso.refl _) _
    (ω₀₁₃₄ ≪≫ (whiskerLeftIso _ (ρ_ χ₀₃₄)).symm).symm
    (M.assocNat (𝟙 x₁) χ₁₂₃ (𝟙 x₄)) (mulNat χ₀₁₄) (Iso.refl _) _ _
    (N₁ := M.tensorNat (assocSquare ω₀₁₂₃) (Iso.refl (𝟙 x₄ ≫ 𝟙 x₄)))
    (N₃ := M.tensorNat (Iso.refl (𝟙 x₁ ≫ 𝟙 x₁)) (assocSquare ω₁₂₃₄))
    (by ext; simp) (by ext; simp)
    (core_tensor_split M.tensor
      (x := (M.tensorHom χ₀₁₂ (𝟙 x₃) ×ₘ 𝟙 x₄)) (y := (χ₀₂₃ ×ₘ 𝟙 x₄))
      (X := (M.tensorHom χ₀₁₂ (𝟙 x₃) ≫ χ₀₂₃ ×ₘ 𝟙 x₄))
      (x' := (M.tensorHom (𝟙 x₁) χ₁₂₃ ×ₘ 𝟙 x₄)) (y' := (χ₀₁₃ ×ₘ 𝟙 x₄))
      (X' := (M.tensorHom (𝟙 x₁) χ₁₂₃ ≫ χ₀₁₃ ×ₘ 𝟙 x₄))
      (q := (𝟙 x₁₂₃ ×ₘ 𝟙 x₄)) (p := (M.assocApp x₁ x₂ x₃ ×ₘ 𝟙 x₄))
      (Iso.prod (Iso.refl _) (ρ_ (𝟙 x₄))).hom (Iso.prod (Iso.refl _) (ρ_ (𝟙 x₄))).hom
      (Iso.prod (assocSquare ω₀₁₂₃) (Iso.refl _)).inv
      (Iso.prod (ω₀₁₂₃ ≪≫ (whiskerLeftIso _ (ρ_ χ₀₂₃)).symm).symm (Iso.refl _)).hom
      (Prod.ext (assocSquare_inv _) (core_pentagon_snd _)))
    (core_tensor_split M.tensor
      (x := (𝟙 x₁ ×ₘ M.tensorHom χ₁₂₃ (𝟙 x₄))) (y := (𝟙 x₁ ×ₘ χ₁₃₄))
      (X := (𝟙 x₁ ×ₘ M.tensorHom χ₁₂₃ (𝟙 x₄) ≫ χ₁₃₄))
      (x' := (𝟙 x₁ ×ₘ M.tensorHom (𝟙 x₂) χ₂₃₄)) (y' := (𝟙 x₁ ×ₘ χ₁₂₄))
      (X' := (𝟙 x₁ ×ₘ M.tensorHom (𝟙 x₂) χ₂₃₄ ≫ χ₁₂₄))
      (q := (𝟙 x₁ ×ₘ 𝟙 x₂₃₄)) (p := (𝟙 x₁ ×ₘ M.assocApp x₂ x₃ x₄))
      (Iso.prod (ρ_ (𝟙 x₁)) (Iso.refl _)).hom (Iso.prod (ρ_ (𝟙 x₁)) (Iso.refl _)).hom
      (Iso.prod (Iso.refl _) (assocSquare ω₁₂₃₄)).inv
      (Iso.prod (Iso.refl _) (ω₁₂₃₄ ≪≫ (whiskerLeftIso _ (ρ_ χ₁₃₄)).symm).symm).hom
      (Prod.ext (core_pentagon_snd _) (assocSquare_inv _)))

/-- The first component of the interchange of two unit ends. -/
theorem mulUnitEnd_interchange_fst {x y z : B} (m : M.tensorObj x y ⟶ z) :
    𝟙 m ▷ 𝟙 _ ≫ (idNat m).hom ≫ (M.tensorIdIso x y).inv ▷ m =
      (ρ_ m).hom ≫ 𝟙 _ ≫ (mulUnitEnd m).inv ≫ 𝟙 _ := by
  simp [idNat, mulUnitEnd]

/-- The second component of the interchange of two unit ends. -/
theorem mulUnitEnd_interchange_snd {x y z : B} (m : M.tensorObj x y ⟶ z) :
    (M.tensorIdIso x y).hom ▷ m ≫ (idNat m).inv ≫ 𝟙 m ▷ 𝟙 _ =
      𝟙 _ ≫ (mulUnitEnd m).hom ≫ 𝟙 _ ≫ (ρ_ m).inv := by
  simp [idNat, mulUnitEnd]

theorem assocImageRight_eq :
    assocImageRight M (τ₁ := 𝟙 _) (τ₂ := 𝟙 _) (τ₃ := 𝟙 _) (λ_ (𝟙 x₁₂₃₄ ≫ 𝟙 x₁₂₃₄)).hom
        (ω₀₁₂₄ ≪≫ (whiskerLeftIso _ (ρ_ χ₀₂₄)).symm)
        (ω₀₂₃₄ ≪≫ (whiskerLeftIso _ (ρ_ χ₀₃₄)).symm) =
      (whiskerLeftIso _ (α_ _ _ _).symm ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (mulSplitLeft χ₀₂₃ χ₀₃₄ χ₀₁₂ (𝟙 x₃) (𝟙 x₄))
          (𝟙 x₁₂₃₄ ≫ 𝟙 x₁₂₃₄ ≫ 𝟙 x₁₂₃₄)).hom ≫
      (mulEnd χ₀₃₄ (M.tensorHom χ₀₁₂ (𝟙 x₃) ≫ χ₀₂₃) (𝟙 x₄) ◁ (λ_ (𝟙 x₁₂₃₄ ≫ 𝟙 x₁₂₃₄)).hom ≫
        (sqVPaste (pentagonSecond M (χ₀₁₂ := χ₀₁₂) ω₀₂₃₄)
          (pentagonFourth M (χ₂₃₄ := χ₂₃₄) ω₀₁₂₄)).inv) ≫
      (α_ _ _ _ ≪≫ whiskerLeftIso _ (whiskerLeftIso _
        (mulSplitRight χ₁₂₄ χ₀₁₄ (𝟙 x₁) (𝟙 x₂) χ₂₃₄).symm)).hom := by
  rw [pentagonSecond_eq, pentagonFourth_eq, ← assocSquare_eq, ← assocSquare_eq]
  exact core_pentagonRight _ _ _ _ _ (ω₀₂₃₄ ≪≫ (whiskerLeftIso _ (ρ_ χ₀₃₄)).symm).symm
    (M.assocNat χ₀₁₂ (𝟙 x₃) (𝟙 x₄))
    (M.tensorHomIso (Iso.refl χ₀₁₂) (M.tensorIdIso x₃ x₄))
    (M.tensorNat (idNat χ₀₁₂) (idNat χ₂₃₄).symm)
    (ω₀₁₂₄ ≪≫ (whiskerLeftIso _ (ρ_ χ₀₂₄)).symm).symm
    (M.tensorHomIso (M.tensorIdIso x₁ x₂).symm (Iso.refl χ₂₃₄))
    (M.assocNat (𝟙 x₁) (𝟙 x₂) χ₂₃₄)
    (core_tensor_interchange M.tensor
      (x := (χ₀₁₂ ×ₘ M.tensorHom (𝟙 x₃) (𝟙 x₄))) (l := (χ₀₁₂ ×ₘ 𝟙 (M.tensorObj x₃ x₄)))
      (j := (𝟙 x₁₂ ×ₘ χ₂₃₄)) (m := (𝟙 (M.tensorObj x₁ x₂) ×ₘ χ₂₃₄))
      (x' := (M.tensorHom (𝟙 x₁) (𝟙 x₂) ×ₘ χ₂₃₄)) (n := (χ₀₁₂ ×ₘ 𝟙 x₃₄))
      (Iso.prod (Iso.refl _) (M.tensorIdIso x₃ x₄)).hom
      (Iso.prod (idNat χ₀₁₂) (idNat χ₂₃₄).symm).hom
      (Iso.prod (M.tensorIdIso x₁ x₂).symm (Iso.refl _)).hom
      (Iso.prod (ρ_ χ₀₁₂) (Iso.refl _)).hom (Iso.prod (Iso.refl _) (mulUnitEnd χ₂₃₄)).hom
      (Iso.prod (mulUnitEnd χ₀₁₂) (Iso.refl _)).inv (Iso.prod (Iso.refl _) (ρ_ χ₂₃₄)).inv
      (Prod.ext (mulUnitEnd_interchange_fst M χ₀₁₂) (mulUnitEnd_interchange_snd M χ₂₃₄)))

/-- (HTA1) at a string of four arrows is the relation of two pastings of squares with the
pentagonator. -/
theorem hta1_iff_legsComm {ι : Type u₀} (a b c d e : (indiscreteTricategory ι M).Obj) :
    Trifunctor.hta1Left (𝒯 := indiscreteTricategory ι M) (a := a) (b := b) (c := c) (d := d)
          (e := e) ω₀₁₂₃ ω₀₁₃₄ ω₁₂₃₄ =
        Trifunctor.hta1Right (𝒯 := indiscreteTricategory ι M) (a := a) (b := b) (c := c) (d := d)
          (e := e) ω₀₁₂₄ ω₀₂₃₄ (Iso.refl (𝟙 x₁₂₃₄)) ↔
      LegsComm
        (sqVPaste (pentagonFirst M (χ₀₃₄ := χ₀₃₄) ω₀₁₂₃)
          (sqVPaste (assocSquareAt ω₀₁₃₄ (𝟙 x₁) χ₁₂₃ (𝟙 x₄))
            (pentagonLast M (χ₀₁₄ := χ₀₁₄) ω₁₂₃₄)))
        (sqVPaste (pentagonSecond M (χ₀₁₂ := χ₀₁₂) ω₀₂₃₄)
          (pentagonFourth M (χ₂₃₄ := χ₂₃₄) ω₀₁₂₄))
        (M.pentagonator.app x₁ x₂ x₃ x₄).hom (λ_ (𝟙 x₁₂₃₄ ≫ 𝟙 x₁₂₃₄)).hom := by
  have h {x y z : B} (m : M.tensorObj x y ⟶ z) :
      (ρ_ m).hom ≫ (λ_ m).inv ≫ (M.tensorIdIso x y).inv ▷ m =
        (mulNat m).inv ≫ (Iso.refl (M.tensorHom (𝟙 x) (𝟙 y))).hom ▷ m := by
    simp [mulNat, mulUnitEnd]
  refine Iff.trans (b := assocLeft M ω₀₁₂₃ ω₀₁₃₄ ω₁₂₃₄ = assocRight M ω₀₁₂₄ ω₀₂₃₄)
    (by rw [Iso.ext_iff]; rfl) ?_
  rw [← assocImageLeft_eq_iff, h, h, assocImageLeft_eq, assocImageRight_eq,
    Iso.cancel_iso_hom_left, Iso.cancel_iso_hom_right, legsComm_iff_inv]

end Pentagon

end RefinedNotions.SegalForm
