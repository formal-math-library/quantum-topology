import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.Zigzags.Second

/-!
# The zigzag on the first letter

The zigzag on the first letter of a pair, read in front of a list through the squares of its five
factors, is the zigzag at the head undone. So a cusp on this letter matches the move which
straightens the zigzag.

## Main definitions

* `SymmetricMonoidalComputad.PathReading.zigzagFstReading`.

## Main results

* `SymmetricMonoidalComputad.PathReading.isNatural_zigzagFst`.
-/

namespace Canon

open CategoryTheory Bicategory SymmetricMonoidalBicategoryData SymmetricMonoidalBicategory

universe w v u t

namespace BicatSquare

variable {B : Type u} [Bicategory.{w, v} B]

/-- The squares of the steps of a zigzag with an inverse associator compose to the zigzag with
the inverse equivalences inserted. -/
theorem comp_zigzag_steps' {P₀ P₁ P₂ P₃ P₄ Q₁ Q₂ Q₃ Q₄ R : B} {A₁ : P₀ ⟶ P₁} {A₂ : P₁ ⟶ P₂}
    {A₃ : P₂ ⟶ P₃} {A₃' : P₃ ⟶ P₂} {A₄ : P₃ ⟶ P₄} {A₅ : P₄ ⟶ P₀} {αD : P₁ ⟶ Q₁}
    {Lt : Q₁ ⟶ P₀} {Lt' : P₀ ⟶ Q₁} {C : Q₁ ⟶ Q₂} {αE : P₂ ≌ Q₂} {U : Q₂ ⟶ R}
    {αA : P₃ ⟶ Q₃} {αB : Q₃ ≌ R} {α₄ : P₄ ⟶ Q₄} {T : Q₃ ⟶ Q₄} {lam : Q₄ ⟶ P₀}
    {G W : P₀ ⟶ R} {F Z : P₀ ⟶ P₀}
    (C₅ : A₁ ≫ A₂ ≫ A₃ ≫ A₄ ≫ A₅ ≅ F) (μ : A₁ ≫ αD ≫ Lt ≅ 𝟙 P₀)
    (N₂ : A₂ ≫ αE.hom ≅ αD ≫ C) (π : A₃' ≫ αE.hom ≫ U ≅ αA ≫ αB.hom)
    (c₃ : A₃ ≫ A₃' ≅ 𝟙 P₂) (N₄ : A₄ ≫ α₄ ≅ αA ≫ T) (r : A₅ ≅ α₄ ≫ lam)
    (η : 𝟙 Q₁ ≅ Lt ≫ Lt') (K : Lt' ≫ C ≫ U ≅ G) (τ : G ≅ W) (E₂ : BicatSquare Lt U C G)
    (hE₂ : E₂.hom = 𝟙 _ ⊗≫ η.hom ▷ (C ≫ U) ⊗≫ Lt ◁ K.hom)
    (E : 𝟙 P₀ ≫ W ≫ 𝟙 R ≫ ((αB.inv ≫ T ≫ lam) ≫ 𝟙 P₀) ≫ 𝟙 P₀ ≅ Z) :
    (changeSides C₅ E (BicatSquare.comp (μ ≪≫ (λ_ _).symm)
      (BicatSquare.comp (BicatSquare.paste N₂ (changeSides (Iso.refl _) τ E₂))
        (BicatSquare.comp (whiskerLeftIso A₃ π.symm ≪≫ (α_ _ _ _).symm ≪≫
            whiskerRightIso c₃ _ ≪≫ λ_ _ ≪≫ (ρ_ _).symm)
          (BicatSquare.comp
            (BicatSquare.paste N₄
              (changeSides (Iso.refl _) (ρ_ _).symm (equivalenceSquare αB T lam)))
            (ρ_ _ ≪≫ r ≪≫ (ρ_ _).symm)))))).hom =
      (ρ_ F).hom ≫ C₅.inv ≫
        (𝟙 (A₁ ≫ A₂ ≫ A₃ ≫ A₄ ≫ A₅) ⊗≫ (A₁ ≫ A₂ ≫ A₃ ≫ A₄) ◁ r.hom ⊗≫
          (A₁ ≫ A₂ ≫ A₃) ◁ N₄.hom ▷ lam ⊗≫
          (A₁ ≫ A₂) ◁ αE.unit.hom ▷ (A₃ ≫ αA ≫ T ≫ lam) ⊗≫
          (A₁ ≫ A₂ ≫ αE.hom) ◁ (αE.inv ◁ A₃ ◁ ((ρ_ αA).inv ≫ αA ◁ αB.unit.hom ⊗≫
            π.inv ▷ αB.inv) ⊗≫ αE.inv ◁ c₃.hom ▷ (αE.hom ≫ U ≫ αB.inv) ⊗≫
            αE.counit.hom ▷ (U ≫ αB.inv)) ▷ (T ≫ lam) ⊗≫
          A₁ ◁ N₂.hom ▷ (U ≫ αB.inv ≫ T ≫ lam) ⊗≫
          (A₁ ≫ αD) ◁ η.hom ▷ (C ≫ U ≫ αB.inv ≫ T ≫ lam) ⊗≫
          μ.hom ▷ (Lt' ≫ C ≫ U ≫ αB.inv ≫ T ≫ lam) ⊗≫
          K.hom ▷ (αB.inv ≫ T ≫ lam)) ⊗≫ τ.hom ▷ (αB.inv ≫ T ≫ lam) ⊗≫
        𝟙 (𝟙 P₀ ≫ 𝟙 P₀ ≫ W ≫ 𝟙 R ≫ ((αB.inv ≫ T ≫ lam) ≫ 𝟙 P₀) ≫ 𝟙 P₀) ≫
        𝟙 P₀ ◁ E.hom := by
  have hz := isZigzag_equivalence αE
  simp only [IsZigzag, Iso.symm_hom] at hz
  have hz' : 𝟙 (αE.hom ≫ U ≫ αB.inv) ⊗≫ αE.unit.hom ▷ (αE.hom ≫ U ≫ αB.inv) ⊗≫
      αE.hom ◁ αE.counit.hom ▷ (U ≫ αB.inv) ⊗≫ 𝟙 (αE.hom ≫ U ≫ αB.inv) = 𝟙 _ := by
    calc _ = 𝟙 _ ⊗≫ αE.unit.hom ▷ (αE.hom ≫ U ≫ αB.inv) ⊗≫
          ((α_ αE.hom αE.inv αE.hom).hom ≫ αE.hom ◁ αE.counit.hom ≫ (ρ_ αE.hom).hom) ▷
            (U ≫ αB.inv) ⊗≫ 𝟙 _ := by bicategory
      _ = 𝟙 _ ⊗≫ (αE.unit.hom ≫ αE.unit.inv) ▷ αE.hom ▷ (U ≫ αB.inv) ⊗≫ 𝟙 _ := by
        rw [← hz]; bicategory
      _ = _ := by rw [Iso.hom_inv_id]; bicategory
  dsimp [equivalenceSquare, whiskerLeftIso, whiskerRightIso]
  rw [hE₂]
  symm
  calc
    _ = 𝟙 _ ⊗≫ C₅.inv ⊗≫ (A₁ ≫ A₂ ≫ A₃ ≫ A₄) ◁ r.hom ⊗≫ (A₁ ≫ A₂ ≫ A₃) ◁ N₄.hom ▷ lam ⊗≫
          (A₁ ≫ A₂) ◁ ((αE.unit.hom ▷ (A₃ ≫ αA) ≫ (αE.hom ≫ αE.inv) ◁ (A₃ ◁ ((ρ_ αA).inv ≫
            αA ◁ αB.unit.hom ⊗≫ π.inv ▷ αB.inv) ⊗≫ c₃.hom ▷ (αE.hom ≫ U ≫ αB.inv) ⊗≫
              𝟙 (αE.hom ≫ U ≫ αB.inv))) ⊗≫
            αE.hom ◁ αE.counit.hom ▷ (U ≫ αB.inv)) ▷ (T ≫ lam) ⊗≫
          A₁ ◁ N₂.hom ▷ (U ≫ αB.inv ≫ T ≫ lam) ⊗≫
          (A₁ ≫ αD) ◁ η.hom ▷ (C ≫ U ≫ αB.inv ≫ T ≫ lam) ⊗≫
          (μ.hom ▷ ((Lt' ≫ C ≫ U) ≫ αB.inv ≫ T ≫ lam) ≫
            𝟙 P₀ ◁ (K.hom ≫ τ.hom) ▷ (αB.inv ≫ T ≫ lam)) ⊗≫
          𝟙 (𝟙 P₀ ≫ 𝟙 P₀ ≫ W ≫ 𝟙 R ≫ ((αB.inv ≫ T ≫ lam) ≫ 𝟙 P₀) ≫ 𝟙 P₀) ≫
            𝟙 P₀ ◁ E.hom := by bicategory
    _ = 𝟙 _ ⊗≫ C₅.inv ⊗≫ (A₁ ≫ A₂ ≫ A₃ ≫ A₄) ◁ r.hom ⊗≫ (A₁ ≫ A₂ ≫ A₃) ◁ N₄.hom ▷ lam ⊗≫
          (A₁ ≫ A₂) ◁ (A₃ ◁ ((ρ_ αA).inv ≫ αA ◁ αB.unit.hom ⊗≫ π.inv ▷ αB.inv) ⊗≫
            c₃.hom ▷ (αE.hom ≫ U ≫ αB.inv) ⊗≫ (𝟙 (αE.hom ≫ U ≫ αB.inv) ⊗≫
              αE.unit.hom ▷ (αE.hom ≫ U ≫ αB.inv) ⊗≫
              αE.hom ◁ αE.counit.hom ▷ (U ≫ αB.inv) ⊗≫ 𝟙 (αE.hom ≫ U ≫ αB.inv))) ▷
            (T ≫ lam) ⊗≫
          A₁ ◁ N₂.hom ▷ (U ≫ αB.inv ≫ T ≫ lam) ⊗≫
          (A₁ ≫ αD) ◁ η.hom ▷ (C ≫ U ≫ αB.inv ≫ T ≫ lam) ⊗≫
          ((A₁ ≫ αD ≫ Lt) ◁ (K.hom ≫ τ.hom) ▷ (αB.inv ≫ T ≫ lam) ≫
            μ.hom ▷ (W ≫ αB.inv ≫ T ≫ lam)) ⊗≫
          𝟙 (𝟙 P₀ ≫ 𝟙 P₀ ≫ W ≫ 𝟙 R ≫ ((αB.inv ≫ T ≫ lam) ≫ 𝟙 P₀) ≫ 𝟙 P₀) ≫
            𝟙 P₀ ◁ E.hom := by
      rw [← whisker_exchange, ← whisker_exchange]; bicategory
    _ = _ := by rw [hz']; bicategory

end BicatSquare

namespace SymmetricMonoidalBicategoryData

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]

/-- The zigzag at the head undone, in elementary steps. -/
theorem zigzagFstHead_inv {x y : M} (e : tensorObj x y ⟶ unit) (c : unit ⟶ tensorObj y x) (z : M) :
    (zigzagFstHead e c z).inv =
      (comp₅TensorRight (rightUnitor x).hom (tensorHom (𝟙 x) c) (associator x y x).inv
        (tensorHom e (𝟙 x)) (leftUnitor x).hom z).inv ≫
      (𝟙 (tensorHom (rightUnitor x).hom (𝟙 z) ≫ tensorHom (tensorHom (𝟙 x) c) (𝟙 z) ≫
          tensorHom (associator x y x).inv (𝟙 z) ≫ tensorHom (tensorHom e (𝟙 x)) (𝟙 z) ≫
            tensorHom (leftUnitor x).hom (𝟙 z)) ⊗≫
        (tensorHom (rightUnitor x).hom (𝟙 z) ≫ tensorHom (tensorHom (𝟙 x) c) (𝟙 z) ≫
            tensorHom (associator x y x).inv (𝟙 z) ≫ tensorHom (tensorHom e (𝟙 x)) (𝟙 z)) ◁
          (leftUnit x z).hom ⊗≫
        (tensorHom (rightUnitor x).hom (𝟙 z) ≫ tensorHom (tensorHom (𝟙 x) c) (𝟙 z) ≫
            tensorHom (associator x y x).inv (𝟙 z)) ◁
          (associatorNatFirst e x z).hom ▷ (leftUnitor (tensorObj x z)).hom ⊗≫
        (tensorHom (rightUnitor x).hom (𝟙 z) ≫ tensorHom (tensorHom (𝟙 x) c) (𝟙 z)) ◁
          (associator x (tensorObj y x) z).unit.hom ▷
            (tensorHom (associator x y x).inv (𝟙 z) ≫ (associator (tensorObj x y) x z).hom ≫
              tensorHom e (𝟙 (tensorObj x z)) ≫ (leftUnitor (tensorObj x z)).hom) ⊗≫
        (tensorHom (rightUnitor x).hom (𝟙 z) ≫ tensorHom (tensorHom (𝟙 x) c) (𝟙 z) ≫
            (associator x (tensorObj y x) z).hom) ◁
          ((associator x (tensorObj y x) z).inv ◁ tensorHom (associator x y x).inv (𝟙 z) ◁
              ((ρ_ (associator (tensorObj x y) x z).hom).inv ≫
                (associator (tensorObj x y) x z).hom ◁
                  (associator x y (tensorObj x z)).unit.hom ⊗≫
                (pentagonator x y x z).inv ▷ (associator x y (tensorObj x z)).inv) ⊗≫
            (associator x (tensorObj y x) z).inv ◁
              ((WeakInverse.ofEquivalence (associator x y x)).tensorRight z).counit.hom ▷
                ((associator x (tensorObj y x) z).hom ≫
                  tensorHom (𝟙 x) (associator y x z).hom ≫
                    (associator x y (tensorObj x z)).inv) ⊗≫
            (associator x (tensorObj y x) z).counit.hom ▷
              (tensorHom (𝟙 x) (associator y x z).hom ≫
                (associator x y (tensorObj x z)).inv)) ▷
            (tensorHom e (𝟙 (tensorObj x z)) ≫ (leftUnitor (tensorObj x z)).hom) ⊗≫
        tensorHom (rightUnitor x).hom (𝟙 z) ◁ (associatorNatSecond x c z).hom ▷
          (tensorHom (𝟙 x) (associator y x z).hom ≫ (associator x y (tensorObj x z)).inv ≫
            tensorHom e (𝟙 (tensorObj x z)) ≫ (leftUnitor (tensorObj x z)).hom) ⊗≫
        (tensorHom (rightUnitor x).hom (𝟙 z) ≫ (associator x unit z).hom) ◁
          (WeakInverse.tensorLeft x (.ofEquivalence (leftUnitor z))).unit.hom ▷
            (tensorHom (𝟙 x) (tensorHom c (𝟙 z)) ≫ tensorHom (𝟙 x) (associator y x z).hom ≫
              (associator x y (tensorObj x z)).inv ≫ tensorHom e (𝟙 (tensorObj x z)) ≫
                (leftUnitor (tensorObj x z)).hom) ⊗≫
        (middleUnit x z).hom ▷ (tensorHom (𝟙 x) (leftUnitor z).inv ≫
          tensorHom (𝟙 x) (tensorHom c (𝟙 z)) ≫ tensorHom (𝟙 x) (associator y x z).hom ≫
            (associator x y (tensorObj x z)).inv ≫ tensorHom e (𝟙 (tensorObj x z)) ≫
              (leftUnitor (tensorObj x z)).hom) ⊗≫
        (comp₃TensorLeft x (leftUnitor z).inv (tensorHom c (𝟙 z)) (associator y x z).hom).hom ▷
          ((associator x y (tensorObj x z)).inv ≫ tensorHom e (𝟙 (tensorObj x z)) ≫
            (leftUnitor (tensorObj x z)).hom)) ⊗≫ 𝟙 _ := by
  simp only [zigzagFstHead]
  generalize comp₅TensorRight (rightUnitor x).hom (tensorHom (𝟙 x) c) (associator x y x).inv
    (tensorHom e (𝟙 x)) (leftUnitor x).hom z = C₅
  generalize associatorNatFirst e x z = N₄
  generalize associatorNatSecond x c z = N₂
  generalize comp₃TensorLeft x (leftUnitor z).inv (tensorHom c (𝟙 z)) (associator y x z).hom = K
  dsimp only [tensorLeftUnitorInv, pentagonatorMixed]
  generalize (WeakInverse.tensorLeft x (.ofEquivalence (leftUnitor z))).unit = η
  generalize ((WeakInverse.ofEquivalence (associator x y x)).tensorRight z).counit = c₃
  dsimp [bicategoricalIsoComp, bicategoricalIso, whiskerLeftIso, whiskerRightIso]
  bicategory

end SymmetricMonoidalBicategoryData

namespace SymmetricMonoidalComputad.PathReading

variable {O : Type t} {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  {obj : O → M} {a b : O} {e : tensorObj (obj a) (obj b) ⟶ unit}
  {c : unit ⟶ tensorObj (obj a) (obj b)}

variable (obj e c) in
/-- The reading of the zigzag on the first letter. -/
@[reducible]
def zigzagFstReading : PathReading obj (ElbowLayer a b) (ElbowLayer.eval obj e c) (.of a) (.of a)
    (SymmetricMonoidalBicategoryData.zigzagFst e (c ≫ braiding (obj a) (obj b))) :=
  (rightUnitor (.of a)).comp (((id (.of a)).tensor ((coev obj e c).comp (swap a b))).comp
    ((assocInv (.of a) (.of b) (.of a)).comp (((ev obj e c).tensor (id (.of a))).comp
      (leftUnitor (.of a)))))

variable (obj) in
/-- The reading of the first step of the zigzag on the first letter, without identities. -/
def fstStep₁ (a : O) (l : List O) :
    BicatSquare (𝟙 (nest obj (a :: l)))
      ((associator (obj a) unit (nest obj l)).hom ≫
        tensorHom (𝟙 (obj a)) (SymmetricMonoidalBicategoryData.leftUnitor (nest obj l)).hom)
      (tensorHom (SymmetricMonoidalBicategoryData.rightUnitor (obj a)).hom (𝟙 (nest obj l)))
      (𝟙 (nest obj (a :: l))) :=
  middleUnit (obj a) (nest obj l) ≪≫ (λ_ _).symm

variable (obj e c) in
/-- The reading of the second step of the zigzag on the first letter, without identities. -/
def fstStep₂ (l : List O) :=
  BicatSquare.paste (associatorNat (𝟙 (obj a)) (c ≫ braiding (obj a) (obj b)) (𝟙 (nest obj l)))
    (BicatSquare.changeSides (Iso.refl _)
      (Layers.evalLift obj (ElbowLayer.eval obj e c) a
        ((Layers.single (.of (.coev l))).append (Layers.single (.swap a b l)))).symm
      (BicatSquare.tensor (BicatSquare.id (𝟙 (obj a))) (coevSwapSquare obj e c l)))

variable (obj) in
/-- The reading of the third step of the zigzag on the first letter, without identities. -/
def fstStep₃ (a b : O) (l : List O) :
    BicatSquare
      ((associator (obj a) (tensorObj (obj b) (obj a)) (nest obj l)).hom ≫
        tensorHom (𝟙 (obj a)) (associator (obj b) (obj a) (nest obj l)).hom)
      ((associator (tensorObj (obj a) (obj b)) (obj a) (nest obj l)).hom ≫
        (associator (obj a) (obj b) (nest obj (a :: l))).hom)
      (tensorHom (associator (obj a) (obj b) (obj a)).inv (𝟙 (nest obj l))) (𝟙 _) :=
  inverseSquare (.ofEquivalence _)
    (pentagonator (obj a) (obj b) (obj a) (nest obj l) ≪≫ (ρ_ _).symm)

variable (obj e) in
/-- The reading of the fourth step of the zigzag on the first letter, without identities. -/
def fstStep₄ (l : List O) :=
  BicatSquare.paste (associatorNatFirst e (obj a) (nest obj l))
    (BicatSquare.changeSides (Iso.refl _) (ρ_ _).symm
      (BicatSquare.equivalenceSquare (associator (obj a) (obj b) (nest obj (a :: l)))
        (tensorHom e (𝟙 (nest obj (a :: l))))
        (SymmetricMonoidalBicategoryData.leftUnitor (nest obj (a :: l))).hom))

variable (obj) in
/-- The reading of the last step of the zigzag on the first letter, without identities. -/
def fstStep₅ (a : O) (l : List O) :
    BicatSquare ((associator unit (obj a) (nest obj l)).hom ≫
        (SymmetricMonoidalBicategoryData.leftUnitor (nest obj (a :: l))).hom)
      (𝟙 (nest obj (a :: l)))
      (tensorHom (SymmetricMonoidalBicategoryData.leftUnitor (obj a)).hom (𝟙 (nest obj l)))
      (𝟙 (nest obj (a :: l))) :=
  ρ_ _ ≪≫ leftUnit (obj a) (nest obj l) ≪≫ (ρ_ _).symm

/-- The square of the zigzag on the first letter is composed of its five steps. -/
theorem square_zigzagFstReading (l : List O) :
    (zigzagFstReading obj e c).square l =
      BicatSquare.changeSides (compTensorRight _ _ _)
        (Layers.evalAppend obj (ElbowLayer.eval obj e c) _ _).symm
        (BicatSquare.comp (fstStep₁ obj a l)
          (BicatSquare.changeSides (compTensorRight _ _ _)
            (Layers.evalAppend obj (ElbowLayer.eval obj e c) _ _).symm
            (BicatSquare.comp (fstStep₂ obj e c l)
              (BicatSquare.changeSides (compTensorRight _ _ _)
                (Layers.evalAppend obj (ElbowLayer.eval obj e c) _ _).symm
                (BicatSquare.comp (fstStep₃ obj a b l)
                  (BicatSquare.changeSides (compTensorRight _ _ _)
                    (Layers.evalAppend obj (ElbowLayer.eval obj e c) _ _).symm
                    (BicatSquare.comp (fstStep₄ obj e l) (fstStep₅ obj a l)))))))) := by
  have h₁ : BicatSquare.IsCompatible
      ((rightUnitor (G := ElbowLayer a b) (layerHom := ElbowLayer.eval obj e c) (.of a)).square l)
      (fstStep₁ obj a l) (Iso.refl _)
      (readingAfterIso (obj a) unit (nest obj l)
        (SymmetricMonoidalBicategoryData.leftUnitor (nest obj l)).hom) := by
    simp only [BicatSquare.IsCompatible]
    dsimp [rightUnitor, rightUnitIso, fstStep₁, readingAfterIso, Word.reading, Word.flatten,
      Word.eval, whiskerLeftIso, whiskerRightIso]
    bicategory
  have h₅ : BicatSquare.IsCompatible
      ((leftUnitor (G := ElbowLayer a b) (layerHom := ElbowLayer.eval obj e c) (.of a)).square l)
      (fstStep₅ obj a l)
      (readingBesideIso unit (obj a) (nest obj l)
        (SymmetricMonoidalBicategoryData.leftUnitor (nest obj (a :: l))).hom) (Iso.refl _) := by
    have hl : leftUnitorNat (𝟙 (nest obj (a :: l))) = _ :=
      isTransformation.leftUnitorNat_id' _
    simp only [BicatSquare.IsCompatible]
    dsimp [leftUnitor, leftUnitIso, fstStep₅, readingBesideIso, whiskerLeftIso, whiskerRightIso]
    rw [hl]
    simp [BicatSquare.idSides, whiskerLeftIso, whiskerRightIso]
  have h₃ : BicatSquare.IsCompatible
      ((assocInv (G := ElbowLayer a b) (layerHom := ElbowLayer.eval obj e c)
        (.of a) (.of b) (.of a)).square l)
      (fstStep₃ obj a b l)
      (whiskerLeftIso _ (ρ_ _ ≪≫
        tensorIso (Iso.refl _) (associatorReadingIso (obj b) (obj a) (nest obj l))))
      (whiskerLeftIso _ (whiskerRightIso (tensorId (tensorObj (obj a) (obj b)) _) _ ≪≫ λ_ _ ≪≫
        associatorReadingIso (obj a) (obj b) (nest obj (a :: l)))) :=
    isCompatible_inverseSquare _ (isCompatible_assoc a b a l)
  have h₂ : BicatSquare.IsCompatible
      (((id (G := ElbowLayer a b) (layerHom := ElbowLayer.eval obj e c) (.of a)).tensor
        ((coev obj e c).comp (swap a b))).square l)
      (fstStep₂ obj e c l)
      (readingAfterIso (obj a) unit (nest obj l)
        (SymmetricMonoidalBicategoryData.leftUnitor (nest obj l)).hom)
      (whiskerLeftIso _ (ρ_ _ ≪≫
        tensorIso (Iso.refl _) (associatorReadingIso (obj b) (obj a) (nest obj l)))) := by
    have h := (isCompatible_id_tensor ((coev obj e c).comp (swap a b)) a l).trans
      ((((BicatSquare.isCompatible_refl (BicatSquare.id (𝟙 (obj a)))).tensor
        (isCompatible_coev_comp_swap (e := e) (c := c) l)).changeSides (Iso.refl _)
          (Layers.evalLift obj (ElbowLayer.eval obj e c) a
            (((coev obj e c).comp (swap a b)).path l)).symm).pasteLeft
        (associatorNat (𝟙 (obj a)) (c ≫ braiding (obj a) (obj b)) (𝟙 (nest obj l))))
    refine (congrArg₂ (fun p q => BicatSquare.IsCompatible _ _ p q) ?_ ?_).mpr h
    · ext
      simp [readingAfterIso, tensorIso_refl]
    · ext
      simp [readingAfterIso]
  have h₄ : BicatSquare.IsCompatible
      (((ev obj e c).tensor
        (id (G := ElbowLayer a b) (layerHom := ElbowLayer.eval obj e c) (.of a))).square l)
      (fstStep₄ obj e l)
      (whiskerLeftIso _ (whiskerRightIso (tensorId (tensorObj (obj a) (obj b)) _) _ ≪≫ λ_ _ ≪≫
        associatorReadingIso (obj a) (obj b) (nest obj (a :: l))))
      (readingBesideIso unit (obj a) (nest obj l)
        (SymmetricMonoidalBicategoryData.leftUnitor (nest obj (a :: l))).hom) := by
    have h := (isCompatible_tensor_id (ev obj e c) a l).trans
      ((BicatSquare.isCompatible_changeEnds
        (associatorReadingIso (obj a) (obj b) (nest obj (a :: l))).symm (Iso.refl _)
        (BicatSquare.changeSides (Iso.refl _) (ρ_ _).symm
          (BicatSquare.equivalenceSquare (associator (obj a) (obj b) (nest obj (a :: l)))
            (tensorHom e (𝟙 (nest obj (a :: l))))
            (SymmetricMonoidalBicategoryData.leftUnitor
              (nest obj (a :: l))).hom))).symm.pasteLeft
        (associatorNatFirst e (obj a) (nest obj l)))
    have ht := LayerReading.isNatural_tensorPathSquare_nil ((ev obj e c).square (a :: l))
    change BicatSquare.IsNatural _ _ (𝟙 _) (𝟙 _) at ht
    rw [← ht.eq_of_id] at h
    refine (congrArg₂ (fun p q => BicatSquare.IsCompatible _ _ p q) ?_ ?_).mpr h
    · ext
      simp [readingBesideIso]
    · ext
      simp [readingBesideIso]
  suffices h : BicatSquare.IsCompatible ((zigzagFstReading obj e c).square l)
      (BicatSquare.changeSides (compTensorRight _ _ _)
        (Layers.evalAppend obj (ElbowLayer.eval obj e c) _ _).symm
        (BicatSquare.comp (fstStep₁ obj a l)
          (BicatSquare.changeSides (compTensorRight _ _ _)
            (Layers.evalAppend obj (ElbowLayer.eval obj e c) _ _).symm
            (BicatSquare.comp (fstStep₂ obj e c l)
              (BicatSquare.changeSides (compTensorRight _ _ _)
                (Layers.evalAppend obj (ElbowLayer.eval obj e c) _ _).symm
                (BicatSquare.comp (fstStep₃ obj a b l)
                  (BicatSquare.changeSides (compTensorRight _ _ _)
                    (Layers.evalAppend obj (ElbowLayer.eval obj e c) _ _).symm
                    (BicatSquare.comp (fstStep₄ obj e l) (fstStep₅ obj a l)))))))))
      (Iso.refl _) (Iso.refl _) by
    simp only [BicatSquare.IsCompatible, Iso.refl_hom, Bicategory.whiskerLeft_id,
      id_whiskerRight, Category.id_comp, Category.comp_id] at h
    exact Iso.ext h.symm
  exact (h₁.comp ((h₂.comp ((h₃.comp ((h₄.comp h₅).changeSides _ _)).changeSides _ _)).changeSides
    _ _)).changeSides _ _

/-- The second step inserts the inverse of a left unitor behind a letter, up to turning the
coevaluation. -/
theorem fstStep₂_eq (l : List O) :
    fstStep₂ obj e c l =
      BicatSquare.paste (associatorNatSecond (obj a) (c ≫ braiding (obj a) (obj b)) (nest obj l))
        (BicatSquare.changeSides (Iso.refl _)
          (tensorIso (Iso.refl _) (coevHeadTurn c (nest obj l)).symm ≪≫
            (compTensorLeft (obj a) (coevHead c (nest obj l))
              (swapHead (obj a) (obj b) (nest obj l))).symm ≪≫
            whiskerLeftIso _ (ρ_ _).symm)
          (BicatSquare.tensor (BicatSquare.id (𝟙 (obj a)))
            (BicatSquare.equivalenceSquare (SymmetricMonoidalBicategoryData.leftUnitor (nest obj l))
              (tensorHom (c ≫ braiding (obj a) (obj b)) (𝟙 (nest obj l)))
              (associator (obj b) (obj a) (nest obj l)).hom))) := by
  refine congrArg _ ?_
  rw [coevSwapSquare_eq, BicatSquare.tensor_id_changeSides, BicatSquare.changeSides_changeSides,
    tensorIso_refl, Iso.refl_trans]
  congr 1
  ext
  have h : (Layers.evalLift obj (ElbowLayer.eval obj e c) a
      ((Layers.single (.of (.coev l))).append (Layers.single (.swap a b l)))).symm.hom =
      tensorHom₂ (𝟙 (𝟙 (obj a)))
          (coevHead c (nest obj l) ◁ (ρ_ (swapHead (obj a) (obj b) (nest obj l))).hom) ≫
        (compTensorLeft (obj a) (coevHead c (nest obj l))
          (swapHead (obj a) (obj b) (nest obj l))).inv ≫
        tensorHom (𝟙 (obj a)) (coevHead c (nest obj l)) ◁
          (ρ_ (tensorHom (𝟙 (obj a)) (swapHead (obj a) (obj b) (nest obj l)))).inv :=
    (congrArg Iso.inv (compTensorLeft_pair (obj a) (coevHead c (nest obj l))
      (swapHead (obj a) (obj b) (nest obj l)))).trans (Category.assoc _ _ _)
  have hT : (tensorIso (Iso.refl (𝟙 (obj a))) ((coevHeadTurn c (nest obj l)).symm ≪≫
      whiskerLeftIso (coevHead c (nest obj l))
        (ρ_ (swapHead (obj a) (obj b) (nest obj l))).symm)).hom =
      tensorHom₂ (𝟙 (𝟙 (obj a))) (coevHeadTurn c (nest obj l)).inv ≫
        tensorHom₂ (𝟙 (𝟙 (obj a)))
          (coevHead c (nest obj l) ◁ (ρ_ (swapHead (obj a) (obj b) (nest obj l))).inv) := by
    rw [← HomFunctor.tensorHom₂_comp, Category.comp_id]
    rfl
  have hc : tensorHom₂ (𝟙 (𝟙 (obj a)))
        (coevHead c (nest obj l) ◁ (ρ_ (swapHead (obj a) (obj b) (nest obj l))).inv) ≫
      tensorHom₂ (𝟙 (𝟙 (obj a)))
        (coevHead c (nest obj l) ◁ (ρ_ (swapHead (obj a) (obj b) (nest obj l))).hom) = 𝟙 _ := by
    rw [← HomFunctor.tensorHom₂_comp, Category.comp_id, whiskerLeft_inv_hom,
      HomFunctor.tensorHom₂_id]
  change (tensorIso (Iso.refl (𝟙 (obj a))) (_ ≪≫ _)).hom ≫ _ = _
  rw [hT, Category.assoc]
  refine congrArg (tensorHom₂ (𝟙 (𝟙 (obj a))) (coevHeadTurn c (nest obj l)).inv ≫ ·) ?_
  rw [h, reassoc_of% hc]
  rfl

/-- The third step cancels an inverse associator against the pentagonator. -/
theorem fstStep₃_eq (l : List O) :
    fstStep₃ obj a b l =
      whiskerLeftIso _ (pentagonator (obj a) (obj b) (obj a) (nest obj l)).symm ≪≫
        (α_ _ _ _).symm ≪≫
        whiskerRightIso ((WeakInverse.ofEquivalence
          (associator (obj a) (obj b) (obj a))).tensorRight (nest obj l)).counit _ ≪≫
        λ_ _ ≪≫ (ρ_ _).symm := by
  ext
  unfold fstStep₃ inverseSquare
  generalize ((WeakInverse.ofEquivalence
    (associator (obj a) (obj b) (obj a))).tensorRight (nest obj l)).counit = κ
  dsimp [whiskerLeftIso, whiskerRightIso]
  bicategory

/-- The zigzag on the first letter is read as the straightened zigzag at the head, undone. -/
theorem square_zigzagFstReading_eq (l : List O) :
    (zigzagFstReading obj e c).square l =
      ρ_ _ ≪≫ (zigzagFstHead e (c ≫ braiding (obj a) (obj b)) (nest obj l)).symm ≪≫
        whiskerRightIso (tensorIso (Iso.refl _) (coevHeadTurn c (nest obj l)).symm ≪≫
          (compTensorLeft (obj a) (coevHead c (nest obj l))
            (swapHead (obj a) (obj b) (nest obj l))).symm) _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ (whiskerLeftIso _ (ρ_ _).symm) ≪≫ (λ_ _).symm := by
  rw [square_zigzagFstReading, fstStep₂_eq, fstStep₃_eq]
  have hT := tensor_id_equivalenceSquare (obj a)
    (SymmetricMonoidalBicategoryData.leftUnitor (nest obj l))
    (tensorHom (c ≫ braiding (obj a) (obj b)) (𝟙 (nest obj l)))
    (associator (obj b) (obj a) (nest obj l)).hom
  refine (BicatSquare.changeSides_comp₅ _ _ _ _ _ _ _ _ _ _ _ _ _).trans ?_
  refine Iso.ext ((BicatSquare.comp_zigzag_steps'
    (comp₅TensorRight (SymmetricMonoidalBicategoryData.rightUnitor (obj a)).hom
      (tensorHom (𝟙 (obj a)) (c ≫ braiding (obj a) (obj b)))
      (associator (obj a) (obj b) (obj a)).inv (tensorHom e (𝟙 (obj a)))
      (SymmetricMonoidalBicategoryData.leftUnitor (obj a)).hom (nest obj l))
    (middleUnit (obj a) (nest obj l)) _
    (pentagonator (obj a) (obj b) (obj a) (nest obj l)) _
    (associatorNatFirst e (obj a) (nest obj l)) (leftUnit (obj a) (nest obj l))
    _ _ _ _ hT _).trans ?_)
  generalize coevHeadTurn c (nest obj l) = τ
  generalize tensorIso (Iso.refl (𝟙 (obj a))) τ.symm = σ
  generalize compTensorLeft (obj a) (coevHead c (nest obj l))
    (swapHead (obj a) (obj b) (nest obj l)) = κ
  simp only [Iso.trans_hom, Iso.symm_hom, zigzagFstHead_inv]
  generalize comp₅TensorRight (SymmetricMonoidalBicategoryData.rightUnitor (obj a)).hom
      (tensorHom (𝟙 (obj a)) (c ≫ braiding (obj a) (obj b)))
      (associator (obj a) (obj b) (obj a)).inv (tensorHom e (𝟙 (obj a)))
      (SymmetricMonoidalBicategoryData.leftUnitor (obj a)).hom (nest obj l) = C₅
  dsimp [bicategoricalIsoComp, bicategoricalIso, Layers.single, Layers.append, Layers.evalAppend,
    Layers.eval, Layer.eval, whiskerLeftIso, whiskerRightIso, rightUnitor, leftUnitor, assocInv,
    inverseSquare, id, Word.reading, PathReading.tensor, PathReading.comp, Word.flatten,
    Word.liftLayers, Layers.lift, Word.eval, swap]
  bicategory

/-- A cusp on the first letter matches the move that straightens its zigzag. -/
theorem isNatural_zigzagFst
    (φ' : SymmetricMonoidalBicategoryData.zigzagFst e (c ≫ braiding (obj a) (obj b)) ≅ 𝟙 (obj a))
    (φ : SymmetricMonoidalBicategoryData.zigzagSnd e (c ≫ braiding (obj a) (obj b)) ≅ 𝟙 (obj b))
    (l : List O) :
    BicatSquare.IsNatural ((zigzagFstReading obj e c).square l)
      ((id (G := ElbowLayer a b) (layerHom := ElbowLayer.eval obj e c) (.of a)).square l)
      (tensorHom₂ φ'.hom (𝟙 (𝟙 (nest obj l))))
      ((ElbowMove.zigzagFst l).eval (ElbowIsos.ofCusps φ' φ)).hom := by
  have h := congrArg Iso.hom (square_zigzagFstReading_eq (e := e) (c := c) l)
  simp only [BicatSquare.IsNatural, h]
  generalize hZ : zigzagFstHead e (c ≫ braiding (obj a) (obj b)) (nest obj l) = Z
  have hs : tensorIso (Iso.refl (𝟙 (obj a))) (coevHeadTurn c (nest obj l)).symm ≪≫
      (compTensorLeft (obj a) (coevHead c (nest obj l))
        (swapHead (obj a) (obj b) (nest obj l))).symm =
      (compTensorLeft (obj a) (coevHead c (nest obj l)) (swapHead (obj a) (obj b) (nest obj l)) ≪≫
        tensorIso (Iso.refl _) (coevHeadTurn c (nest obj l))).symm := Iso.ext rfl
  rw [hs]
  generalize hT : compTensorLeft (obj a) (coevHead c (nest obj l))
    (swapHead (obj a) (obj b) (nest obj l)) ≪≫
      tensorIso (Iso.refl _) (coevHeadTurn c (nest obj l)) = τ
  have hm : ((ElbowMove.zigzagFst l).eval (ElbowIsos.ofCusps φ' φ)).hom =
      (tensorHom (𝟙 (obj a)) (coevHead c (nest obj l)) ◁
        tensorHom (𝟙 (obj a)) (swapHead (obj a) (obj b) (nest obj l)) ◁
          (ρ_ (evHead e (nest obj (a :: l)))).hom) ≫ (α_ _ _ _).inv ≫
        τ.hom ▷ evHead e (nest obj (a :: l)) ≫ Z.hom ≫
          tensorHom₂ φ'.hom (𝟙 _) ≫ (tensorId (obj a) (nest obj l)).hom := by
    subst hZ hT
    rfl
  rw [hm]
  dsimp [id, Word.reading, Word.flatten, Word.eval, BicatSquare.idSides, Layers.eval,
    Layer.eval, Layers.single, whiskerLeftIso, whiskerRightIso]
  symm
  calc
    _ = (ρ_ _).hom ⊗≫ (Z.inv ≫ (τ.inv ≫ τ.hom) ▷ evHead e (nest obj (a :: l)) ≫
          Z.hom) ⊗≫ (tensorHom₂ φ'.hom (𝟙 _) ≫ (tensorId (obj a) (nest obj l)).hom) ⊗≫ 𝟙 _ := by
      bicategory
    _ = _ := by
      rw [Iso.inv_hom_id, id_whiskerRight, Category.id_comp, Iso.inv_hom_id]
      bicategory

end SymmetricMonoidalComputad.PathReading

end Canon
