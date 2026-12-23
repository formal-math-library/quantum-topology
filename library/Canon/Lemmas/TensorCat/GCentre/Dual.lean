import Canon.Lemmas.TensorCat.GCentre.RelativeHalfBraiding
import Canon.Lemmas.DrinfeldCenter.Dual

/-!
# Duals in a relative centre

Let `D` be monoidal and let every object of `D` have a left dual in `D`.  An object of the centre
relative to `D` whose underlying object has a right dual has that dual, with the bent inverse
half-braiding, as its right dual (`RelativeCenter.dualObj`, `RelativeCenter.dualPairing`).
-/

universe v u

noncomputable section

namespace CategoryTheory

open MonoidalCategory ExactPairing

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {D : ObjectProperty C}

section Lax

variable [D.IsMonoidal] {Y : C} (φ : ∀ U, D U → (Y ⊗ U ⟶ U ⊗ Y))
  (nat : ∀ {U V : C} (hU : D U) (hV : D V) (f : U ⟶ V), Y ◁ f ≫ φ V hV = φ U hU ≫ f ▷ Y)
  (mon : ∀ U V (hU : D U) (hV : D V) (h : D (U ⊗ V)), φ (U ⊗ V) h =
    (α_ Y U V).inv ≫ φ U hU ▷ V ≫ (α_ U Y V).hom ≫ U ◁ φ V hV ≫ (α_ U V Y).inv)
  (unit : φ (𝟙_ C) D.prop_unit = (ρ_ Y).hom ≫ (λ_ Y).inv)
  (U' U : C) [ExactPairing U' U] (hU' : D U') (hU : D U)

include nat mon unit in
/-- A natural, multiplicative and unital family `Y ⊗ U ⟶ U ⊗ Y` on a monoidal class followed by
its value at a left dual, bent, is the identity. -/
theorem relative_lax_hom_inv_id : φ U hU ≫ rotate U' U (φ U' hU') = 𝟙 (Y ⊗ U) := by
  have hUU' : D (U ⊗ U') := D.prop_tensor hU hU'
  have nat := nat hUU' D.prop_unit (ε_ U' U)
  have mon := mon U U' hU hU' hUU'
  rw [rotate_eq]
  calc φ U hU ≫ 𝟙 _ ⊗≫ (U ⊗ Y) ◁ η_ U' U ⊗≫ U ◁ φ U' hU' ▷ U ⊗≫
        ε_ U' U ▷ (Y ⊗ U) ⊗≫ 𝟙 _
      = 𝟙 _ ⊗≫ (φ U hU ▷ 𝟙_ C ≫ (U ⊗ Y) ◁ η_ U' U) ⊗≫ U ◁ φ U' hU' ▷ U ⊗≫
          ε_ U' U ▷ (Y ⊗ U) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (Y ⊗ U) ◁ η_ U' U ⊗≫ ((α_ Y U U').inv ≫ φ U hU ▷ U' ≫
          (α_ U Y U').hom ≫ U ◁ φ U' hU' ≫ (α_ U U' Y).inv) ▷ U ⊗≫
            ε_ U' U ▷ (Y ⊗ U) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (Y ⊗ U) ◁ η_ U' U ⊗≫ (φ (U ⊗ U') hUU' ≫ ε_ U' U ▷ Y) ▷ U ⊗≫ 𝟙 _ := by
        rw [← mon]; monoidal
    _ = 𝟙 _ ⊗≫ (Y ⊗ U) ◁ η_ U' U ⊗≫
          (Y ◁ ε_ U' U ≫ (ρ_ Y).hom ≫ (λ_ Y).inv) ▷ U ⊗≫ 𝟙 _ := by
        rw [← nat, unit]
    _ = 𝟙 _ ⊗≫ Y ◁ (U ◁ η_ U' U ⊗≫ ε_ U' U ▷ U) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ := by rw [coevaluation_evaluation'']; monoidal

include nat mon unit in
/-- The value at a left dual, bent, followed by a natural, multiplicative and unital family
`Y ⊗ U ⟶ U ⊗ Y` on a monoidal class is the identity. -/
theorem relative_lax_inv_hom_id : rotate U' U (φ U' hU') ≫ φ U hU = 𝟙 (U ⊗ Y) := by
  have hU'U : D (U' ⊗ U) := D.prop_tensor hU' hU
  have nat := nat D.prop_unit hU'U (η_ U' U)
  have mon := mon U' U hU' hU hU'U
  rw [rotate_eq]
  calc (𝟙 _ ⊗≫ (U ⊗ Y) ◁ η_ U' U ⊗≫ U ◁ φ U' hU' ▷ U ⊗≫ ε_ U' U ▷ (Y ⊗ U) ⊗≫ 𝟙 _) ≫
        φ U hU
      = 𝟙 _ ⊗≫ (U ⊗ Y) ◁ η_ U' U ⊗≫ U ◁ φ U' hU' ▷ U ⊗≫
          (ε_ U' U ▷ (Y ⊗ U) ≫ 𝟙_ C ◁ φ U hU) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (U ⊗ Y) ◁ η_ U' U ⊗≫ U ◁ ((α_ Y U' U).inv ≫ φ U' hU' ▷ U ≫
          (α_ U' Y U).hom ≫ U' ◁ φ U hU ≫ (α_ U' U Y).inv) ⊗≫
            ε_ U' U ▷ (U ⊗ Y) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ U ◁ (Y ◁ η_ U' U ≫ φ (U' ⊗ U) hU'U) ⊗≫
          ε_ U' U ▷ (U ⊗ Y) ⊗≫ 𝟙 _ := by
        rw [← mon]; monoidal
    _ = 𝟙 _ ⊗≫ U ◁ (((ρ_ Y).hom ≫ (λ_ Y).inv) ≫ η_ U' U ▷ Y) ⊗≫
          ε_ U' U ▷ (U ⊗ Y) ⊗≫ 𝟙 _ := by
        rw [nat, unit]
    _ = 𝟙 _ ⊗≫ (U ◁ η_ U' U ⊗≫ ε_ U' U ▷ U) ▷ Y ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ := by rw [coevaluation_evaluation'']; monoidal

end Lax

namespace RelativeHalfBraiding

variable {X : C} (σ : RelativeHalfBraiding D X) (X' : C) [ExactPairing X X']

/-- The bent inverse half-braiding at `U`. -/
def bent (U : C) (hU : D U) : X' ⊗ U ⟶ U ⊗ X' :=
  rotate X X' (σ.β U hU).inv

theorem bent_natural {U V : C} (hU : D U) (hV : D V) (f : U ⟶ V) :
    X' ◁ f ≫ σ.bent X' V hV = σ.bent X' U hU ≫ f ▷ X' := by
  have n := σ.inv_naturality hU hV f
  rw [bent, bent, rotate_eq, rotate_eq]
  calc X' ◁ f ≫ 𝟙 _ ⊗≫ (X' ⊗ V) ◁ η_ X X' ⊗≫ X' ◁ (σ.β V hV).inv ▷ X' ⊗≫
        ε_ X X' ▷ (V ⊗ X') ⊗≫ 𝟙 _
      = 𝟙 _ ⊗≫ ((X' ◁ f) ▷ 𝟙_ C ≫ (X' ⊗ V) ◁ η_ X X') ⊗≫ X' ◁ (σ.β V hV).inv ▷ X' ⊗≫
          ε_ X X' ▷ (V ⊗ X') ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (X' ⊗ U) ◁ η_ X X' ⊗≫ X' ◁ (f ▷ X ≫ (σ.β V hV).inv) ▷ X' ⊗≫
          ε_ X X' ▷ (V ⊗ X') ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (X' ⊗ U) ◁ η_ X X' ⊗≫ X' ◁ (σ.β U hU).inv ▷ X' ⊗≫
          (ε_ X X' ▷ (U ⊗ X') ≫ 𝟙_ C ◁ (f ▷ X')) ⊗≫ 𝟙 _ := by
        rw [n, ← whisker_exchange]; monoidal
    _ = _ := by monoidal

theorem bent_tensor (U V : C) (hU : D U) (hV : D V) (h : D (U ⊗ V)) :
    σ.bent X' (U ⊗ V) h = (α_ X' U V).inv ≫ σ.bent X' U hU ▷ V ≫ (α_ U X' V).hom ≫
      U ◁ σ.bent X' V hV ≫ (α_ U V X').inv := by
  symm
  apply eq_rotate
  have eU := coevaluation_rotate X X' (σ.β U hU).inv
  have eV := coevaluation_rotate X X' (σ.β V hV).inv
  change _ ≫ _ ≫ _ ≫ X ◁ ((α_ X' U V).inv ≫ rotate X X' (σ.β U hU).inv ▷ V ≫ (α_ U X' V).hom ≫
    U ◁ rotate X X' (σ.β V hV).inv ≫ (α_ U V X').inv) = _
  calc (λ_ (U ⊗ V)).inv ≫ η_ X X' ▷ (U ⊗ V) ≫ (α_ X X' (U ⊗ V)).hom ≫
        X ◁ ((α_ X' U V).inv ≫ rotate X X' (σ.β U hU).inv ▷ V ≫ (α_ U X' V).hom ≫
          U ◁ rotate X X' (σ.β V hV).inv ≫ (α_ U V X').inv)
      = 𝟙 _ ⊗≫ ((λ_ U).inv ≫ η_ X X' ▷ U ≫ (α_ X X' U).hom ≫
          X ◁ rotate X X' (σ.β U hU).inv) ▷ V ⊗≫ (X ⊗ U) ◁ rotate X X' (σ.β V hV).inv ⊗≫ 𝟙 _ := by
        monoidal
    _ = 𝟙 _ ⊗≫ U ◁ η_ X X' ▷ V ⊗≫ ((σ.β U hU).inv ▷ (X' ⊗ V) ≫
          (X ⊗ U) ◁ rotate X X' (σ.β V hV).inv) ⊗≫ 𝟙 _ := by
        rw [eU]; monoidal
    _ = 𝟙 _ ⊗≫ U ◁ ((λ_ V).inv ≫ η_ X X' ▷ V ≫ (α_ X X' V).hom ≫
          X ◁ rotate X X' (σ.β V hV).inv) ⊗≫ (σ.β U hU).inv ▷ (V ⊗ X') ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
    _ = _ := by rw [eV, σ.inv_tensor U V hU hV h]; monoidal

variable [D.IsMonoidal]

theorem bent_unit : σ.bent X' (𝟙_ C) (D.prop_unit) = (ρ_ X').hom ≫ (λ_ X').inv := by
  symm
  apply eq_rotate
  rw [σ.inv_unit]
  monoidal

/-- The inverse of a relative half-braiding at a right dual of `U` is its value at `U`, bent. -/
theorem inv_eq_rotate (U U' : C) [ExactPairing U U'] (hU : D U) (hU' : D U') :
    (σ.β U' hU').inv = rotate U U' (σ.β U hU).hom := by
  apply Iso.inv_ext
  exact relative_lax_hom_inv_id (fun V hV => (σ.β V hV).hom) (fun hV hW f => σ.naturality hV hW f)
    (fun V W hV hW h => σ.monoidal V W hV hW h) (σ.β_unit _) U U' hU hU'

end RelativeHalfBraiding

namespace RelativeCenter

variable [D.IsMonoidal] (A : RelativeCenter D) (X' : C) [ExactPairing A.1 X']
  (d : C → C) (pair : ∀ U, ExactPairing (d U) U) (hd : ∀ U, D U → D (d U))

/-- The right dual of an object of the relative centre. -/
def dualObj : RelativeCenter D :=
  ⟨X',
    { β := fun U hU =>
        { hom := A.2.bent X' U hU
          inv := @ExactPairing.rotate C _ _ (d U) U (pair U) X' (A.2.bent X' (d U) (hd U hU))
          hom_inv_id := @relative_lax_hom_inv_id C _ _ D _ X' (A.2.bent X')
            (fun hU hV f => A.2.bent_natural X' hU hV f)
            (fun U V hU hV h => A.2.bent_tensor X' U V hU hV h) (A.2.bent_unit X') (d U) U
            (pair U) (hd U hU) hU
          inv_hom_id := @relative_lax_inv_hom_id C _ _ D _ X' (A.2.bent X')
            (fun hU hV f => A.2.bent_natural X' hU hV f)
            (fun U V hU hV h => A.2.bent_tensor X' U V hU hV h) (A.2.bent_unit X') (d U) U
            (pair U) (hd U hU) hU }
      monoidal := fun U V hU hV h => A.2.bent_tensor X' U V hU hV h
      naturality := fun hU hV f => A.2.bent_natural X' hU hV f }⟩

/-- The coevaluation as a morphism of the relative centre. -/
def dualCoev : 𝟙_ (RelativeCenter D) ⟶ A ⊗ dualObj A X' d pair hd :=
  ⟨η_ A.1 X', fun U hU => by
    have e := coevaluation_rotate A.1 X' (A.2.β U hU).inv
    change η_ A.1 X' ▷ U ≫ (α_ A.1 X' U).hom ≫ A.1 ◁ rotate A.1 X' (A.2.β U hU).inv ≫
      (α_ A.1 U X').inv ≫ (A.2.β U hU).hom ▷ X' ≫ (α_ U A.1 X').hom =
      ((λ_ U).hom ≫ (ρ_ U).inv) ≫ U ◁ η_ A.1 X'
    calc _ = (λ_ U).hom ≫ ((λ_ U).inv ≫ η_ A.1 X' ▷ U ≫ (α_ A.1 X' U).hom ≫
          A.1 ◁ rotate A.1 X' (A.2.β U hU).inv) ≫ (α_ A.1 U X').inv ≫
            (A.2.β U hU).hom ▷ X' ≫ (α_ U A.1 X').hom := by simp
      _ = (λ_ U).hom ≫ (ρ_ U).inv ≫ U ◁ η_ A.1 X' ≫ (α_ U A.1 X').inv ≫
            ((A.2.β U hU).inv ≫ (A.2.β U hU).hom) ▷ X' ≫ (α_ U A.1 X').hom := by
        rw [e]; simp
      _ = _ := by simp⟩

/-- The evaluation as a morphism of the relative centre. -/
def dualEv : dualObj A X' d pair hd ⊗ A ⟶ 𝟙_ (RelativeCenter D) :=
  ⟨ε_ A.1 X', fun U hU => by
    have e := rotate_evaluation A.1 X' (A.2.β U hU).inv
    change ε_ A.1 X' ▷ U ≫ (λ_ U).hom ≫ (ρ_ U).inv =
      ((α_ X' A.1 U ≪≫ whiskerLeftIso X' (A.2.β U hU) ≪≫ (α_ X' U A.1).symm ≪≫
        whiskerRightIso ((dualObj A X' d pair hd).2.β U hU) A.1 ≪≫ α_ U X' A.1).hom) ≫
          U ◁ ε_ A.1 X'
    symm
    change ((α_ X' A.1 U).hom ≫ X' ◁ (A.2.β U hU).hom ≫ (α_ X' U A.1).inv ≫
      rotate A.1 X' (A.2.β U hU).inv ▷ A.1 ≫ (α_ U X' A.1).hom) ≫ U ◁ ε_ A.1 X' = _
    simp only [Category.assoc]
    calc _ = (α_ X' A.1 U).hom ≫ X' ◁ (A.2.β U hU).hom ≫ (α_ X' U A.1).inv ≫
          (rotate A.1 X' (A.2.β U hU).inv ▷ A.1 ≫ (α_ U X' A.1).hom ≫ U ◁ ε_ A.1 X' ≫
            (ρ_ U).hom) ≫ (ρ_ U).inv := by simp
      _ = (α_ X' A.1 U).hom ≫ X' ◁ ((A.2.β U hU).hom ≫ (A.2.β U hU).inv) ≫ (α_ X' A.1 U).inv ≫
            ε_ A.1 X' ▷ U ≫ (λ_ U).hom ≫ (ρ_ U).inv := by
        rw [e]; simp
      _ = _ := by simp⟩

/-- The pairing of an object of the relative centre with its right dual. -/
@[instance_reducible]
def dualPairing : ExactPairing A (dualObj A X' d pair hd) where
  coevaluation' := dualCoev A X' d pair hd
  evaluation' := dualEv A X' d pair hd
  coevaluation_evaluation' := hom_ext (ExactPairing.coevaluation_evaluation A.1 X')
  evaluation_coevaluation' := hom_ext (ExactPairing.evaluation_coevaluation A.1 X')

end RelativeCenter

end CategoryTheory
