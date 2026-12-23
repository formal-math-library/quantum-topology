import Canon.Models.KarPrinted

universe w v u

namespace KarCondensation

open CategoryTheory Bicategory CondBimod

variable {B : Type u} [Bicategory.{w, v} B]

namespace Condensate

variable [HomSplitting B] {P : KarObj B} (E : CondBimod P P)
  (Em : CondensationMonad (B := KarObj B) (X := P) E)

/-- The right action of `condensateObj` on `P.e ≫ E.X`: `P.e ◁ mulB`. -/
noncomputable def pcActR : (P.e ≫ E.X) ≫ E.X ⟶ P.e ≫ E.X :=
  (α_ P.e E.X E.X).hom ≫ P.e ◁ mulB E Em

/-- The right coaction of `condensateObj` on `P.e ≫ E.X`: `P.e ◁ comulB`. -/
noncomputable def pcCoactR : P.e ≫ E.X ⟶ (P.e ≫ E.X) ≫ E.X :=
  P.e ◁ comulB E Em ≫ (α_ P.e E.X E.X).inv

/-- `pcCoactR` is a section of `pcActR`. -/
theorem pcCoactR_actR : pcCoactR E Em ≫ pcActR E Em = 𝟙 (P.e ≫ E.X) := by
  calc pcCoactR E Em ≫ pcActR E Em = P.e ◁ (comulB E Em ≫ mulB E Em) := by
        unfold pcCoactR pcActR
        bicategory
    _ = 𝟙 (P.e ≫ E.X) := by rw [comulB_mulB, whiskerLeft_id]

/-- `pcActR` is associative. -/
theorem pcActR_mul : (P.e ≫ E.X) ◁ mulB E Em ≫ pcActR E Em =
    (α_ (P.e ≫ E.X) E.X E.X).inv ≫ pcActR E Em ▷ E.X ≫ pcActR E Em := by
  calc (P.e ≫ E.X) ◁ mulB E Em ≫ pcActR E Em
      = (α_ P.e E.X (E.X ≫ E.X)).hom ≫ P.e ◁ (E.X ◁ mulB E Em ≫ mulB E Em) := by
        unfold pcActR
        bicategory
    _ = (α_ P.e E.X (E.X ≫ E.X)).hom ≫
          P.e ◁ ((α_ E.X E.X E.X).inv ≫ mulB E Em ▷ E.X ≫ mulB E Em) := by
        rw [mulB_assoc]
    _ = (α_ (P.e ≫ E.X) E.X E.X).inv ≫ pcActR E Em ▷ E.X ≫ pcActR E Em := by
        unfold pcActR
        bicategory

/-- `pcCoactR` is coassociative. -/
theorem pcCoactR_comul : pcCoactR E Em ≫ pcCoactR E Em ▷ E.X =
    pcCoactR E Em ≫ (P.e ≫ E.X) ◁ comulB E Em ≫ (α_ (P.e ≫ E.X) E.X E.X).inv := by
  calc pcCoactR E Em ≫ pcCoactR E Em ▷ E.X
      = P.e ◁ (comulB E Em ≫ comulB E Em ▷ E.X) ≫ (α_ P.e (E.X ≫ E.X) E.X).inv ≫
          (α_ P.e E.X E.X).inv ▷ E.X := by
        unfold pcCoactR
        bicategory
    _ = P.e ◁ (comulB E Em ≫ E.X ◁ comulB E Em ≫ (α_ E.X E.X E.X).inv) ≫
          (α_ P.e (E.X ≫ E.X) E.X).inv ≫ (α_ P.e E.X E.X).inv ▷ E.X := by
        rw [comulB_coassoc_right]
    _ = pcCoactR E Em ≫ (P.e ≫ E.X) ◁ comulB E Em ≫ (α_ (P.e ≫ E.X) E.X E.X).inv := by
        unfold pcCoactR
        bicategory

/-- `pcCoactR` is a map of right modules. -/
theorem pcActR_coactR : pcActR E Em ≫ pcCoactR E Em =
    pcCoactR E Em ▷ E.X ≫ (α_ (P.e ≫ E.X) E.X E.X).hom ≫ (P.e ≫ E.X) ◁ mulB E Em := by
  calc pcActR E Em ≫ pcCoactR E Em
      = (α_ P.e E.X E.X).hom ≫ P.e ◁ (mulB E Em ≫ comulB E Em) ≫
          (α_ P.e E.X E.X).inv := by
        unfold pcActR pcCoactR
        bicategory
    _ = (α_ P.e E.X E.X).hom ≫
          P.e ◁ (comulB E Em ▷ E.X ≫ (α_ E.X E.X E.X).hom ≫ E.X ◁ mulB E Em) ≫
          (α_ P.e E.X E.X).inv := by
        rw [comulB_frobenius_right]
    _ = pcCoactR E Em ▷ E.X ≫ (α_ (P.e ≫ E.X) E.X E.X).hom ≫ (P.e ≫ E.X) ◁ mulB E Em := by
        unfold pcCoactR
        bicategory

/-- `productMul` and `pcActR` commute. -/
theorem pc_actL_actR : (α_ (P.e ≫ E.X) (P.e ≫ E.X) E.X).hom ≫
    (P.e ≫ E.X) ◁ pcActR E Em ≫ productMul E Em = productMul E Em ▷ E.X ≫ pcActR E Em := by
  calc (α_ (P.e ≫ E.X) (P.e ≫ E.X) E.X).hom ≫ (P.e ≫ E.X) ◁ pcActR E Em ≫ productMul E Em
      = 𝟙 _ ⊗≫ P.e ◁ E.X ◁ ((α_ P.e E.X E.X).hom ≫ P.e ◁ mulB E Em ≫ E.actL) ⊗≫
          P.e ◁ mulB E Em := by
        unfold pcActR productMul
        bicategory
    _ = 𝟙 _ ⊗≫ P.e ◁ E.X ◁ (E.actL ▷ E.X ≫ mulB E Em) ⊗≫ P.e ◁ mulB E Em := by
        rw [actL_mulB]
    _ = 𝟙 _ ⊗≫ P.e ◁ (E.X ◁ (E.actL ▷ E.X) ⊗≫ (E.X ◁ mulB E Em ≫ mulB E Em)) := by
        bicategory
    _ = 𝟙 _ ⊗≫ P.e ◁ (E.X ◁ (E.actL ▷ E.X) ⊗≫
          ((α_ E.X E.X E.X).inv ≫ mulB E Em ▷ E.X ≫ mulB E Em)) := by
        rw [mulB_assoc]
    _ = productMul E Em ▷ E.X ≫ pcActR E Em := by
        unfold pcActR productMul
        bicategory

/-- The bimodule `printedCondensate ⟶ condensateObj` on `P.e ≫ E.X`: `productMonad` acts on
the left and `monadB` acts on the right through `P.e ◁ mulB`. -/
noncomputable def printedToCond : CondBimod (printedCondensate E Em) (condensateObj E Em) where
  X := P.e ≫ E.X
  actL := productMul E Em
  coactL := productComul E Em
  actR := pcActR E Em
  coactR := pcCoactR E Em
  coactL_actL := productComul_mul E Em
  coactR_actR := pcCoactR_actR E Em
  mul_actL := (regular (printedCondensate E Em)).mul_actL
  actR_mul := pcActR_mul E Em
  coactL_comul := (regular (printedCondensate E Em)).coactL_comul
  coactR_comul := pcCoactR_comul E Em
  actL_coactL := (regular (printedCondensate E Em)).actL_coactL
  actR_coactR := pcActR_coactR E Em
  actL_actR := pc_actL_actR E Em

/-- The right action of `printedCondensate` on `E.X`: the left action of `E`, then `mulB`. -/
noncomputable def cpActR : E.X ≫ (P.e ≫ E.X) ⟶ E.X :=
  E.X ◁ E.actL ≫ mulB E Em

/-- The right coaction of `printedCondensate` on `E.X`: `comulB`, then the left coaction
of `E`. -/
noncomputable def cpCoactR : E.X ⟶ E.X ≫ (P.e ≫ E.X) :=
  comulB E Em ≫ E.X ◁ E.coactL

/-- `cpCoactR` is a section of `cpActR`. -/
theorem cpCoactR_actR : cpCoactR E Em ≫ cpActR E Em = 𝟙 E.X := by
  unfold cpCoactR cpActR
  rw [Category.assoc, ← whiskerLeft_comp_assoc, E.coactL_actL, whiskerLeft_id, Category.id_comp,
    comulB_mulB]

/-- `cpActR` is associative. -/
theorem cpActR_mul : E.X ◁ productMul E Em ≫ cpActR E Em =
    (α_ E.X (P.e ≫ E.X) (P.e ≫ E.X)).inv ≫ cpActR E Em ▷ (P.e ≫ E.X) ≫ cpActR E Em := by
  calc E.X ◁ productMul E Em ≫ cpActR E Em
      = 𝟙 _ ⊗≫ E.X ◁ ((P.e ≫ E.X) ◁ E.actL ≫
          ((α_ P.e E.X E.X).hom ≫ P.e ◁ mulB E Em ≫ E.actL)) ≫ mulB E Em := by
        unfold productMul cpActR
        bicategory
    _ = 𝟙 _ ⊗≫ E.X ◁ ((P.e ≫ E.X) ◁ E.actL ≫ E.actL ▷ E.X ≫ mulB E Em) ≫ mulB E Em := by
        rw [actL_mulB]
    _ = 𝟙 _ ⊗≫ E.X ◁ (((P.e ≫ E.X) ◁ E.actL ≫ E.actL ▷ E.X) ≫ mulB E Em) ≫ mulB E Em := by
        rw [Category.assoc]
    _ = 𝟙 _ ⊗≫ E.X ◁ ((E.actL ▷ (P.e ≫ E.X) ≫ E.X ◁ E.actL) ≫ mulB E Em) ≫ mulB E Em := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (E.X ◁ E.actL) ▷ (P.e ≫ E.X) ⊗≫ (E.X ≫ E.X) ◁ E.actL ⊗≫
          (E.X ◁ mulB E Em ≫ mulB E Em) := by
        bicategory
    _ = 𝟙 _ ⊗≫ (E.X ◁ E.actL) ▷ (P.e ≫ E.X) ⊗≫ (E.X ≫ E.X) ◁ E.actL ⊗≫
          ((α_ E.X E.X E.X).inv ≫ mulB E Em ▷ E.X ≫ mulB E Em) := by
        rw [mulB_assoc]
    _ = 𝟙 _ ⊗≫ (E.X ◁ E.actL) ▷ (P.e ≫ E.X) ⊗≫
          ((E.X ≫ E.X) ◁ E.actL ≫ mulB E Em ▷ E.X) ≫ mulB E Em := by
        bicategory
    _ = 𝟙 _ ⊗≫ (E.X ◁ E.actL) ▷ (P.e ≫ E.X) ⊗≫
          (mulB E Em ▷ (P.e ≫ E.X) ≫ E.X ◁ E.actL) ≫ mulB E Em := by
        rw [whisker_exchange]
    _ = (α_ E.X (P.e ≫ E.X) (P.e ≫ E.X)).inv ≫ cpActR E Em ▷ (P.e ≫ E.X) ≫ cpActR E Em := by
        unfold cpActR
        bicategory

/-- `cpCoactR` is coassociative. -/
theorem cpCoactR_comul : cpCoactR E Em ≫ cpCoactR E Em ▷ (P.e ≫ E.X) =
    cpCoactR E Em ≫ E.X ◁ productComul E Em ≫ (α_ E.X (P.e ≫ E.X) (P.e ≫ E.X)).inv := by
  have hc : comulB E Em ≫ E.X ◁ comulB E Em =
      comulB E Em ≫ comulB E Em ▷ E.X ≫ (α_ E.X E.X E.X).hom := comul_coassoc (monadB E Em)
  symm
  calc cpCoactR E Em ≫ E.X ◁ productComul E Em ≫ (α_ E.X (P.e ≫ E.X) (P.e ≫ E.X)).inv
      = comulB E Em ≫ E.X ◁ ((E.coactL ≫ P.e ◁ comulB E Em) ≫ P.e ◁ (E.X ◁ E.coactL)) ⊗≫
          𝟙 _ := by
        unfold cpCoactR productComul
        bicategory
    _ = comulB E Em ≫ E.X ◁ ((comulB E Em ≫ E.coactL ▷ E.X ≫ (α_ P.e E.X E.X).hom) ≫
          P.e ◁ (E.X ◁ E.coactL)) ⊗≫ 𝟙 _ := by
        rw [coactL_comulB]
    _ = comulB E Em ≫ E.X ◁ (comulB E Em ≫ (E.coactL ▷ E.X ≫ (P.e ≫ E.X) ◁ E.coactL)) ⊗≫
          𝟙 _ := by
        bicategory
    _ = comulB E Em ≫ E.X ◁ (comulB E Em ≫ (E.X ◁ E.coactL ≫ E.coactL ▷ (P.e ≫ E.X))) ⊗≫
          𝟙 _ := by
        rw [whisker_exchange]
    _ = (comulB E Em ≫ E.X ◁ comulB E Em) ⊗≫ E.X ◁ E.X ◁ E.coactL ⊗≫
          E.X ◁ (E.coactL ▷ (P.e ≫ E.X)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = (comulB E Em ≫ comulB E Em ▷ E.X ≫ (α_ E.X E.X E.X).hom) ⊗≫ E.X ◁ E.X ◁ E.coactL ⊗≫
          E.X ◁ (E.coactL ▷ (P.e ≫ E.X)) ⊗≫ 𝟙 _ := by
        rw [hc]
    _ = comulB E Em ≫ (comulB E Em ▷ E.X ≫ (E.X ≫ E.X) ◁ E.coactL) ≫
          (E.X ◁ E.coactL) ▷ (P.e ≫ E.X) := by
        bicategory
    _ = comulB E Em ≫ (E.X ◁ E.coactL ≫ comulB E Em ▷ (P.e ≫ E.X)) ≫
          (E.X ◁ E.coactL) ▷ (P.e ≫ E.X) := by
        rw [← whisker_exchange]
    _ = cpCoactR E Em ≫ cpCoactR E Em ▷ (P.e ≫ E.X) := by
        unfold cpCoactR
        bicategory

/-- `cpCoactR` is a map of right modules. -/
theorem cpActR_coactR : cpActR E Em ≫ cpCoactR E Em =
    cpCoactR E Em ▷ (P.e ≫ E.X) ≫ (α_ E.X (P.e ≫ E.X) (P.e ≫ E.X)).hom ≫
      E.X ◁ productMul E Em := by
  calc cpActR E Em ≫ cpCoactR E Em
      = E.X ◁ E.actL ≫ (mulB E Em ≫ comulB E Em) ≫ E.X ◁ E.coactL := by
        unfold cpActR cpCoactR
        bicategory
    _ = E.X ◁ E.actL ≫ (comulB E Em ▷ E.X ≫ (α_ E.X E.X E.X).hom ≫ E.X ◁ mulB E Em) ≫
          E.X ◁ E.coactL := by
        rw [comulB_frobenius_right]
    _ = (E.X ◁ E.actL ≫ comulB E Em ▷ E.X) ≫ (α_ E.X E.X E.X).hom ≫
          E.X ◁ (mulB E Em ≫ E.coactL) := by
        bicategory
    _ = (comulB E Em ▷ (P.e ≫ E.X) ≫ (E.X ≫ E.X) ◁ E.actL) ≫ (α_ E.X E.X E.X).hom ≫
          E.X ◁ (E.coactL ▷ E.X ≫ (α_ P.e E.X E.X).hom ≫ P.e ◁ mulB E Em) := by
        rw [whisker_exchange, mulB_coactL]
    _ = comulB E Em ▷ (P.e ≫ E.X) ≫ (α_ E.X E.X (P.e ≫ E.X)).hom ≫
          E.X ◁ ((E.X ◁ E.actL ≫ E.coactL ▷ E.X) ≫ (α_ P.e E.X E.X).hom ≫
            P.e ◁ mulB E Em) := by
        bicategory
    _ = comulB E Em ▷ (P.e ≫ E.X) ≫ (α_ E.X E.X (P.e ≫ E.X)).hom ≫
          E.X ◁ ((E.coactL ▷ (P.e ≫ E.X) ≫ (P.e ≫ E.X) ◁ E.actL) ≫ (α_ P.e E.X E.X).hom ≫
            P.e ◁ mulB E Em) := by
        rw [whisker_exchange]
    _ = cpCoactR E Em ▷ (P.e ≫ E.X) ≫ (α_ E.X (P.e ≫ E.X) (P.e ≫ E.X)).hom ≫
          E.X ◁ productMul E Em := by
        unfold cpCoactR productMul
        bicategory

/-- `mulB` and `cpActR` commute. -/
theorem cp_actL_actR : (α_ E.X E.X (P.e ≫ E.X)).hom ≫ E.X ◁ cpActR E Em ≫ mulB E Em =
    mulB E Em ▷ (P.e ≫ E.X) ≫ cpActR E Em := by
  symm
  calc mulB E Em ▷ (P.e ≫ E.X) ≫ cpActR E Em
      = (mulB E Em ▷ (P.e ≫ E.X) ≫ E.X ◁ E.actL) ≫ mulB E Em := by
        unfold cpActR
        rw [Category.assoc]
    _ = ((E.X ≫ E.X) ◁ E.actL ≫ mulB E Em ▷ E.X) ≫ mulB E Em := by
        rw [whisker_exchange]
    _ = (E.X ≫ E.X) ◁ E.actL ≫ (α_ E.X E.X E.X).hom ≫ E.X ◁ mulB E Em ≫ mulB E Em := by
        rw [Category.assoc, mulB_assoc_left]
    _ = (α_ E.X E.X (P.e ≫ E.X)).hom ≫ E.X ◁ cpActR E Em ≫ mulB E Em := by
        unfold cpActR
        bicategory

/-- The bimodule `condensateObj ⟶ printedCondensate` on `E.X`: `monadB` acts on the left and
`productMonad` acts on the right through the left action of `E` and `mulB`. -/
noncomputable def condToPrinted : CondBimod (condensateObj E Em) (printedCondensate E Em) where
  X := E.X
  actL := mulB E Em
  coactL := comulB E Em
  actR := cpActR E Em
  coactR := cpCoactR E Em
  coactL_actL := comulB_mulB E Em
  coactR_actR := cpCoactR_actR E Em
  mul_actL := mulB_assoc_left E Em
  actR_mul := cpActR_mul E Em
  coactL_comul := comul_coassoc (monadB E Em)
  coactR_comul := cpCoactR_comul E Em
  actL_coactL := (comulB_frobenius_left E Em).symm
  actR_coactR := cpActR_coactR E Em
  actL_actR := cp_actL_actR E Em

/-- `pcActR` carries the right action of `condToPrinted` to `productMul`. -/
theorem pcActR_cpActR : (α_ (P.e ≫ E.X) E.X (P.e ≫ E.X)).hom ≫ (P.e ≫ E.X) ◁ cpActR E Em ≫
    pcActR E Em = pcActR E Em ▷ (P.e ≫ E.X) ≫ productMul E Em := by
  symm
  calc pcActR E Em ▷ (P.e ≫ E.X) ≫ productMul E Em
      = 𝟙 _ ⊗≫ P.e ◁ ((mulB E Em ▷ (P.e ≫ E.X) ≫ E.X ◁ E.actL) ≫ mulB E Em) := by
        unfold pcActR productMul
        bicategory
    _ = 𝟙 _ ⊗≫ P.e ◁ (((E.X ≫ E.X) ◁ E.actL ≫ mulB E Em ▷ E.X) ≫ mulB E Em) := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ P.e ◁ ((E.X ≫ E.X) ◁ E.actL ≫ (α_ E.X E.X E.X).hom ≫ E.X ◁ mulB E Em ≫
          mulB E Em) := by
        rw [Category.assoc, mulB_assoc_left]
    _ = (α_ (P.e ≫ E.X) E.X (P.e ≫ E.X)).hom ≫ (P.e ≫ E.X) ◁ cpActR E Em ≫ pcActR E Em := by
        unfold cpActR pcActR
        bicategory

/-- `cpActR` carries the right action of `printedToCond` to `mulB`. -/
theorem cpActR_pcActR : (α_ E.X (P.e ≫ E.X) E.X).hom ≫ E.X ◁ pcActR E Em ≫ cpActR E Em =
    cpActR E Em ▷ E.X ≫ mulB E Em := by
  calc (α_ E.X (P.e ≫ E.X) E.X).hom ≫ E.X ◁ pcActR E Em ≫ cpActR E Em
      = (α_ E.X (P.e ≫ E.X) E.X).hom ≫
          E.X ◁ ((α_ P.e E.X E.X).hom ≫ P.e ◁ mulB E Em ≫ E.actL) ≫ mulB E Em := by
        unfold pcActR cpActR
        bicategory
    _ = (α_ E.X (P.e ≫ E.X) E.X).hom ≫ E.X ◁ (E.actL ▷ E.X ≫ mulB E Em) ≫ mulB E Em := by
        rw [actL_mulB]
    _ = (E.X ◁ E.actL) ▷ E.X ≫ (α_ E.X E.X E.X).hom ≫ E.X ◁ mulB E Em ≫ mulB E Em := by
        bicategory
    _ = cpActR E Em ▷ E.X ≫ mulB E Em := by
        rw [← mulB_assoc_left]
        unfold cpActR
        bicategory

/-- The right action and coaction of `printedToCond` split the relative idempotent of
`printedToCond ∘ condToPrinted` through `𝟙 printedCondensate`. -/
noncomputable def relImagePC : RelImage (printedToCond E Em) (condToPrinted E Em)
    (regular (printedCondensate E Em)) where
  r := pcActR E Em
  s := pcCoactR E Em
  s_r := pcCoactR_actR E Em
  r_s := (relIdem_regular_right (printedToCond E Em)).symm
  actL := (rightUnit (printedToCond E Em)).actL
  actR := pcActR_cpActR E Em

/-- The right action and coaction of `condToPrinted` split the relative idempotent of
`condToPrinted ∘ printedToCond` through `𝟙 condensateObj`. -/
noncomputable def relImageCP : RelImage (condToPrinted E Em) (printedToCond E Em)
    (regular (condensateObj E Em)) where
  r := cpActR E Em
  s := cpCoactR E Em
  s_r := cpCoactR_actR E Em
  r_s := (relIdem_regular_right (condToPrinted E Em)).symm
  actL := (rightUnit (condToPrinted E Em)).actL
  actR := cpActR_pcActR E Em

/-- The unit `𝟙 printedCondensate ≅ printedToCond ≫ condToPrinted` in `Kar(𝓑)`. -/
noncomputable def printedUnit :
    𝟙 (printedCondensate E Em) ≅ printedToCond E Em ≫ condToPrinted E Em :=
  (relImagePC E Em).iso.symm

/-- The counit `condToPrinted ≫ printedToCond ≅ 𝟙 condensateObj` in `Kar(𝓑)`; the counit of
`printedCondensateEquiv` is its adjointification. -/
noncomputable def printedCounit :
    condToPrinted E Em ≫ printedToCond E Em ≅ 𝟙 (condensateObj E Em) :=
  (relImageCP E Em).iso

/-- **The printed condensate is equivalent to the compiled one** (as objects of `Kar(𝓑)`; the transport of the condensation is not proved here; Gaiotto–Johnson-Freyd, Theorem 2.3.11, prints the
object, not this equivalence). The product condensation monad
`(P.obj, P.e ≫ E.X, productMonad)` and the condensate `(P.obj, E.X, monadB)` of
`karIsKaroubiComplete` are equivalent objects of `Kar(𝓑)`, by `printedToCond` and
`condToPrinted`. -/
noncomputable def printedCondensateEquiv : printedCondensate E Em ≌ condensateObj E Em :=
  Equivalence.mkOfAdjointifyCounit (f := printedToCond E Em) (g := condToPrinted E Em)
    (printedUnit E Em) (printedCounit E Em)

end Condensate

end KarCondensation

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
