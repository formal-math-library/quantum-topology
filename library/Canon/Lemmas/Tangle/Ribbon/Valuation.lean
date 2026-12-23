import Canon.Lemmas.Autonomous.WordEval
import Canon.Lemmas.Tangle.Ribbon.Presented
import Canon.Lemmas.TensorCat.DualKink
import Canon.Lemmas.TensorCat.TwistKink

/-!
# The presented ribbon category in a ribbon category

Let `θ` be a ribbon structure on a braided monoidal category `C` with duals and `X` an object
of `C`. The generators of the presented ribbon category `TangleB.RibbonCat` have values in `C`:
the sign `true` is sent to `X` and the sign `false` to `Xᘁ`, the cup and the cap of sign `true`
to the coevaluation and the evaluation of `X`, those of sign `false` to the pairing of `Xᘁ` with
`X` twisted by `θ` (`TensorCat.twistedPairing`), the positive crossings to the braiding and the
negative crossings to its inverse.

* `TangleB.RibbonCat.valuation θ X`: this valuation of the generating data; its evaluation
  functor `(valuation θ X).functor` is a monoidal functor on the planar diagrams
  `TangleB.RibbonCat.Diag`.
* `TangleB.RibbonCat.valuation_map_curlR_true`, `valuation_map_curlR_false`,
  `valuation_map_curlL_true`, `valuation_map_curlL_false`: the four curls of a strand are sent
  to the twist of its object and to the inverse twist.
* `TangleB.RibbonCat.valuation_respects`: the evaluation functor identifies the two sides of
  every relation of `TangleB.RibbonCat.Rel`, so that it descends to `TangleB.RibbonCat`.
* `TangleB.RibbonCat.valuation_map_curlR_eq_twist`: the positive right curl of a strand is sent
  to the component of `θ` at the image of the strand.

The relations are checked in `C` after the structure isomorphisms of the evaluation functor are
written out: what remains is the Yang–Baxter equation, the passage of a strand across a cup or
a cap (`Canon.Lemmas.Pivotal.CupSlide`) and the eight kinks of `X` and `Xᘁ`
(`Canon.Lemmas.TensorCat.DualKink`).
-/

open CategoryTheory MonoidalCategory BraidedCategory Autonomous Autonomous.WordCat

universe v u w

namespace Autonomous.WordCat

variable {S : Sig.{w}} {D : Type u} [Category.{v} D] [MonoidalCategory D] (V : Valuation S D)

/-- The tensorator of the evaluation functor. -/
theorem Valuation.functor_μ (A B : Obj S) :
    Functor.LaxMonoidal.μ V.functor A B = (appIso V.obj A.as B.as).inv := rfl

/-- The cotensorator of the evaluation functor. -/
theorem Valuation.functor_δ (A B : Obj S) :
    Functor.OplaxMonoidal.δ V.functor A B = (appIso V.obj A.as B.as).hom := rfl

/-- The unit comparison of the evaluation functor. -/
theorem Valuation.functor_ε : Functor.LaxMonoidal.ε V.functor = 𝟙 (𝟙_ D) := rfl

/-- The counit comparison of the evaluation functor. -/
theorem Valuation.functor_η : Functor.OplaxMonoidal.η V.functor = 𝟙 (𝟙_ D) := rfl

end Autonomous.WordCat

namespace TangleB.RibbonCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

/-- The object of a sign: the chosen object for `true`, its dual for `false`. -/
def valuationObj (X : C) : Bool → C
  | true => X
  | false => (Xᘁ : C)

/-- The valuation of the generating data of the presented ribbon category in a braided monoidal
category with duals, for an automorphism `θ` of the identity functor and an object `X`: the
signs are sent to `X` and `Xᘁ`, the sign `true` is paired with `false` by the duality of `X`
and the sign `false` with `true` by the pairing twisted by `θ`, a positive crossing of the
strands `s` and `t` is sent to the braiding and a negative one to the inverse braiding, between
the unitors of the two-letter words. -/
def valuation (θ : 𝟭 C ≅ 𝟭 C) (X : C) : Valuation sig C where
  obj := valuationObj X
  pairing s := match s with
    | true => (inferInstance : ExactPairing X (Xᘁ : C))
    | false => TensorCat.twistedPairing θ X
  box g := match g with
    | (true, s, t) => valuationObj X s ◁ (ρ_ (valuationObj X t)).hom ≫
        (β_ (valuationObj X s) (valuationObj X t)).hom ≫
        valuationObj X t ◁ (ρ_ (valuationObj X s)).inv
    | (false, s, t) => valuationObj X s ◁ (ρ_ (valuationObj X t)).hom ≫
        (β_ (valuationObj X t) (valuationObj X s)).inv ≫
        valuationObj X t ◁ (ρ_ (valuationObj X s)).inv

variable (θ : 𝟭 C ≅ 𝟭 C) (X : C)

/-- The objects of the valuation. -/
theorem valuation_obj : (valuation θ X).obj = valuationObj X := rfl

/-- A positive crossing is sent to the braiding, between the unitors of the two-letter
words. -/
theorem valuation_map_cross_true (s t : Bool) :
    (valuation θ X).functor.map (Diag.cross true s t) =
      valuationObj X s ◁ (ρ_ (valuationObj X t)).hom ≫
        (β_ (valuationObj X s) (valuationObj X t)).hom ≫
        valuationObj X t ◁ (ρ_ (valuationObj X s)).inv :=
  (valuation θ X).functor_map_genHom _

/-- A negative crossing is sent to the inverse braiding, between the unitors of the two-letter
words. -/
theorem valuation_map_cross_false (s t : Bool) :
    (valuation θ X).functor.map (Diag.cross false s t) =
      valuationObj X s ◁ (ρ_ (valuationObj X t)).hom ≫
        (β_ (valuationObj X t) (valuationObj X s)).inv ≫
        valuationObj X t ◁ (ρ_ (valuationObj X s)).inv :=
  (valuation θ X).functor_map_genHom _

/-- A cup is sent to the coevaluation of the pairing of its sign. -/
theorem valuation_map_cup (s : Bool) :
    (valuation θ X).functor.map (Diag.cup s) =
      @ExactPairing.coevaluation C _ _ (valuationObj X s) (valuationObj X (!s))
          ((valuation θ X).pairing s) ≫
        valuationObj X s ◁ (ρ_ (valuationObj X (!s))).inv :=
  (valuation θ X).functor_map_genHom _

/-- A cap is sent to the evaluation of the pairing of its sign. -/
theorem valuation_map_cap (s : Bool) :
    (valuation θ X).functor.map (Diag.cap s) =
      valuationObj X (!s) ◁ (ρ_ (valuationObj X s)).hom ≫
        @ExactPairing.evaluation C _ _ (valuationObj X s) (valuationObj X (!s))
          ((valuation θ X).pairing s) :=
  (valuation θ X).functor_map_genHom _


/-- The cup of sign `true` is sent to the coevaluation of `X`. -/
theorem valuation_map_cup_true :
    (valuation θ X).functor.map (Diag.cup true) = η_ X (Xᘁ : C) ≫ X ◁ (ρ_ (Xᘁ : C)).inv :=
  valuation_map_cup θ X true

/-- The cap of sign `true` is sent to the evaluation of `X`. -/
theorem valuation_map_cap_true :
    (valuation θ X).functor.map (Diag.cap true) = (Xᘁ : C) ◁ (ρ_ X).hom ≫ ε_ X (Xᘁ : C) :=
  valuation_map_cap θ X true

/-- The cup of sign `false` is sent to the coevaluation of the twisted pairing. -/
theorem valuation_map_cup_false :
    (valuation θ X).functor.map (Diag.cup false) =
      @ExactPairing.coevaluation C _ _ (Xᘁ : C) X (TensorCat.twistedPairing θ X) ≫
        (Xᘁ : C) ◁ (ρ_ X).inv :=
  valuation_map_cup θ X false

/-- The cap of sign `false` is sent to the evaluation of the twisted pairing. -/
theorem valuation_map_cap_false :
    (valuation θ X).functor.map (Diag.cap false) =
      X ◁ (ρ_ (Xᘁ : C)).hom ≫
        @ExactPairing.evaluation C _ _ (Xᘁ : C) X (TensorCat.twistedPairing θ X) :=
  valuation_map_cap θ X false

/-- The cup to the word `[false, true]` is sent to the coevaluation of the twisted pairing. -/
theorem valuation_map_cup'_true :
    (valuation θ X).functor.map (Diag.cup' true) =
      @ExactPairing.coevaluation C _ _ (Xᘁ : C) X (TensorCat.twistedPairing θ X) ≫
        (Xᘁ : C) ◁ (ρ_ X).inv :=
  valuation_map_cup θ X false

/-- The cap from the word `[true, false]` is sent to the evaluation of the twisted pairing. -/
theorem valuation_map_cap'_true :
    (valuation θ X).functor.map (Diag.cap' true) =
      X ◁ (ρ_ (Xᘁ : C)).hom ≫
        @ExactPairing.evaluation C _ _ (Xᘁ : C) X (TensorCat.twistedPairing θ X) :=
  valuation_map_cap θ X false

/-- The cup to the word `[true, false]` is sent to the coevaluation of `X`. -/
theorem valuation_map_cup'_false :
    (valuation θ X).functor.map (Diag.cup' false) = η_ X (Xᘁ : C) ≫ X ◁ (ρ_ (Xᘁ : C)).inv :=
  valuation_map_cup θ X true

/-- The cap from the word `[false, true]` is sent to the evaluation of `X`. -/
theorem valuation_map_cap'_false :
    (valuation θ X).functor.map (Diag.cap' false) = (Xᘁ : C) ◁ (ρ_ X).hom ≫ ε_ X (Xᘁ : C) :=
  valuation_map_cap θ X true

variable {θ}

/-- The positive right curl of the strand `true` is sent to the twist of `X`. -/
theorem valuation_map_curlR_true_true :
    (valuation θ X).functor.map (Diag.curlR true true) = θ.hom.app X ▷ 𝟙_ C := by
  have h := Pivotal.rightPartialTrace_braiding_self X (Xᘁ : C) (θ.app X)
  dsimp only [Pivotal.rightPartialTrace] at h
  dsimp only [Diag.curlR]
  simp only [Functor.map_comp, Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_whiskerRight,
    Functor.Monoidal.map_associator, Functor.Monoidal.map_associator_inv,
    Functor.Monoidal.map_rightUnitor, Functor.Monoidal.map_rightUnitor_inv,
    valuation_map_cross_true, valuation_map_cup_true, valuation_map_cap'_true]
  simp only [Valuation.functor_μ, Valuation.functor_δ, Valuation.functor_ε, Valuation.functor_η]
  dsimp only [Valuation.functor_obj, Diag.pt, Obj.as_mk, tensor_as, unit_as, List.cons_append,
    List.nil_append, listObj, appIso_cons_hom, appIso_nil_hom, appIso_cons_inv, appIso_nil_inv,
    valuation_obj, Bool.not_true, Bool.not_false]
  dsimp only [valuationObj]
  calc
    _ = 𝟙 _ ⊗≫ ((ρ_ X).inv ≫ X ◁ η_ X (Xᘁ : C) ≫ (α_ X X (Xᘁ : C)).inv ≫
          (β_ X X).hom ▷ (Xᘁ : C) ≫ (α_ X X (Xᘁ : C)).hom ≫
          X ◁ @ExactPairing.evaluation C _ _ (Xᘁ : C) X (TensorCat.twistedPairing θ X) ≫
          (ρ_ X).hom) ▷ 𝟙_ C ⊗≫ 𝟙 _ := by
      monoidal
    _ = _ := by
      rw [h]; monoidal

/-- The negative right curl of the strand `true` is sent to the inverse twist of `X`. -/
theorem valuation_map_curlR_false_true (hθ : TensorCat.IsRibbon θ) :
    (valuation θ X).functor.map (Diag.curlR false true) = θ.inv.app X ▷ 𝟙_ C := by
  have h := hθ.rightPartialTrace_braiding_inv_self X
  dsimp only [Pivotal.rightPartialTrace] at h
  dsimp only [Diag.curlR]
  simp only [Functor.map_comp, Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_whiskerRight,
    Functor.Monoidal.map_associator, Functor.Monoidal.map_associator_inv,
    Functor.Monoidal.map_rightUnitor, Functor.Monoidal.map_rightUnitor_inv,
    valuation_map_cross_false, valuation_map_cup_true, valuation_map_cap'_true]
  simp only [Valuation.functor_μ, Valuation.functor_δ, Valuation.functor_ε, Valuation.functor_η]
  dsimp only [Valuation.functor_obj, Diag.pt, Obj.as_mk, tensor_as, unit_as, List.cons_append,
    List.nil_append, listObj, appIso_cons_hom, appIso_nil_hom, appIso_cons_inv, appIso_nil_inv,
    valuation_obj, Bool.not_true, Bool.not_false]
  dsimp only [valuationObj]
  calc
    _ = 𝟙 _ ⊗≫ ((ρ_ X).inv ≫ X ◁ η_ X (Xᘁ : C) ≫ (α_ X X (Xᘁ : C)).inv ≫
          (β_ X X).inv ▷ (Xᘁ : C) ≫ (α_ X X (Xᘁ : C)).hom ≫
          X ◁ @ExactPairing.evaluation C _ _ (Xᘁ : C) X (TensorCat.twistedPairing θ X) ≫
          (ρ_ X).hom) ▷ 𝟙_ C ⊗≫ 𝟙 _ := by
      monoidal
    _ = _ := by
      rw [h]; monoidal

/-- The positive left curl of the strand `true` is sent to the twist of `X`. -/
theorem valuation_map_curlL_true_true (hθ : TensorCat.IsRibbon θ) :
    (valuation θ X).functor.map (Diag.curlL true true) = θ.hom.app X ▷ 𝟙_ C := by
  have h := Pivotal.leftPartialTrace_braiding_self X (Xᘁ : C) (θ.app X)
    (Pivotal.braiding_inv_comp_evaluation_of_twist X (Xᘁ : C) (θ.app X) (θ.hom.app (Xᘁ : C))
      (hθ.1.whiskerRight_app_comp_monodromy_comp_evaluation X (Xᘁ : C))
      (hθ.whiskerRight_app_comp_evaluation X (Xᘁ : C)))
  dsimp only [Pivotal.leftPartialTrace] at h
  dsimp only [Diag.curlL]
  simp only [Functor.map_comp, Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_whiskerRight,
    Functor.Monoidal.map_associator, Functor.Monoidal.map_associator_inv,
    Functor.Monoidal.map_leftUnitor, Functor.Monoidal.map_leftUnitor_inv,
    valuation_map_cross_true, valuation_map_cup'_true, valuation_map_cap_true]
  simp only [Valuation.functor_μ, Valuation.functor_δ, Valuation.functor_ε, Valuation.functor_η]
  dsimp only [Valuation.functor_obj, Diag.pt, Obj.as_mk, tensor_as, unit_as, List.cons_append,
    List.nil_append, listObj, appIso_cons_hom, appIso_nil_hom, appIso_cons_inv, appIso_nil_inv,
    valuation_obj, Bool.not_true, Bool.not_false]
  dsimp only [valuationObj]
  calc
    _ = 𝟙 _ ⊗≫ ((λ_ X).inv ≫
          @ExactPairing.coevaluation C _ _ (Xᘁ : C) X (TensorCat.twistedPairing θ X) ▷ X ≫
          (α_ (Xᘁ : C) X X).hom ≫
          (Xᘁ : C) ◁ (β_ X X).hom ≫ (α_ (Xᘁ : C) X X).inv ≫
          ε_ X (Xᘁ : C) ▷ X ≫
          (λ_ X).hom) ▷ 𝟙_ C ⊗≫ 𝟙 _ := by
      monoidal
    _ = _ := by
      rw [h]; monoidal

/-- The negative left curl of the strand `true` is sent to the inverse twist of `X`. -/
theorem valuation_map_curlL_false_true :
    (valuation θ X).functor.map (Diag.curlL false true) = θ.inv.app X ▷ 𝟙_ C := by
  have h := Pivotal.leftPartialTrace_braiding_inv X (Xᘁ : C) (θ.app X)
  dsimp only [Pivotal.leftPartialTrace] at h
  dsimp only [Diag.curlL]
  simp only [Functor.map_comp, Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_whiskerRight,
    Functor.Monoidal.map_associator, Functor.Monoidal.map_associator_inv,
    Functor.Monoidal.map_leftUnitor, Functor.Monoidal.map_leftUnitor_inv,
    valuation_map_cross_false, valuation_map_cup'_true, valuation_map_cap_true]
  simp only [Valuation.functor_μ, Valuation.functor_δ, Valuation.functor_ε, Valuation.functor_η]
  dsimp only [Valuation.functor_obj, Diag.pt, Obj.as_mk, tensor_as, unit_as, List.cons_append,
    List.nil_append, listObj, appIso_cons_hom, appIso_nil_hom, appIso_cons_inv, appIso_nil_inv,
    valuation_obj, Bool.not_true, Bool.not_false]
  dsimp only [valuationObj]
  calc
    _ = 𝟙 _ ⊗≫ ((λ_ X).inv ≫
          @ExactPairing.coevaluation C _ _ (Xᘁ : C) X (TensorCat.twistedPairing θ X) ▷ X ≫
          (α_ (Xᘁ : C) X X).hom ≫
          (Xᘁ : C) ◁ (β_ X X).inv ≫ (α_ (Xᘁ : C) X X).inv ≫
          ε_ X (Xᘁ : C) ▷ X ≫
          (λ_ X).hom) ▷ 𝟙_ C ⊗≫ 𝟙 _ := by
      monoidal
    _ = _ := by
      rw [h]; monoidal

/-- The positive right curl of the strand `false` is sent to the twist of `Xᘁ`. -/
theorem valuation_map_curlR_true_false (hθ : TensorCat.IsRibbon θ) :
    (valuation θ X).functor.map (Diag.curlR true false) = θ.hom.app (Xᘁ : C) ▷ 𝟙_ C := by
  have h := hθ.rightPartialTrace_braiding_self_dual X
  dsimp only [Pivotal.rightPartialTrace] at h
  dsimp only [Diag.curlR]
  simp only [Functor.map_comp, Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_whiskerRight,
    Functor.Monoidal.map_associator, Functor.Monoidal.map_associator_inv,
    Functor.Monoidal.map_rightUnitor, Functor.Monoidal.map_rightUnitor_inv,
    valuation_map_cross_true, valuation_map_cup_false, valuation_map_cap'_false]
  simp only [Valuation.functor_μ, Valuation.functor_δ, Valuation.functor_ε, Valuation.functor_η]
  dsimp only [Valuation.functor_obj, Diag.pt, Obj.as_mk, tensor_as, unit_as, List.cons_append,
    List.nil_append, listObj, appIso_cons_hom, appIso_nil_hom, appIso_cons_inv, appIso_nil_inv,
    valuation_obj, Bool.not_true, Bool.not_false]
  dsimp only [valuationObj]
  calc
    _ = 𝟙 _ ⊗≫ ((ρ_ (Xᘁ : C)).inv ≫
          (Xᘁ : C) ◁ @ExactPairing.coevaluation C _ _ (Xᘁ : C) X (TensorCat.twistedPairing θ X) ≫
          (α_ (Xᘁ : C) (Xᘁ : C) X).inv ≫
          (β_ (Xᘁ : C) (Xᘁ : C)).hom ▷ X ≫ (α_ (Xᘁ : C) (Xᘁ : C) X).hom ≫
          (Xᘁ : C) ◁ ε_ X (Xᘁ : C) ≫
          (ρ_ (Xᘁ : C)).hom) ▷ 𝟙_ C ⊗≫ 𝟙 _ := by
      monoidal
    _ = _ := by
      rw [h]; monoidal

/-- The negative right curl of the strand `false` is sent to the inverse twist of `Xᘁ`. -/
theorem valuation_map_curlR_false_false (hθ : TensorCat.IsRibbon θ) :
    (valuation θ X).functor.map (Diag.curlR false false) = θ.inv.app (Xᘁ : C) ▷ 𝟙_ C := by
  have h := hθ.rightPartialTrace_braiding_inv_self_dual X
  dsimp only [Pivotal.rightPartialTrace] at h
  dsimp only [Diag.curlR]
  simp only [Functor.map_comp, Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_whiskerRight,
    Functor.Monoidal.map_associator, Functor.Monoidal.map_associator_inv,
    Functor.Monoidal.map_rightUnitor, Functor.Monoidal.map_rightUnitor_inv,
    valuation_map_cross_false, valuation_map_cup_false, valuation_map_cap'_false]
  simp only [Valuation.functor_μ, Valuation.functor_δ, Valuation.functor_ε, Valuation.functor_η]
  dsimp only [Valuation.functor_obj, Diag.pt, Obj.as_mk, tensor_as, unit_as, List.cons_append,
    List.nil_append, listObj, appIso_cons_hom, appIso_nil_hom, appIso_cons_inv, appIso_nil_inv,
    valuation_obj, Bool.not_true, Bool.not_false]
  dsimp only [valuationObj]
  calc
    _ = 𝟙 _ ⊗≫ ((ρ_ (Xᘁ : C)).inv ≫
          (Xᘁ : C) ◁ @ExactPairing.coevaluation C _ _ (Xᘁ : C) X (TensorCat.twistedPairing θ X) ≫
          (α_ (Xᘁ : C) (Xᘁ : C) X).inv ≫
          (β_ (Xᘁ : C) (Xᘁ : C)).inv ▷ X ≫ (α_ (Xᘁ : C) (Xᘁ : C) X).hom ≫
          (Xᘁ : C) ◁ ε_ X (Xᘁ : C) ≫
          (ρ_ (Xᘁ : C)).hom) ▷ 𝟙_ C ⊗≫ 𝟙 _ := by
      monoidal
    _ = _ := by
      rw [h]; monoidal

/-- The positive left curl of the strand `false` is sent to the twist of `Xᘁ`. -/
theorem valuation_map_curlL_true_false (hθ : TensorCat.IsRibbon θ) :
    (valuation θ X).functor.map (Diag.curlL true false) = θ.hom.app (Xᘁ : C) ▷ 𝟙_ C := by
  have h := hθ.leftPartialTrace_braiding_self_dual X
  dsimp only [Pivotal.leftPartialTrace] at h
  dsimp only [Diag.curlL]
  simp only [Functor.map_comp, Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_whiskerRight,
    Functor.Monoidal.map_associator, Functor.Monoidal.map_associator_inv,
    Functor.Monoidal.map_leftUnitor, Functor.Monoidal.map_leftUnitor_inv,
    valuation_map_cross_true, valuation_map_cup'_false, valuation_map_cap_false]
  simp only [Valuation.functor_μ, Valuation.functor_δ, Valuation.functor_ε, Valuation.functor_η]
  dsimp only [Valuation.functor_obj, Diag.pt, Obj.as_mk, tensor_as, unit_as, List.cons_append,
    List.nil_append, listObj, appIso_cons_hom, appIso_nil_hom, appIso_cons_inv, appIso_nil_inv,
    valuation_obj, Bool.not_true, Bool.not_false]
  dsimp only [valuationObj]
  calc
    _ = 𝟙 _ ⊗≫ ((λ_ (Xᘁ : C)).inv ≫ η_ X (Xᘁ : C) ▷ (Xᘁ : C) ≫ (α_ X (Xᘁ : C) (Xᘁ : C)).hom ≫
          X ◁ (β_ (Xᘁ : C) (Xᘁ : C)).hom ≫ (α_ X (Xᘁ : C) (Xᘁ : C)).inv ≫
          @ExactPairing.evaluation C _ _ (Xᘁ : C) X (TensorCat.twistedPairing θ X) ▷ (Xᘁ : C) ≫
          (λ_ (Xᘁ : C)).hom) ▷ 𝟙_ C ⊗≫ 𝟙 _ := by
      monoidal
    _ = _ := by
      rw [h]; monoidal

/-- The negative left curl of the strand `false` is sent to the inverse twist of `Xᘁ`. -/
theorem valuation_map_curlL_false_false (hθ : TensorCat.IsRibbon θ) :
    (valuation θ X).functor.map (Diag.curlL false false) = θ.inv.app (Xᘁ : C) ▷ 𝟙_ C := by
  have h := hθ.leftPartialTrace_braiding_inv_self_dual X
  dsimp only [Pivotal.leftPartialTrace] at h
  dsimp only [Diag.curlL]
  simp only [Functor.map_comp, Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_whiskerRight,
    Functor.Monoidal.map_associator, Functor.Monoidal.map_associator_inv,
    Functor.Monoidal.map_leftUnitor, Functor.Monoidal.map_leftUnitor_inv,
    valuation_map_cross_false, valuation_map_cup'_false, valuation_map_cap_false]
  simp only [Valuation.functor_μ, Valuation.functor_δ, Valuation.functor_ε, Valuation.functor_η]
  dsimp only [Valuation.functor_obj, Diag.pt, Obj.as_mk, tensor_as, unit_as, List.cons_append,
    List.nil_append, listObj, appIso_cons_hom, appIso_nil_hom, appIso_cons_inv, appIso_nil_inv,
    valuation_obj, Bool.not_true, Bool.not_false]
  dsimp only [valuationObj]
  calc
    _ = 𝟙 _ ⊗≫ ((λ_ (Xᘁ : C)).inv ≫ η_ X (Xᘁ : C) ▷ (Xᘁ : C) ≫ (α_ X (Xᘁ : C) (Xᘁ : C)).hom ≫
          X ◁ (β_ (Xᘁ : C) (Xᘁ : C)).inv ≫ (α_ X (Xᘁ : C) (Xᘁ : C)).inv ≫
          @ExactPairing.evaluation C _ _ (Xᘁ : C) X (TensorCat.twistedPairing θ X) ▷ (Xᘁ : C) ≫
          (λ_ (Xᘁ : C)).hom) ▷ 𝟙_ C ⊗≫ 𝟙 _ := by
      monoidal
    _ = _ := by
      rw [h]; monoidal

/-- The positive right curl of a strand is sent to the twist. -/
theorem valuation_map_curlR_true (hθ : TensorCat.IsRibbon θ) (s : Bool) :
    (valuation θ X).functor.map (Diag.curlR true s) = θ.hom.app (valuationObj X s) ▷ 𝟙_ C := by
  cases s
  · exact valuation_map_curlR_true_false X hθ
  · exact valuation_map_curlR_true_true X

/-- The negative right curl of a strand is sent to the inverse twist. -/
theorem valuation_map_curlR_false (hθ : TensorCat.IsRibbon θ) (s : Bool) :
    (valuation θ X).functor.map (Diag.curlR false s) = θ.inv.app (valuationObj X s) ▷ 𝟙_ C := by
  cases s
  · exact valuation_map_curlR_false_false X hθ
  · exact valuation_map_curlR_false_true X hθ

/-- The positive left curl of a strand is sent to the twist. -/
theorem valuation_map_curlL_true (hθ : TensorCat.IsRibbon θ) (s : Bool) :
    (valuation θ X).functor.map (Diag.curlL true s) = θ.hom.app (valuationObj X s) ▷ 𝟙_ C := by
  cases s
  · exact valuation_map_curlL_true_false X hθ
  · exact valuation_map_curlL_true_true X hθ

/-- The negative left curl of a strand is sent to the inverse twist. -/
theorem valuation_map_curlL_false (hθ : TensorCat.IsRibbon θ) (s : Bool) :
    (valuation θ X).functor.map (Diag.curlL false s) = θ.inv.app (valuationObj X s) ▷ 𝟙_ C := by
  cases s
  · exact valuation_map_curlL_false_false X hθ
  · exact valuation_map_curlL_false_true X

/-- The evaluation functor of the valuation respects the relations of the ribbon category. -/
theorem valuation_respects (hθ : TensorCat.IsRibbon θ) ⦃A B : Diag⦄ (f g : A ⟶ B)
    (h : Rel f g) : (valuation θ X).functor.map f = (valuation θ X).functor.map g := by
  cases h with
  | inv p s t =>
    rw [Functor.map_comp, CategoryTheory.Functor.map_id]
    cases p
    · have key : (valuationObj X s ◁ (ρ_ (valuationObj X t)).hom ≫
          (β_ (valuationObj X t) (valuationObj X s)).inv ≫
          valuationObj X t ◁ (ρ_ (valuationObj X s)).inv) ≫
          (valuationObj X t ◁ (ρ_ (valuationObj X s)).hom ≫
          (β_ (valuationObj X t) (valuationObj X s)).hom ≫
          valuationObj X s ◁ (ρ_ (valuationObj X t)).inv) =
          𝟙 (valuationObj X s ⊗ (valuationObj X t ⊗ 𝟙_ C)) := by
        simp
      exact (congrArg₂ (· ≫ ·) (valuation_map_cross_false θ X s t)
        (valuation_map_cross_true θ X t s)).trans key
    · have key : (valuationObj X s ◁ (ρ_ (valuationObj X t)).hom ≫
          (β_ (valuationObj X s) (valuationObj X t)).hom ≫
          valuationObj X t ◁ (ρ_ (valuationObj X s)).inv) ≫
          (valuationObj X t ◁ (ρ_ (valuationObj X s)).hom ≫
          (β_ (valuationObj X s) (valuationObj X t)).inv ≫
          valuationObj X s ◁ (ρ_ (valuationObj X t)).inv) =
          𝟙 (valuationObj X s ⊗ (valuationObj X t ⊗ 𝟙_ C)) := by
        simp
      exact (congrArg₂ (· ≫ ·) (valuation_map_cross_true θ X s t)
        (valuation_map_cross_false θ X t s)).trans key
  | yangBaxter s t u =>
    simp only [Functor.map_comp, Functor.Monoidal.map_whiskerLeft,
      Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_associator,
      Functor.Monoidal.map_associator_inv, valuation_map_cross_true]
    simp only [Valuation.functor_μ, Valuation.functor_δ]
    dsimp only [Valuation.functor_obj, Diag.pt, Obj.as_mk, tensor_as, unit_as, List.cons_append,
      List.nil_append, listObj, appIso_cons_hom, appIso_nil_hom, appIso_cons_inv, appIso_nil_inv,
      valuation_obj]
    calc
      _ = 𝟙 _ ⊗≫ ((α_ (valuationObj X s) (valuationObj X t) (valuationObj X u)).inv ≫
            (β_ (valuationObj X s) (valuationObj X t)).hom ▷ valuationObj X u ≫
            (α_ (valuationObj X t) (valuationObj X s) (valuationObj X u)).hom ≫
            valuationObj X t ◁ (β_ (valuationObj X s) (valuationObj X u)).hom ≫
            (α_ (valuationObj X t) (valuationObj X u) (valuationObj X s)).inv ≫
            (β_ (valuationObj X t) (valuationObj X u)).hom ▷ valuationObj X s ≫
            (α_ (valuationObj X u) (valuationObj X t) (valuationObj X s)).hom) ▷ 𝟙_ C ⊗≫ 𝟙 _ := by
        monoidal
      _ = 𝟙 _ ⊗≫ (valuationObj X s ◁ (β_ (valuationObj X t) (valuationObj X u)).hom ≫
            (α_ (valuationObj X s) (valuationObj X u) (valuationObj X t)).inv ≫
            (β_ (valuationObj X s) (valuationObj X u)).hom ▷ valuationObj X t ≫
            (α_ (valuationObj X u) (valuationObj X s) (valuationObj X t)).hom ≫
            valuationObj X u ◁ (β_ (valuationObj X s) (valuationObj X t)).hom) ▷ 𝟙_ C ⊗≫ 𝟙 _ := by
        rw [yang_baxter]
      _ = _ := by
        monoidal
  | cupRight s t =>
    simp only [Functor.map_comp, Functor.Monoidal.map_whiskerLeft,
      Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_associator,
      Functor.Monoidal.map_associator_inv, Functor.Monoidal.map_rightUnitor,
      Functor.Monoidal.map_leftUnitor_inv, valuation_map_cross_true, valuation_map_cup]
    simp only [Valuation.functor_μ, Valuation.functor_δ,
      Valuation.functor_ε, Valuation.functor_η]
    dsimp only [Valuation.functor_obj, Diag.pt, Obj.as_mk, tensor_as, unit_as, List.cons_append,
      List.nil_append, listObj, appIso_cons_hom, appIso_nil_hom, appIso_cons_inv, appIso_nil_inv,
      valuation_obj]
    calc
      _ = 𝟙 _ ⊗≫ (valuationObj X t ◁
            @ExactPairing.coevaluation C _ _ (valuationObj X s) (valuationObj X (!s))
            ((valuation θ X).pairing s) ≫
            (α_ (valuationObj X t) (valuationObj X s) (valuationObj X (!s))).inv ≫
            (β_ (valuationObj X t) (valuationObj X s)).hom ▷ valuationObj X (!s) ≫
            (α_ (valuationObj X s) (valuationObj X t) (valuationObj X (!s))).hom ≫
            valuationObj X s ◁ (β_ (valuationObj X t) (valuationObj X (!s))).hom) ▷ 𝟙_ C ⊗≫
            𝟙 _ := by
        monoidal
      _ = 𝟙 _ ⊗≫ ((ρ_ (valuationObj X t)).hom ≫ (λ_ (valuationObj X t)).inv ≫
            @ExactPairing.coevaluation C _ _ (valuationObj X s) (valuationObj X (!s))
            ((valuation θ X).pairing s) ▷ valuationObj X t ≫
            (α_ (valuationObj X s) (valuationObj X (!s)) (valuationObj X t)).hom) ▷ 𝟙_ C ⊗≫
            𝟙 _ := by
        rw [Pivotal.whiskerLeft_comp_braiding_tensor]
      _ = _ := by
        monoidal
  | cupLeft s t =>
    simp only [Functor.map_comp, Functor.Monoidal.map_whiskerLeft,
      Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_associator,
      Functor.Monoidal.map_associator_inv, Functor.Monoidal.map_leftUnitor,
      Functor.Monoidal.map_rightUnitor_inv, valuation_map_cross_true, valuation_map_cup]
    simp only [Valuation.functor_μ, Valuation.functor_δ,
      Valuation.functor_ε, Valuation.functor_η]
    dsimp only [Valuation.functor_obj, Diag.pt, Obj.as_mk, tensor_as, unit_as, List.cons_append,
      List.nil_append, listObj, appIso_cons_hom, appIso_nil_hom, appIso_cons_inv, appIso_nil_inv,
      valuation_obj]
    calc
      _ = 𝟙 _ ⊗≫ (@ExactPairing.coevaluation C _ _ (valuationObj X s) (valuationObj X (!s))
            ((valuation θ X).pairing s) ▷ valuationObj X t ≫
            (α_ (valuationObj X s) (valuationObj X (!s)) (valuationObj X t)).hom ≫
            valuationObj X s ◁ (β_ (valuationObj X (!s)) (valuationObj X t)).hom ≫
            (α_ (valuationObj X s) (valuationObj X t) (valuationObj X (!s))).inv ≫
            (β_ (valuationObj X s) (valuationObj X t)).hom ▷ valuationObj X (!s)) ▷ 𝟙_ C ⊗≫
            𝟙 _ := by
        monoidal
      _ = 𝟙 _ ⊗≫ ((λ_ (valuationObj X t)).hom ≫ (ρ_ (valuationObj X t)).inv ≫
            valuationObj X t ◁
              @ExactPairing.coevaluation C _ _ (valuationObj X s) (valuationObj X (!s))
            ((valuation θ X).pairing s) ≫
            (α_ (valuationObj X t) (valuationObj X s) (valuationObj X (!s))).inv) ▷ 𝟙_ C ⊗≫
            𝟙 _ := by
        rw [Pivotal.whiskerRight_comp_braiding_tensor]
      _ = _ := by
        monoidal
  | capRight s t =>
    simp only [Functor.map_comp, Functor.Monoidal.map_whiskerLeft,
      Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_associator,
      Functor.Monoidal.map_associator_inv, Functor.Monoidal.map_rightUnitor,
      Functor.Monoidal.map_leftUnitor_inv, valuation_map_cross_true, valuation_map_cap]
    simp only [Valuation.functor_μ, Valuation.functor_δ,
      Valuation.functor_ε, Valuation.functor_η]
    dsimp only [Valuation.functor_obj, Diag.pt, Obj.as_mk, tensor_as, unit_as, List.cons_append,
      List.nil_append, listObj, appIso_cons_hom, appIso_nil_hom, appIso_cons_inv, appIso_nil_inv,
      valuation_obj]
    calc
      _ = 𝟙 _ ⊗≫ ((β_ (valuationObj X t) (valuationObj X (!s))).hom ▷ valuationObj X s ≫
            (α_ (valuationObj X (!s)) (valuationObj X t) (valuationObj X s)).hom ≫
            valuationObj X (!s) ◁ (β_ (valuationObj X t) (valuationObj X s)).hom ≫
            (α_ (valuationObj X (!s)) (valuationObj X s) (valuationObj X t)).inv ≫
            @ExactPairing.evaluation C _ _ (valuationObj X s) (valuationObj X (!s))
            ((valuation θ X).pairing s) ▷ valuationObj X t) ▷ 𝟙_ C ⊗≫ 𝟙 _ := by
        monoidal
      _ = 𝟙 _ ⊗≫ ((α_ (valuationObj X t) (valuationObj X (!s)) (valuationObj X s)).hom ≫
            valuationObj X t ◁
              @ExactPairing.evaluation C _ _ (valuationObj X s) (valuationObj X (!s))
            ((valuation θ X).pairing s) ≫
            (ρ_ (valuationObj X t)).hom ≫ (λ_ (valuationObj X t)).inv) ▷ 𝟙_ C ⊗≫ 𝟙 _ := by
        rw [Pivotal.braiding_tensor_comp_whiskerRight]
      _ = _ := by
        monoidal
  | capLeft s t =>
    simp only [Functor.map_comp, Functor.Monoidal.map_whiskerLeft,
      Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_associator,
      Functor.Monoidal.map_associator_inv, Functor.Monoidal.map_leftUnitor,
      Functor.Monoidal.map_rightUnitor_inv, valuation_map_cross_true, valuation_map_cap]
    simp only [Valuation.functor_μ, Valuation.functor_δ,
      Valuation.functor_ε, Valuation.functor_η]
    dsimp only [Valuation.functor_obj, Diag.pt, Obj.as_mk, tensor_as, unit_as, List.cons_append,
      List.nil_append, listObj, appIso_cons_hom, appIso_nil_hom, appIso_cons_inv, appIso_nil_inv,
      valuation_obj]
    calc
      _ = 𝟙 _ ⊗≫ (valuationObj X (!s) ◁ (β_ (valuationObj X s) (valuationObj X t)).hom ≫
            (α_ (valuationObj X (!s)) (valuationObj X t) (valuationObj X s)).inv ≫
            (β_ (valuationObj X (!s)) (valuationObj X t)).hom ▷ valuationObj X s ≫
            (α_ (valuationObj X t) (valuationObj X (!s)) (valuationObj X s)).hom ≫
            valuationObj X t ◁
              @ExactPairing.evaluation C _ _ (valuationObj X s) (valuationObj X (!s))
            ((valuation θ X).pairing s)) ▷ 𝟙_ C ⊗≫ 𝟙 _ := by
        monoidal
      _ = 𝟙 _ ⊗≫ ((α_ (valuationObj X (!s)) (valuationObj X s) (valuationObj X t)).inv ≫
            @ExactPairing.evaluation C _ _ (valuationObj X s) (valuationObj X (!s))
            ((valuation θ X).pairing s) ▷ valuationObj X t ≫
            (λ_ (valuationObj X t)).hom ≫ (ρ_ (valuationObj X t)).inv) ▷ 𝟙_ C ⊗≫ 𝟙 _ := by
        rw [Pivotal.braiding_tensor_comp_whiskerLeft]
      _ = _ := by
        monoidal
  | curlL_pos s => rw [valuation_map_curlL_true X hθ, valuation_map_curlR_true X hθ]
  | curlL_neg s => rw [valuation_map_curlL_false X hθ, valuation_map_curlR_false X hθ]
  | curlR_pos_neg s =>
    have key : θ.hom.app (valuationObj X s) ▷ 𝟙_ C ≫ θ.inv.app (valuationObj X s) ▷ 𝟙_ C =
        𝟙 (valuationObj X s ⊗ 𝟙_ C) := by
      rw [← comp_whiskerRight, Iso.hom_inv_id_app]
      exact id_whiskerRight _ _
    rw [Functor.map_comp, CategoryTheory.Functor.map_id]
    exact (congrArg₂ (· ≫ ·) (valuation_map_curlR_true X hθ s)
      (valuation_map_curlR_false X hθ s)).trans key
  | curlR_neg_pos s =>
    have key : θ.inv.app (valuationObj X s) ▷ 𝟙_ C ≫ θ.hom.app (valuationObj X s) ▷ 𝟙_ C =
        𝟙 (valuationObj X s ⊗ 𝟙_ C) := by
      rw [← comp_whiskerRight, Iso.inv_hom_id_app]
      exact id_whiskerRight _ _
    rw [Functor.map_comp, CategoryTheory.Functor.map_id]
    exact (congrArg₂ (· ≫ ·) (valuation_map_curlR_false X hθ s)
      (valuation_map_curlR_true X hθ s)).trans key

omit [BraidedCategory C] [RightRigidCategory C] in
/-- The component of a natural endomorphism of the identity functor at `A ⊗ 𝟙` is its component
at `A`, whiskered with the unit object. -/
theorem app_tensorUnit_eq_whiskerRight (τ : 𝟭 C ⟶ 𝟭 C) (A : C) :
    τ.app (A ⊗ 𝟙_ C) = τ.app A ▷ 𝟙_ C := by
  rw [← cancel_mono (ρ_ A).hom, rightUnitor_naturality]
  exact (τ.naturality (ρ_ A).hom).symm

/-- The positive right curl of a strand is sent to the component of the twist at the image of
the strand. -/
theorem valuation_map_curlR_eq_twist (hθ : TensorCat.IsRibbon θ) (s : Bool) :
    (valuation θ X).functor.map (Diag.curlR true s) =
      θ.hom.app ((valuation θ X).functor.obj (Diag.pt s)) :=
  (valuation_map_curlR_true X hθ s).trans
    (app_tensorUnit_eq_whiskerRight θ.hom (valuationObj X s)).symm

end TangleB.RibbonCat
