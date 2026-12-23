import Canon.Other.Proofs.Category.Center.Dual
import Canon.Other.Proofs.Category.FSIndicator.Generalized
import Canon.Other.Proofs.Lemmas.Category.PartialTrace
import Canon.Other.Proofs.Lemmas.Category.Center.Rotation
import Canon.Other.Proofs.Lemmas.Category.Pivotal
import Canon.Other.Proofs.Lemmas.Category.Strand

/-!
# The algebra of the rotations behind the generalized indicators

For `X` in the Drinfeld centre and `V` in `C`, a rotation of a morphism `X.1 ⟶ V ⊗ W` bends the
leading `V` around `X`. The two directions are inverse to each other on positive tensor powers;
`l` steps slide a strand `V^⊗l` around `X`, and as many steps as factors are the loop of `X` in its
own half-braiding.
-/

open CategoryTheory MonoidalCategory ExactPairing

namespace Canon

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategory C]

-- the dual of the unit is the chosen one, not the unit itself
attribute [local instance 10000] unitChosenDual

/-- The zigzag of the pivotal pairs at the object. -/
lemma pivotal_zigzag (W : C) :
    𝟙 W ⊗≫ W ◁ pivotalCoevaluation W ⊗≫ pivotalEvaluation W ▷ W ⊗≫ 𝟙 W = 𝟙 W := by
  calc
    _ = 𝟙 _ ⊗≫ W ◁ η_ Wᘁ (Wᘁ)ᘁ ⊗≫ (W ◁ (Wᘁ ◁ (PivotalCategory.pivotalIso W).inv) ≫
          (PivotalCategory.pivotalIso W).hom ▷ (Wᘁ ⊗ W)) ⊗≫ ε_ Wᘁ (Wᘁ)ᘁ ▷ W ⊗≫ 𝟙 _ := by
      rw [pivotalCoevaluation, pivotalEvaluation]; monoidal
    _ = 𝟙 _ ⊗≫ (PivotalCategory.pivotalIso W).hom ▷ 𝟙_ C ⊗≫
          ((Wᘁ)ᘁ ◁ η_ Wᘁ (Wᘁ)ᘁ ⊗≫ ε_ Wᘁ (Wᘁ)ᘁ ▷ (Wᘁ)ᘁ) ⊗≫
            (PivotalCategory.pivotalIso W).inv ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
      calc
        _ = 𝟙 _ ⊗≫ (W ◁ η_ Wᘁ (Wᘁ)ᘁ ≫ (PivotalCategory.pivotalIso W).hom ▷ (Wᘁ ⊗ (Wᘁ)ᘁ)) ⊗≫
            (((Wᘁ)ᘁ ⊗ Wᘁ) ◁ (PivotalCategory.pivotalIso W).inv ≫ ε_ Wᘁ (Wᘁ)ᘁ ▷ W) ⊗≫ 𝟙 _ := by
          monoidal
        _ = _ := by rw [whisker_exchange, whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ ((PivotalCategory.pivotalIso W).hom ≫ (PivotalCategory.pivotalIso W).inv) ⊗≫
          𝟙 _ := by
      rw [coevaluation_evaluation'']; monoidal
    _ = _ := by rw [Iso.hom_inv_id]; monoidal

/-- The zigzag of the pivotal pairs at the dual. -/
lemma pivotal_zigzag_dual (W : C) :
    𝟙 (Wᘁ : C) ⊗≫ pivotalCoevaluation W ▷ Wᘁ ⊗≫ Wᘁ ◁ pivotalEvaluation W ⊗≫ 𝟙 (Wᘁ : C) =
      𝟙 (Wᘁ : C) := by
  calc
    _ = 𝟙 _ ⊗≫ η_ Wᘁ (Wᘁ)ᘁ ▷ Wᘁ ⊗≫ Wᘁ ◁ ((PivotalCategory.pivotalIso W).inv ≫
          (PivotalCategory.pivotalIso W).hom) ▷ Wᘁ ⊗≫ Wᘁ ◁ ε_ Wᘁ (Wᘁ)ᘁ ⊗≫ 𝟙 _ := by
      rw [pivotalCoevaluation, pivotalEvaluation]; monoidal
    _ = 𝟙 _ ⊗≫ (η_ Wᘁ (Wᘁ)ᘁ ▷ Wᘁ ⊗≫ Wᘁ ◁ ε_ Wᘁ (Wᘁ)ᘁ) ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id]; monoidal
    _ = _ := by rw [evaluation_coevaluation'']; monoidal

/-- The loop of the unit closed up by the pivotal coevaluation is trivial. -/
lemma pivotalLoop_unit :
    pivotalCoevaluation (𝟙_ C) ≫ ε_ (𝟙_ C) (𝟙_ C)ᘁ = 𝟙 (𝟙_ C) := by
  have h : (PivotalCategory.pivotalIso (𝟙_ C)).inv = (unitDoubleDualIso (C := C)).hom :=
    (Iso.inv_ext pivotalIso_unit)
  have hη : η_ (𝟙_ C) (𝟙_ C)ᘁ ≫ (𝟙_ C) ◁ (unitRightDualIso C).hom = (ρ_ (𝟙_ C)).inv := by
    have := @coevaluation_comp_rightAdjointMate C _ _ (𝟙_ C) (𝟙_ C)
      hasRightDualUnit (RightRigidCategory.rightDual _) (𝟙 _)
    simp only [id_whiskerRight, Category.comp_id] at this
    exact this
  simp only [pivotalCoevaluation, h, unitDoubleDualIso, rightDualMapIso, Iso.trans_hom,
    Iso.symm_hom, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [reassoc_of% (coevaluation_comp_rightAdjointMate (unitRightDualIso C).inv), evaluation_unit,
    ← whisker_exchange_assoc, reassoc_of% hη, ← comp_whiskerRight_assoc, Iso.inv_hom_id,
    id_whiskerRight, Category.id_comp, Iso.inv_hom_id]

namespace FSRotation

variable {X : C} (b : HalfBraiding X)

omit [RightRigidCategory C] [PivotalCategory C] in
/-- The half-braiding of the unit object is the unitors. -/
lemma inv_unit : (b.β (𝟙_ C)).inv = (λ_ X).hom ≫ (ρ_ X).inv := by
  rw [← cancel_epi (b.β (𝟙_ C)).hom, Iso.hom_inv_id, DrinfeldCenter.halfBraiding_unit b]
  simp

omit [RightRigidCategory C] [PivotalCategory C] in
/-- The inverse half-braiding is natural. -/
lemma inv_naturality {U U' : C} (f : U ⟶ U') :
    f ▷ X ≫ (b.β U').inv = (b.β U).inv ≫ X ◁ f := by
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
  exact (b.naturality f).symm

omit [RightRigidCategory C] [PivotalCategory C] in
/-- The inverse half-braiding at a tensor product crosses one factor after the other. -/
lemma inv_tensor (U U' : C) :
    (b.β (U ⊗ U')).inv = 𝟙 _ ⊗≫ U ◁ (b.β U').inv ⊗≫ (b.β U).inv ▷ U' ⊗≫ 𝟙 _ := by
  rw [← cancel_epi (b.β (U ⊗ U')).hom, Iso.hom_inv_id, b.monoidal]
  symm
  calc
    _ = 𝟙 _ ⊗≫ (b.β U).hom ▷ U' ⊗≫ U ◁ ((b.β U').hom ≫ (b.β U').inv) ⊗≫
        (b.β U).inv ▷ U' ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ ((b.β U).hom ≫ (b.β U).inv) ▷ U' ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id]; monoidal
    _ = _ := by rw [Iso.hom_inv_id]; monoidal

/-- A strand `U` slid around `X`: it is created on the left, passes behind `X` and is closed up
through `φ`. -/
def slide (U : C) {W W' : C} (φ : W ⊗ U ⟶ U ⊗ W') (f : X ⟶ W) : X ⟶ W' :=
  leftPartialTrace U ((b.β U).inv ≫ f ▷ U ≫ φ)

/-- The loop of `X` through its inverse half-braiding: the inverse twist of `X` in the centre. -/
def selfLoop : X ⟶ X :=
  leftPartialTrace X (b.β X).inv

/-- Sliding two strands one after the other is sliding their tensor product. -/
lemma slide_slide {V U W W' W'' : C} (ψ : W ⊗ V ⟶ V ⊗ W') (φ : W' ⊗ U ⟶ U ⊗ W'')
    (f : X ⟶ W) :
    slide b U φ (slide b V ψ f) = slide b (V ⊗ U)
      ((α_ W V U).inv ≫ ψ ▷ U ≫ (α_ V W' U).hom ≫ V ◁ φ ≫ (α_ V U W'').inv) f := by
  rw [slide, slide, slide, leftPartialTrace_tensor, ← leftPartialTrace_whiskerRight,
    ← leftPartialTrace_naturality]
  refine congrArg (fun t => leftPartialTrace U (leftPartialTrace V t)) ?_
  rw [inv_tensor]
  monoidal

/-- Sliding the empty strand does nothing. -/
lemma slide_unit {W : C} (f : X ⟶ W) :
    slide b (𝟙_ C) ((ρ_ W).hom ≫ (λ_ W).inv) f = f := by
  rw [slide, inv_unit]
  calc
    _ = 𝟙 _ ⊗≫ (pivotalCoevaluation (𝟙_ C) ≫ ε_ (𝟙_ C) ((𝟙_ C)ᘁ : C)) ▷ X ⊗≫ f := by
      rw [leftPartialTrace_eq]
      calc
        _ = 𝟙 _ ⊗≫ pivotalCoevaluation (𝟙_ C) ▷ X ⊗≫
            ((((𝟙_ C)ᘁ : C) ⊗ 𝟙_ C) ◁ f ≫ ε_ (𝟙_ C) (𝟙_ C)ᘁ ▷ W) ⊗≫ 𝟙 _ := by monoidal
        _ = _ := by rw [whisker_exchange]; monoidal
    _ = _ := by rw [pivotalLoop_unit]; monoidal

/-- Sliding the target of `f` around `X`, closed up directly, is the loop of `X` followed by
`f`. -/
lemma slide_self {W : C} (f : X ⟶ W) : slide b W (𝟙 (W ⊗ W)) f = selfLoop b ≫ f := by
  rw [slide, Category.comp_id, leftPartialTrace_slide, inv_naturality, selfLoop]
  have h := leftPartialTrace_naturality (W := X) (𝟙 X) (b.β X).inv f
  simpa using h

/-- Bending the leading factor `V` of a morphism out of `X` around `X` to the last place. -/
def bend {V W : C} (f : X ⟶ V ⊗ W) : X ⟶ W ⊗ V :=
  𝟙 _ ⊗≫ X ◁ pivotalCoevaluation V ⊗≫ ((b.β (Vᘁ : C)).hom ⊗≫ (Vᘁ : C) ◁ f ⊗≫
    ε_ V Vᘁ ▷ W ⊗≫ 𝟙 W) ▷ V

/-- Bending the last factor `V` of a morphism out of `X` around `X` to the first place. -/
def unbend {V W : C} (h : X ⟶ W ⊗ V) : X ⟶ V ⊗ W :=
  𝟙 _ ⊗≫ η_ V Vᘁ ▷ X ⊗≫ V ◁ ((b.β (Vᘁ : C)).inv ⊗≫ h ▷ (Vᘁ : C) ⊗≫
    W ◁ pivotalEvaluation V ⊗≫ 𝟙 W)

/-- A strand slid around `X` through an associator bends the leading factor. -/
lemma slide_associator {V W : C} (f : X ⟶ V ⊗ W) :
    slide b V (α_ V W V).hom f = bend b f := by
  have h : X ◁ pivotalCoevaluation V ≫ (b.β ((Vᘁ : C) ⊗ V)).hom =
      (b.β (𝟙_ C)).hom ≫ pivotalCoevaluation V ▷ X := b.naturality _
  rw [slide, leftPartialTrace_eq]
  calc
    _ = 𝟙 _ ⊗≫ ((b.β (𝟙_ C)).hom ≫ pivotalCoevaluation V ▷ X) ⊗≫
        (Vᘁ : C) ◁ (b.β V).inv ⊗≫ (Vᘁ : C) ◁ f ▷ V ⊗≫ ε_ V Vᘁ ▷ (W ⊗ V) ⊗≫ 𝟙 _ := by
      rw [DrinfeldCenter.halfBraiding_unit]; monoidal
    _ = 𝟙 _ ⊗≫ X ◁ pivotalCoevaluation V ⊗≫ (b.β (Vᘁ : C)).hom ▷ V ⊗≫
        (Vᘁ : C) ◁ ((b.β V).hom ≫ (b.β V).inv) ⊗≫
          (Vᘁ : C) ◁ f ▷ V ⊗≫ ε_ V Vᘁ ▷ (W ⊗ V) ⊗≫ 𝟙 _ := by
      rw [← h, b.monoidal]; monoidal
    _ = _ := by rw [Iso.hom_inv_id, bend]; monoidal

/-- The closure on the right through an inverse associator unbends the last factor. -/
lemma rightPartialTrace_associator_inv {V W : C} (h : X ⟶ W ⊗ V) :
    rightPartialTrace V ((b.β V).hom ≫ V ◁ h ≫ (α_ V W V).inv) = unbend b h := by
  have n : X ◁ η_ V Vᘁ ≫ (b.β (V ⊗ (Vᘁ : C))).hom =
      (b.β (𝟙_ C)).hom ≫ η_ V Vᘁ ▷ X := b.naturality _
  rw [rightPartialTrace_eq]
  calc
    _ = 𝟙 _ ⊗≫ X ◁ η_ V Vᘁ ⊗≫ (b.β V).hom ▷ (Vᘁ : C) ⊗≫
        V ◁ ((b.β (Vᘁ : C)).hom ≫ (b.β (Vᘁ : C)).inv) ⊗≫
          V ◁ h ▷ (Vᘁ : C) ⊗≫ (V ⊗ W) ◁ pivotalEvaluation V ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id]; monoidal
    _ = 𝟙 _ ⊗≫ (X ◁ η_ V Vᘁ ≫ (b.β (V ⊗ (Vᘁ : C))).hom) ⊗≫
        V ◁ (b.β (Vᘁ : C)).inv ⊗≫ V ◁ h ▷ (Vᘁ : C) ⊗≫
          (V ⊗ W) ◁ pivotalEvaluation V ⊗≫ 𝟙 _ := by
      rw [b.monoidal]; monoidal
    _ = _ := by rw [n, DrinfeldCenter.halfBraiding_unit, unbend]; monoidal

/-- Closing the new last factor of a bent morphism gives back the crossing and the evaluation. -/
lemma bend_evaluation {V W : C} (f : X ⟶ V ⊗ W) :
    bend b f ▷ (Vᘁ : C) ⊗≫ W ◁ pivotalEvaluation V ⊗≫ 𝟙 W =
      (b.β (Vᘁ : C)).hom ⊗≫ (Vᘁ : C) ◁ f ⊗≫ ε_ V Vᘁ ▷ W ⊗≫ 𝟙 W := by
  let g : X ⊗ (Vᘁ : C) ⟶ W :=
    (b.β (Vᘁ : C)).hom ⊗≫ (Vᘁ : C) ◁ f ⊗≫ ε_ V Vᘁ ▷ W ⊗≫ 𝟙 W
  calc
    _ = 𝟙 _ ⊗≫ X ◁ pivotalCoevaluation V ▷ (Vᘁ : C) ⊗≫
        (g ▷ (V ⊗ (Vᘁ : C)) ≫ W ◁ pivotalEvaluation V) ⊗≫ 𝟙 _ := by
      simp only [bend, g]; monoidal
    _ = 𝟙 _ ⊗≫ X ◁ (𝟙 (Vᘁ : C) ⊗≫ pivotalCoevaluation V ▷ Vᘁ ⊗≫
        Vᘁ ◁ pivotalEvaluation V ⊗≫ 𝟙 (Vᘁ : C)) ⊗≫ g ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [pivotal_zigzag_dual]; simp only [g]; monoidal

/-- Closing the new first factor of an unbent morphism gives back the crossing and the
evaluation. -/
lemma unbend_evaluation {V W : C} (h : X ⟶ W ⊗ V) :
    (Vᘁ : C) ◁ unbend b h ⊗≫ ε_ V Vᘁ ▷ W ⊗≫ 𝟙 W =
      (b.β (Vᘁ : C)).inv ⊗≫ h ▷ (Vᘁ : C) ⊗≫ W ◁ pivotalEvaluation V ⊗≫ 𝟙 W := by
  let g : (Vᘁ : C) ⊗ X ⟶ W :=
    (b.β (Vᘁ : C)).inv ⊗≫ h ▷ (Vᘁ : C) ⊗≫ W ◁ pivotalEvaluation V ⊗≫ 𝟙 W
  calc
    _ = 𝟙 _ ⊗≫ (Vᘁ : C) ◁ η_ V Vᘁ ▷ X ⊗≫
        (((Vᘁ : C) ⊗ V) ◁ g ≫ ε_ V Vᘁ ▷ W) ⊗≫ 𝟙 _ := by
      simp only [unbend, g]; monoidal
    _ = 𝟙 _ ⊗≫ ((Vᘁ : C) ◁ η_ V Vᘁ ⊗≫ ε_ V Vᘁ ▷ (Vᘁ : C)) ▷ X ⊗≫ g ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = _ := by rw [coevaluation_evaluation'']; simp only [g]; monoidal

/-- Unbending undoes bending. -/
lemma unbend_bend {V W : C} (f : X ⟶ V ⊗ W) : unbend b (bend b f) = f := by
  rw [unbend, bend_evaluation]
  calc
    _ = 𝟙 _ ⊗≫ η_ V Vᘁ ▷ X ⊗≫ V ◁ ((b.β (Vᘁ : C)).inv ≫ (b.β (Vᘁ : C)).hom) ⊗≫
        (V ⊗ (Vᘁ : C)) ◁ f ⊗≫ V ◁ ε_ V Vᘁ ▷ W ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (η_ V Vᘁ ▷ X ≫ (V ⊗ (Vᘁ : C)) ◁ f) ⊗≫ V ◁ ε_ V Vᘁ ▷ W ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id]; monoidal
    _ = f ⊗≫ (η_ V Vᘁ ▷ V ⊗≫ V ◁ ε_ V Vᘁ) ▷ W ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [evaluation_coevaluation'']; monoidal

/-- Bending undoes unbending. -/
lemma bend_unbend {V W : C} (h : X ⟶ W ⊗ V) : bend b (unbend b h) = h := by
  have e : (b.β (Vᘁ : C)).hom ⊗≫ (Vᘁ : C) ◁ unbend b h ⊗≫ ε_ V Vᘁ ▷ W ⊗≫ 𝟙 W =
      h ▷ (Vᘁ : C) ⊗≫ W ◁ pivotalEvaluation V ⊗≫ 𝟙 W := by
    calc
      _ = (b.β (Vᘁ : C)).hom ≫
          ((Vᘁ : C) ◁ unbend b h ⊗≫ ε_ V Vᘁ ▷ W ⊗≫ 𝟙 W) := by monoidal
      _ = ((b.β (Vᘁ : C)).hom ≫ (b.β (Vᘁ : C)).inv) ⊗≫
          h ▷ (Vᘁ : C) ⊗≫ W ◁ pivotalEvaluation V ⊗≫ 𝟙 W := by
        rw [unbend_evaluation]; monoidal
      _ = _ := by rw [Iso.hom_inv_id]; monoidal
  rw [bend, e]
  calc
    _ = 𝟙 _ ⊗≫ (X ◁ pivotalCoevaluation V ≫ h ▷ ((Vᘁ : C) ⊗ V)) ⊗≫
        W ◁ pivotalEvaluation V ▷ V ⊗≫ 𝟙 _ := by monoidal
    _ = h ⊗≫ W ◁ (𝟙 V ⊗≫ V ◁ pivotalCoevaluation V ⊗≫ pivotalEvaluation V ▷ V ⊗≫ 𝟙 V) := by
      rw [whisker_exchange]; monoidal
    _ = _ := by rw [pivotal_zigzag]; monoidal

/-- The rebracketing by which `l` steps act: `V^⊗n ⊗ V^⊗l ≅ V^⊗l ⊗ V^⊗n`, by associators and
unitors alone. -/
def shiftIso (V : C)
    (n : ℕ) : ∀ l : ℕ, tensorPow V n ⊗ tensorPow V l ≅ tensorPow V l ⊗ tensorPow V n
  | 0 => ρ_ _ ≪≫ (λ_ _).symm
  | l + 1 => (α_ _ _ _).symm ≪≫ whiskerRightIso (tensorPowSuccIso V n) (tensorPow V l) ≪≫
      α_ _ _ _ ≪≫ whiskerLeftIso V (shiftIso V n l) ≪≫ (α_ _ _ _).symm

/-- The rebracketing `V^⊗p ⊗ V^⊗q ≅ V^⊗c` for `p + q = c`. -/
def mergeIso (V : C) : ∀ (p q : ℕ) {c : ℕ}, p + q = c →
    (tensorPow V p ⊗ tensorPow V q ≅ tensorPow V c)
  | 0, q, c, h => λ_ _ ≪≫ eqToIso (congrArg (tensorPow V) (by omega))
  | p + 1, q, 0, h => absurd h (by omega)
  | p + 1, q, c + 1, h => α_ _ _ _ ≪≫ whiskerLeftIso V (mergeIso V p q (by omega))

omit [RightRigidCategory C] [PivotalCategory C] in
/-- Merging the empty power on the left is the unitor. -/
lemma mergeIso_zero_left (V : C) (q : ℕ) (h : 0 + q = q) :
    mergeIso V 0 q h = λ_ (tensorPow V q) := by
  ext; simp [mergeIso]

omit [RightRigidCategory C] [PivotalCategory C] in
/-- Merging a power with one more factor on the left is an associator and a merge. -/
lemma mergeIso_succ_left (V : C) (p q c : ℕ) (h : p + 1 + q = c + 1) :
    mergeIso V (p + 1) q h = α_ _ _ _ ≪≫ whiskerLeftIso V (mergeIso V p q (by omega)) := by
  rw [mergeIso]
  rfl

omit [RightRigidCategory C] [PivotalCategory C] in
/-- Rebracketing past one factor in front of a merge is a merge past one factor. -/
lemma succ_mergeIso (V : C) (p q : ℕ) {c : ℕ} (h : p + q = c) :
    (tensorPowSuccIso V p).inv ▷ tensorPow V q ≫ (α_ (tensorPow V p) V (tensorPow V q)).hom ≫
        (mergeIso V p (q + 1) (c := c + 1) (by omega)).hom =
      (mergeIso V (p + 1) q (c := c + 1) (by omega)).hom := by
  induction p generalizing c with
  | zero =>
    obtain rfl : c = q := by omega
    rw [mergeIso_succ_left, mergeIso_zero_left, mergeIso_zero_left]
    change ((ρ_ V).hom ≫ (λ_ V).inv) ▷ tensorPow V c ≫ (α_ (𝟙_ C) V (tensorPow V c)).hom ≫
      (λ_ (V ⊗ tensorPow V c)).hom =
        (α_ V (𝟙_ C) (tensorPow V c)).hom ≫ V ◁ (λ_ (tensorPow V c)).hom
    monoidal
  | succ p ih =>
    obtain ⟨c, rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
    rw [mergeIso_succ_left, mergeIso_succ_left V (p + 1)]
    change (V ◁ (tensorPowSuccIso V p).inv ≫ (α_ V (tensorPow V p) V).inv) ▷ tensorPow V q ≫
      (α_ (V ⊗ tensorPow V p) V (tensorPow V q)).hom ≫
        (α_ V (tensorPow V p) (V ⊗ tensorPow V q)).hom ≫
          V ◁ (mergeIso V p (q + 1) (c := c + 1) (by omega)).hom =
      (α_ V (V ⊗ tensorPow V p) (tensorPow V q)).hom ≫
        V ◁ (mergeIso V (p + 1) q (c := c + 1) (by omega)).hom
    rw [← ih (c := c) (by omega)]
    dsimp
    monoidal

omit [RightRigidCategory C] [PivotalCategory C] in
/-- Merging with the empty power is the unitor. -/
lemma mergeIso_zero_right (V : C) : ∀ (n : ℕ) (h : n + 0 = n),
    (mergeIso V n 0 h).hom = (ρ_ (tensorPow V n)).hom
  | 0, h => by rw [mergeIso_zero_left]; exact unitors_equal
  | n + 1, h => by
    rw [mergeIso_succ_left, Iso.trans_hom, whiskerLeftIso_hom, mergeIso_zero_right V n]
    dsimp
    monoidal

omit [RightRigidCategory C] [PivotalCategory C] in
/-- The shift is the comparison of the two merges. -/
lemma shiftIso_eq (V : C) (n : ℕ) :
    ∀ (l : ℕ) {c : ℕ} (h : n + l = c),
      (shiftIso V n l).hom = (mergeIso V n l h).hom ≫ (mergeIso V l n (by omega)).inv
  | 0, c, h => by
    obtain rfl : c = n := by omega
    rw [mergeIso_zero_right, mergeIso_zero_left]
    rfl
  | l + 1, c, h => by
    obtain ⟨c, rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
    have key : (α_ (tensorPow V n) V (tensorPow V l)).hom ≫
        (mergeIso V n (l + 1) (c := c + 1) (by omega)).hom =
        (tensorPowSuccIso V n).hom ▷ tensorPow V l ≫
          (mergeIso V (n + 1) l (c := c + 1) (by omega)).hom := by
      rw [← succ_mergeIso V n l (c := c) (by omega)]
      exact (hom_inv_whiskerRight_assoc _ _ _).symm
    refine (cancel_epi (α_ (tensorPow V n) V (tensorPow V l)).hom).1 ?_
    refine Eq.trans ?_ ((congrArg (· ≫ (mergeIso V (l + 1) n (c := c + 1) (by omega)).inv)
      key.symm).trans (Category.assoc _ _ _))
    rw [mergeIso_succ_left, mergeIso_succ_left]
    change (α_ (tensorPow V n) V (tensorPow V l)).hom ≫
        (α_ (tensorPow V n) V (tensorPow V l)).inv ≫
          (tensorPowSuccIso V n).hom ▷ tensorPow V l ≫
            (α_ V (tensorPow V n) (tensorPow V l)).hom ≫
              V ◁ (shiftIso V n l).hom ≫ (α_ V (tensorPow V l) (tensorPow V n)).inv =
      ((tensorPowSuccIso V n).hom ▷ tensorPow V l ≫
          (α_ V (tensorPow V n) (tensorPow V l)).hom ≫
            V ◁ (mergeIso V n l (c := c) (by omega)).hom) ≫
        V ◁ (mergeIso V l n (c := c) (by omega)).inv ≫ (α_ V (tensorPow V l) (tensorPow V n)).inv
    rw [shiftIso_eq V n l (c := c) (by omega)]
    dsimp
    monoidal

omit [RightRigidCategory C] [PivotalCategory C] in
/-- The shift by the whole length is the identity. -/
lemma shiftIso_self (V : C) (n : ℕ) : (shiftIso V n n).hom = 𝟙 _ := by
  rw [shiftIso_eq V n n rfl, Iso.hom_inv_id]

/-- A strand closed up on the right after passing `X`. -/
def slideBack (U : C) {W W' : C} (φ : U ⊗ W ⟶ W' ⊗ U) (f : X ⟶ W) : X ⟶ W' :=
  rightPartialTrace U ((b.β U).hom ≫ U ◁ f ≫ φ)

/-- Backward slides compose to a backward slide of the tensor product. -/
lemma slideBack_slideBack {U V W W' W'' : C} (ψ : V ⊗ W ⟶ W' ⊗ V) (φ : U ⊗ W' ⟶ W'' ⊗ U)
    (f : X ⟶ W) :
    slideBack b U φ (slideBack b V ψ f) = slideBack b (U ⊗ V)
      ((α_ U V W).hom ≫ U ◁ ψ ≫ (α_ U W' V).inv ≫ φ ▷ V ≫ (α_ W'' U V).hom) f := by
  rw [slideBack, slideBack, slideBack, rightPartialTrace_tensor,
    ← rightPartialTrace_whiskerLeft, ← rightPartialTrace_naturality]
  refine congrArg (fun t => rightPartialTrace U (rightPartialTrace V t)) ?_
  rw [b.monoidal]
  monoidal

/-- Closing the unit on the right is trivial. -/
lemma slideBack_unit {W : C} (f : X ⟶ W) :
    slideBack b (𝟙_ C) ((λ_ W).hom ≫ (ρ_ W).inv) f = f := by
  have hc : η_ (𝟙_ C) ((𝟙_ C)ᘁ : C) ≫
      pivotalEvaluation (𝟙_ C) = 𝟙 (𝟙_ C) :=
    catDim_unit
  rw [slideBack, DrinfeldCenter.halfBraiding_unit, rightPartialTrace_eq]
  calc
    _ = 𝟙 _ ⊗≫ X ◁ η_ (𝟙_ C) ((𝟙_ C)ᘁ : C) ⊗≫
        (f ▷ (𝟙_ C ⊗ ((𝟙_ C)ᘁ : C)) ≫ W ◁ pivotalEvaluation (𝟙_ C)) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ X ◁ (η_ (𝟙_ C) ((𝟙_ C)ᘁ : C) ≫ pivotalEvaluation (𝟙_ C)) ⊗≫ f ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [hc]; monoidal

end FSRotation

namespace FSRotation

variable (k : Type w) [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] (Y : DrinfeldCenter C)

/-- A forward step slides one strand. -/
lemma rotateForward_apply (V : C) (n : ℕ) (f : Y.1 ⟶ tensorPow V n) :
    rotateForward k Y V n f = slide Y.2 V (tensorPowSuccIso V n).hom f :=
  rfl

/-- A forward step on a positive power bends the first factor. -/
lemma rotateForward_succ_apply (V : C) (n : ℕ) (f : Y.1 ⟶ tensorPow V (n + 1)) :
    rotateForward k Y V (n + 1) f =
      bend Y.2 (V := V) (W := tensorPow V n) f ≫ (tensorPowSuccIso V n).hom := by
  rw [rotateForward_apply]
  refine Eq.trans ?_ (congrArg (· ≫ (tensorPowSuccIso V n).hom) (slide_associator Y.2 f))
  refine Eq.trans ?_ ((leftPartialTrace_naturality (W := V) (𝟙 Y.1) _
    (tensorPowSuccIso V n).hom).trans (Category.id_comp _))
  refine congrArg (leftPartialTrace V) ?_
  simp [tensorPowSuccIso]
  rfl

/-- A backward step on a positive power unbends the last factor. -/
lemma rotateBackward_succ_apply (V : C) (n : ℕ) (f : Y.1 ⟶ tensorPow V (n + 1)) :
    rotateBackward k Y V (n + 1) f =
      unbend Y.2 (V := V) (W := tensorPow V n) (f ≫ (tensorPowSuccIso V n).inv) := by
  refine Eq.trans ?_ (rightPartialTrace_associator_inv Y.2 _)
  change rightPartialTrace V ((Y.2.β V).hom ≫ V ◁ f ≫ (tensorPowSuccIso V (n + 1)).inv) = _
  refine congrArg (rightPartialTrace V) ?_
  dsimp [tensorPowSuccIso]
  erw [MonoidalCategory.whiskerLeft_comp_assoc]
  rfl

/-- A backward step undoes a forward one on a positive power. -/
theorem rotateBackward_mul_rotateForward (V : C) (n : ℕ) :
    rotateBackward k Y V (n + 1) * rotateForward k Y V (n + 1) = 1 :=
  LinearMap.ext fun f => by
    rw [Module.End.mul_apply, rotateBackward_succ_apply, rotateForward_succ_apply,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]
    exact unbend_bend Y.2 f

/-- A forward step undoes a backward one on a positive power. -/
theorem rotateForward_mul_rotateBackward (V : C) (n : ℕ) :
    rotateForward k Y V (n + 1) * rotateBackward k Y V (n + 1) = 1 :=
  LinearMap.ext fun f => by
    rw [Module.End.mul_apply, rotateBackward_succ_apply]
    refine (rotateForward_succ_apply k Y V n _).trans ?_
    erw [bend_unbend]
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rfl

/-- The forward step on a positive power as a unit of the endomorphism ring. -/
def rotationUnit (V : C) (n : ℕ) : (Module.End k (Y.1 ⟶ tensorPow V (n + 1)))ˣ :=
  ⟨rotateForward k Y V (n + 1), rotateBackward k Y V (n + 1),
    rotateForward_mul_rotateBackward k Y V n, rotateBackward_mul_rotateForward k Y V n⟩

/-- On a positive power, rotating by `l` steps is the `l`-th power of one step. -/
theorem rotationPow_eq_zpow (V : C) (n : ℕ) (l : ℤ) :
    rotationPow k Y V (n + 1) l = ((rotationUnit k Y V n ^ l : _ˣ) : Module.End k _) := by
  rcases l with j | j
  · simp only [rotationPow, Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val]
    rfl
  · simp only [rotationPow, zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val]
    rfl

/-- On a positive power the rotation is additive in the number of steps. -/
theorem rotationPow_add (V : C) (n : ℕ) (a b : ℤ) :
    rotationPow k Y V (n + 1) (a + b) =
      rotationPow k Y V (n + 1) a * rotationPow k Y V (n + 1) b := by
  rw [rotationPow_eq_zpow, rotationPow_eq_zpow, rotationPow_eq_zpow, zpow_add, Units.val_mul]

/-- `l` forward steps slide the strand `V^⊗l` around `X`. -/
theorem rotateForward_pow_apply (V : C) (n : ℕ) :
    ∀ (l : ℕ) (f : Y.1 ⟶ tensorPow V n),
      (rotateForward k Y V n ^ l) f = slide Y.2 (tensorPow V l) (shiftIso V n l).hom f
  | 0, f => (slide_unit Y.2 f).symm
  | l + 1, f => by
    rw [pow_succ, Module.End.mul_apply, rotateForward_pow_apply V n l]
    refine (slide_slide Y.2 (tensorPowSuccIso V n).hom (shiftIso V n l).hom f).trans ?_
    rfl

/-- `l` backward steps close the strand `V^⊗l` on the right. -/
theorem rotateBackward_pow_apply (V : C) (n : ℕ) :
    ∀ (l : ℕ) (f : Y.1 ⟶ tensorPow V n),
      (rotateBackward k Y V n ^ l) f = slideBack Y.2 (tensorPow V l) (shiftIso V n l).inv f
  | 0, f => (slideBack_unit Y.2 f).symm
  | l + 1, f => by
    rw [pow_succ', Module.End.mul_apply, rotateBackward_pow_apply V n l]
    refine (slideBack_slideBack Y.2 (shiftIso V n l).inv (tensorPowSuccIso V n).inv f).trans ?_
    refine congrArg (fun φ => slideBack Y.2 (tensorPow V (l + 1)) φ f) ?_
    simp [shiftIso]
    rfl

/-- `l` forward steps are the block rotation by `V^⊗l`. -/
theorem rotateForward_pow_eq_blockForward (V : C) (n l : ℕ) :
    rotateForward k Y V n ^ l = DrinfeldCenter.blockForward k Y (shiftIso V n l).hom :=
  LinearMap.ext fun f => rotateForward_pow_apply k Y V n l f

/-- `l` backward steps are the backward block rotation by `V^⊗l`. -/
theorem rotateBackward_pow_eq_blockBackward (V : C) (n l : ℕ) :
    rotateBackward k Y V n ^ l = DrinfeldCenter.blockBackward k Y (shiftIso V n l).inv :=
  LinearMap.ext fun f => rotateBackward_pow_apply k Y V n l f

/-- As many forward steps as factors are composition with the loop of `X`. -/
theorem rotateForward_pow_self_apply (V : C) (n : ℕ) (f : Y.1 ⟶ tensorPow V n) :
    (rotateForward k Y V n ^ n) f = selfLoop Y.2 ≫ f := by
  rw [rotateForward_pow_apply, shiftIso_self]
  exact slide_self Y.2 f

/-- If the loop of `X` has finite order, a forward step has finite order. -/
theorem rotateForward_pow_mul_eq_one (V : C) (n : ℕ) {N : ℕ}
    (h : (End.of (selfLoop Y.2) ^ N : End Y.1) = 1) :
    rotateForward k Y V n ^ (n * N) = 1 := by
  refine LinearMap.ext fun f => ?_
  have : ∀ j : ℕ, ((rotateForward k Y V n ^ n) ^ j) f =
      (End.of (selfLoop Y.2) ^ j : End Y.1) ≫ f := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', Module.End.mul_apply, ih, rotateForward_pow_self_apply, pow_succ,
        End.mul_def, Category.assoc]
  rw [pow_mul, this, h]
  exact Category.id_comp f

end FSRotation

end Canon
