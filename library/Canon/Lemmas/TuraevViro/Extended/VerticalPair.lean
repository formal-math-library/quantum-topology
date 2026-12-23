/-
Vectors with four legs and strands between loops.
-/
import Canon.Lemmas.StringNet.LoopSlide
import Canon.Lemmas.TensorCat.PivotalTrace

/-!
# Vectors with four legs and strands between loops

The vertex inside a vertical 2-cell of the cylinder over an extended surface has four legs: the
strand below, the strand above and the strands on the two sides, which belong to the loops around
the ends of the edge.  A vector at this vertex is the same as a morphism from the strand below,
between the two loops, to the strand above.  The vectors on the other side of the 2-cell are the
morphisms back, and the pairing of the two sides is the trace of the composite.

## Main definitions and results

* `TuraevViro.Cylinder.strandUp`, `TuraevViro.Cylinder.strandDown`: the morphisms of the vectors on
  the two sides of a vertical 2-cell.
* `TuraevViro.Cylinder.bijective_strandUp`, `TuraevViro.Cylinder.bijective_strandDown`: every
  morphism has exactly one vector.
* `TuraevViro.Cylinder.rightTrace_strandDown_comp_strandUp`: the trace of the composite.
* `TuraevViro.Cylinder.strandFlip_eq`: seen from the other side, the morphism back is the dual.
-/

universe v u

namespace TuraevViro.Cylinder

open CategoryTheory MonoidalCategory PivotalCategoryB StringNet

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A vector with four legs whose last two legs are bent down. -/
def acrossBack {X S Z T : C} (w : 𝟙_ C ⟶ X ⊗ (T ⊗ ((Zᘁ : C) ⊗ (Sᘁ : C)))) : S ⊗ Z ⟶ X ⊗ T :=
  𝟙 (S ⊗ Z) ⊗≫ w ▷ (S ⊗ Z) ⊗≫ (X ⊗ (T ⊗ (Zᘁ : C))) ◁ ε_ S (Sᘁ : C) ▷ Z ⊗≫
    (X ⊗ T) ◁ ε_ Z (Zᘁ : C) ⊗≫ 𝟙 (X ⊗ T)

/-- The strand between two loops that a vector on the other side of a vertical 2-cell gives, seen
from there. -/
def strandFlip {X S Z T : C} (w : 𝟙_ C ⟶ X ⊗ (T ⊗ ((Zᘁ : C) ⊗ (Sᘁ : C)))) :
    ((Tᘁ : C) ⊗ (Xᘁ : C)) ⊗ S ⟶ (Zᘁ : C) :=
  𝟙 (((Tᘁ : C) ⊗ (Xᘁ : C)) ⊗ S) ⊗≫ ((Tᘁ : C) ⊗ (Xᘁ : C)) ◁ w ▷ S ⊗≫
    (Tᘁ : C) ◁ ε_ X (Xᘁ : C) ▷ (T ⊗ ((Zᘁ : C) ⊗ ((Sᘁ : C) ⊗ S))) ⊗≫
    ε_ T (Tᘁ : C) ▷ ((Zᘁ : C) ⊗ ((Sᘁ : C) ⊗ S)) ⊗≫ (Zᘁ : C) ◁ ε_ S (Sᘁ : C) ⊗≫ 𝟙 (Zᘁ : C)

variable {X S Z T : C}

/-- The two legs bent up again. -/
theorem coevaluation_comp_acrossBack (w : 𝟙_ C ⟶ X ⊗ (T ⊗ ((Zᘁ : C) ⊗ (Sᘁ : C)))) :
    η_ S (Sᘁ : C) ⊗≫ S ◁ η_ Z (Zᘁ : C) ▷ (Sᘁ : C) ⊗≫ acrossBack w ▷ ((Zᘁ : C) ⊗ (Sᘁ : C)) ⊗≫
      𝟙 (X ⊗ (T ⊗ ((Zᘁ : C) ⊗ (Sᘁ : C)))) = w := by
  calc
    _ = 𝟙 (𝟙_ C) ⊗≫ (𝟙_ C ◁ (η_ S (Sᘁ : C) ⊗≫ S ◁ η_ Z (Zᘁ : C) ▷ (Sᘁ : C)) ≫
          w ▷ (S ⊗ ((Z ⊗ (Zᘁ : C)) ⊗ (Sᘁ : C)))) ⊗≫
        (X ⊗ (T ⊗ (Zᘁ : C))) ◁ ε_ S (Sᘁ : C) ▷ (Z ⊗ ((Zᘁ : C) ⊗ (Sᘁ : C))) ⊗≫
        (X ⊗ T) ◁ ε_ Z (Zᘁ : C) ▷ ((Zᘁ : C) ⊗ (Sᘁ : C)) ⊗≫
        𝟙 (X ⊗ (T ⊗ ((Zᘁ : C) ⊗ (Sᘁ : C)))) := by
      simp only [acrossBack]
      monoidal
    _ = w ⊗≫ (X ⊗ T ⊗ (Zᘁ : C)) ◁ (Sᘁ : C) ◁ η_ S (Sᘁ : C) ⊗≫
        (X ⊗ T ⊗ (Zᘁ : C)) ◁
          (((Sᘁ : C) ⊗ S) ◁ η_ Z (Zᘁ : C) ≫ ε_ S (Sᘁ : C) ▷ (Z ⊗ (Zᘁ : C))) ▷ (Sᘁ : C) ⊗≫
        (X ⊗ T) ◁ ε_ Z (Zᘁ : C) ▷ ((Zᘁ : C) ⊗ (Sᘁ : C)) ⊗≫
        𝟙 (X ⊗ (T ⊗ ((Zᘁ : C) ⊗ (Sᘁ : C)))) := by
      rw [whisker_exchange]
      monoidal
    _ = w ⊗≫ (X ⊗ T ⊗ (Zᘁ : C)) ◁ ((Sᘁ : C) ◁ η_ S (Sᘁ : C) ⊗≫ ε_ S (Sᘁ : C) ▷ (Sᘁ : C)) ⊗≫
        (X ⊗ T) ◁ ((Zᘁ : C) ◁ η_ Z (Zᘁ : C) ⊗≫ ε_ Z (Zᘁ : C) ▷ (Zᘁ : C)) ▷ (Sᘁ : C) ⊗≫
        𝟙 (X ⊗ (T ⊗ ((Zᘁ : C) ⊗ (Sᘁ : C)))) := by
      rw [whisker_exchange]
      monoidal
    _ = w := by
      rw [ExactPairing.coevaluation_evaluation'', ExactPairing.coevaluation_evaluation'']
      monoidal

variable [PivotalCategoryB C]

/-- A vector with four legs whose first and last legs are bent down. -/
def across (v : 𝟙_ C ⟶ (Xᘁ : C) ⊗ (S ⊗ (Z ⊗ (Tᘁ : C)))) : X ⊗ T ⟶ S ⊗ Z :=
  𝟙 (X ⊗ T) ⊗≫ X ◁ v ▷ T ⊗≫ pivotalEvaluation X ▷ (S ⊗ (Z ⊗ ((Tᘁ : C) ⊗ T))) ⊗≫
    (S ⊗ Z) ◁ ε_ T (Tᘁ : C) ⊗≫ 𝟙 (S ⊗ Z)

/-- The strand between two loops that a vector on one side of a vertical 2-cell gives. -/
def strandUp (v : 𝟙_ C ⟶ (Xᘁ : C) ⊗ (S ⊗ (Z ⊗ (Tᘁ : C)))) : ((Sᘁ : C) ⊗ X) ⊗ T ⟶ Z :=
  𝟙 (((Sᘁ : C) ⊗ X) ⊗ T) ⊗≫ (Sᘁ : C) ◁ across v ⊗≫ ε_ S (Sᘁ : C) ▷ Z ⊗≫ 𝟙 Z

/-- The strand back between two loops that a vector on the other side of a vertical 2-cell gives. -/
def strandDown (w : 𝟙_ C ⟶ X ⊗ (T ⊗ ((Zᘁ : C) ⊗ (Sᘁ : C)))) : Z ⟶ ((Sᘁ : C) ⊗ X) ⊗ T :=
  𝟙 Z ⊗≫ pivotalCoevaluation S ▷ Z ⊗≫ (Sᘁ : C) ◁ acrossBack w ⊗≫ 𝟙 (((Sᘁ : C) ⊗ X) ⊗ T)

/-- The vectors on the two sides of a vertical 2-cell, with three of the four pairs of legs
joined. -/
def innerPair (v : 𝟙_ C ⟶ (Xᘁ : C) ⊗ (S ⊗ (Z ⊗ (Tᘁ : C))))
    (w : 𝟙_ C ⟶ X ⊗ (T ⊗ ((Zᘁ : C) ⊗ (Sᘁ : C)))) : 𝟙_ C ⟶ S ⊗ (Sᘁ : C) :=
  w ⊗≫ across v ▷ ((Zᘁ : C) ⊗ (Sᘁ : C)) ⊗≫ S ◁ pivotalEvaluation Z ▷ (Sᘁ : C) ⊗≫ 𝟙 (S ⊗ (Sᘁ : C))

/-- The left trace, with the pivotal coevaluation. -/
theorem leftTrace_eq_comp_evaluation (f : S ⟶ S) :
    leftTrace f = pivotalCoevaluation S ≫ (Sᘁ : C) ◁ f ≫ ε_ S (Sᘁ : C) := by
  simp [leftTrace, pivotalCoevaluation]

/-- The right trace, with the pivotal evaluation. -/
theorem rightTrace_eq_comp_pivotalEvaluation (f : S ⟶ S) :
    rightTrace f = η_ S (Sᘁ : C) ≫ f ▷ (Sᘁ : C) ≫ pivotalEvaluation S := by
  simp [rightTrace, pivotalEvaluation]

/-- The strands of an endomorphism of a product of two objects may be closed in either order. -/
theorem rightTrace_leftPartialTrace (φ : S ⊗ Z ⟶ S ⊗ Z) :
    rightTrace (𝟙 Z ⊗≫ pivotalCoevaluation S ▷ Z ⊗≫ (Sᘁ : C) ◁ φ ⊗≫ ε_ S (Sᘁ : C) ▷ Z ⊗≫ 𝟙 Z) =
      leftTrace (𝟙 S ⊗≫ S ◁ η_ Z (Zᘁ : C) ⊗≫ φ ▷ (Zᘁ : C) ⊗≫ S ◁ pivotalEvaluation Z ⊗≫ 𝟙 S) := by
  rw [leftTrace_eq_comp_evaluation, rightTrace_eq_comp_pivotalEvaluation]
  calc
    _ = 𝟙 (𝟙_ C) ⊗≫ (𝟙_ C ◁ η_ Z (Zᘁ : C) ≫ pivotalCoevaluation S ▷ (Z ⊗ (Zᘁ : C))) ⊗≫
        (Sᘁ : C) ◁ φ ▷ (Zᘁ : C) ⊗≫
        (ε_ S (Sᘁ : C) ▷ (Z ⊗ (Zᘁ : C)) ≫ 𝟙_ C ◁ pivotalEvaluation Z) ⊗≫ 𝟙 (𝟙_ C) := by
      monoidal
    _ = _ := by
      rw [whisker_exchange (pivotalCoevaluation S) (η_ Z _),
        ← whisker_exchange (ε_ S _) (pivotalEvaluation Z)]
      monoidal

/-- The trace of the strand up and back is the value of the graph that joins the two vectors. -/
theorem rightTrace_strandDown_comp_strandUp [IsSpherical C]
    (v : 𝟙_ C ⟶ (Xᘁ : C) ⊗ (S ⊗ (Z ⊗ (Tᘁ : C))))
    (w : 𝟙_ C ⟶ X ⊗ (T ⊗ ((Zᘁ : C) ⊗ (Sᘁ : C)))) :
    rightTrace (strandDown w ≫ strandUp v) = innerPair v w ≫ pivotalEvaluation S := by
  have h : strandDown w ≫ strandUp v = 𝟙 Z ⊗≫ pivotalCoevaluation S ▷ Z ⊗≫
      (Sᘁ : C) ◁ (acrossBack w ≫ across v) ⊗≫ ε_ S (Sᘁ : C) ▷ Z ⊗≫ 𝟙 Z := by
    simp only [strandDown, strandUp]
    monoidal
  rw [h, rightTrace_leftPartialTrace, IsSpherical.leftTrace_eq_rightTrace,
    rightTrace_eq_comp_pivotalEvaluation, innerPair]
  conv_rhs => rw [← coevaluation_comp_acrossBack w]
  monoidal

/-- A zigzag of the pivotal structure. -/
theorem whiskerLeft_pivotalCoevaluation_comp (S : C) :
    S ◁ pivotalCoevaluation S ⊗≫ pivotalEvaluation S ▷ S = ⊗𝟙.hom :=
  letI := leftDualPairing S
  ExactPairing.coevaluation_evaluation'' (Sᘁ : C) S

/-- Seen from the other side, the strand back is the dual of the strand back. -/
theorem strandFlip_eq (w : 𝟙_ C ⟶ X ⊗ (T ⊗ ((Zᘁ : C) ⊗ (Sᘁ : C)))) :
    strandFlip w = negConv T X S ≫ (strandDown w)ᘁ := by
  apply PivotalCategoryB.eq_of_whiskerRight_comp_evaluation_eq (B := Z)
  rw [comp_whiskerRight, Category.assoc, rightAdjointMate_comp_evaluation, ← whisker_exchange_assoc,
    negConv_whiskerRight_comp_evaluation]
  symm
  calc
    _ = 𝟙 ((((Tᘁ : C) ⊗ (Xᘁ : C)) ⊗ S) ⊗ Z) ⊗≫
        ((Tᘁ : C) ⊗ (Xᘁ : C)) ◁ S ◁ pivotalCoevaluation S ▷ Z ⊗≫
        ((Tᘁ : C) ⊗ (Xᘁ : C)) ◁ ((S ⊗ (Sᘁ : C)) ◁ acrossBack w ≫ pivotalEvaluation S ▷ (X ⊗ T)) ⊗≫
        (Tᘁ : C) ◁ ε_ X (Xᘁ : C) ▷ T ⊗≫ ε_ T (Tᘁ : C) := by
      simp only [strandDown, negPairing]
      monoidal
    _ = 𝟙 ((((Tᘁ : C) ⊗ (Xᘁ : C)) ⊗ S) ⊗ Z) ⊗≫
        ((Tᘁ : C) ⊗ (Xᘁ : C)) ◁ (S ◁ pivotalCoevaluation S ⊗≫ pivotalEvaluation S ▷ S) ▷ Z ⊗≫
        ((Tᘁ : C) ⊗ (Xᘁ : C)) ◁ acrossBack w ⊗≫
        (Tᘁ : C) ◁ ε_ X (Xᘁ : C) ▷ T ⊗≫ ε_ T (Tᘁ : C) := by
      rw [whisker_exchange]
      monoidal
    _ = 𝟙 ((((Tᘁ : C) ⊗ (Xᘁ : C)) ⊗ S) ⊗ Z) ⊗≫ ((Tᘁ : C) ⊗ (Xᘁ : C)) ◁ w ▷ (S ⊗ Z) ⊗≫
        (((Tᘁ : C) ⊗ ((Xᘁ : C) ⊗ (X ⊗ T))) ◁ ((Zᘁ : C) ◁ ε_ S (Sᘁ : C) ▷ Z ⊗≫ ε_ Z (Zᘁ : C)) ≫
          ((Tᘁ : C) ◁ (𝟙 _ ⊗≫ ε_ X (Xᘁ : C) ▷ T ⊗≫ 𝟙 T) ≫ ε_ T (Tᘁ : C)) ▷ 𝟙_ C) ⊗≫
        𝟙 (𝟙_ C) := by
      rw [whiskerLeft_pivotalCoevaluation_comp, acrossBack]
      monoidal
    _ = _ := by
      rw [whisker_exchange, strandFlip]
      monoidal

/-- Every strand between two loops comes from one vector. -/
theorem bijective_strandUp : Function.Bijective (strandUp (X := X) (S := S) (Z := Z) (T := T)) := by
  let _ := leftDualPairing X
  let e : (𝟙_ C ⟶ (Xᘁ : C) ⊗ (S ⊗ (Z ⊗ (Tᘁ : C)))) ≃ (((Sᘁ : C) ⊗ X) ⊗ T ⟶ Z) :=
    (whiskerLeftIso (Xᘁ : C) (α_ S Z (Tᘁ : C)).symm).homToEquiv.trans <|
    (tensorLeftHomEquiv (𝟙_ C) (Xᘁ : C) X ((S ⊗ Z) ⊗ (Tᘁ : C))).symm.trans <|
    (ρ_ X).homFromEquiv.trans <| (tensorRightHomEquiv X T (Tᘁ : C) (S ⊗ Z)).symm.trans <|
    (tensorLeftHomEquiv (X ⊗ T) S (Sᘁ : C) Z).symm.trans (α_ _ _ _).symm.homFromEquiv
  have h : ⇑e = strandUp := by
    funext v
    simp only [e, Equiv.trans_apply, strandUp, across, tensorLeftHomEquiv, tensorRightHomEquiv,
      Equiv.coe_fn_symm_mk, Iso.homToEquiv_apply, Iso.homFromEquiv_apply,
      leftDualPairing_evaluation, pivotalEvaluation, whiskerLeftIso_hom, Iso.symm_hom, Iso.symm_inv]
    monoidal
  exact h ▸ e.bijective

/-- Every strand back between two loops comes from one vector. -/
theorem bijective_strandDown :
    Function.Bijective (strandDown (X := X) (S := S) (Z := Z) (T := T)) := by
  let _ := leftDualPairing S
  let e : (𝟙_ C ⟶ X ⊗ (T ⊗ ((Zᘁ : C) ⊗ (Sᘁ : C)))) ≃ (Z ⟶ ((Sᘁ : C) ⊗ X) ⊗ T) :=
    (α_ X T ((Zᘁ : C) ⊗ (Sᘁ : C))).symm.homToEquiv.trans <|
    (tensorRightHomEquiv (𝟙_ C) (S ⊗ Z) ((Zᘁ : C) ⊗ (Sᘁ : C)) (X ⊗ T)).symm.trans <|
    (λ_ (S ⊗ Z)).homFromEquiv.trans <| (tensorLeftHomEquiv Z (Sᘁ : C) S (X ⊗ T)).trans
      (α_ _ _ _).symm.homToEquiv
  have h : ⇑e = strandDown := by
    funext v
    simp only [e, Equiv.trans_apply, strandDown, acrossBack, tensorLeftHomEquiv,
      tensorRightHomEquiv, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk, Iso.homToEquiv_apply,
      Iso.homFromEquiv_apply, leftDualPairing_coevaluation, pivotalCoevaluation, Iso.symm_hom,
      ExactPairing.tensor_evaluation]
    monoidal
  exact h ▸ e.bijective

end TuraevViro.Cylinder
