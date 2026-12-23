import Canon.Other.Proofs.Lemmas.Category.ExactPairing
import Canon.Other.Proofs.Lemmas.Category.Ribbon.Spherical
import Canon.Other.Proofs.Lemmas.Category.Sliding
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

/-!
# The trace closed by a braiding

In a braided category with right duals an endomorphism is closed up by creating a dual pair,
crossing and evaluating. This trace is cyclic and does not depend on the dual chosen, and on a
tensor product it is the trace of a partial trace after a double braiding, so it needs no pivotal
structure to give handle slides.
-/

open CategoryTheory MonoidalCategory ExactPairing

namespace Canon

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The double braiding of `D` with `S ⊗ U` after that of `S` with `U` is the double braiding of
`D` with `S` followed by that of `D ⊗ S` with `U`. -/
theorem whiskerLeft_monodromy_comp_monodromy (D S U : C) :
    D ◁ ((β_ S U).hom ≫ (β_ U S).hom) ≫ (β_ D (S ⊗ U)).hom ≫ (β_ (S ⊗ U) D).hom =
      (α_ D S U).inv ≫ ((β_ D S).hom ≫ (β_ S D).hom) ▷ U ≫
        ((β_ (D ⊗ S) U).hom ≫ (β_ U (D ⊗ S)).hom) ≫ (α_ D S U).hom := by
  calc
    _ = (β_ D (S ⊗ U)).hom ≫ ((β_ S U).hom ≫ (β_ U S).hom) ▷ D ≫ (β_ (S ⊗ U) D).hom := by
      rw [BraidedCategory.braiding_naturality_right_assoc]
    _ = (α_ D S U).inv ≫ (β_ D S).hom ▷ U ≫
          ((β_ (S ⊗ D) U).hom ≫ (β_ U (S ⊗ D)).hom ≫ (β_ S D).hom ▷ U) ≫ (α_ D S U).hom := by
      simp only [BraidedCategory.braiding_tensor_left_hom,
        BraidedCategory.braiding_tensor_right_hom]
      monoidal
    _ = _ := by
      rw [show (β_ (S ⊗ D) U).hom ≫ (β_ U (S ⊗ D)).hom ≫ (β_ S D).hom ▷ U =
        (β_ S D).hom ▷ U ≫ (β_ (D ⊗ S) U).hom ≫ (β_ U (D ⊗ S)).hom by
          rw [BraidedCategory.braiding_naturality_left_assoc,
            BraidedCategory.braiding_naturality_right]]
      simp

/-- The double braiding of `U ⊗ D` with `S` after that of `U` with `D` is the double braiding of
`D` with `S` followed by that of `U` with `D ⊗ S`. -/
theorem whiskerRight_monodromy_comp_monodromy (U D S : C) :
    ((β_ U D).hom ≫ (β_ D U).hom) ▷ S ≫ (β_ (U ⊗ D) S).hom ≫ (β_ S (U ⊗ D)).hom =
      (α_ U D S).hom ≫ U ◁ ((β_ D S).hom ≫ (β_ S D).hom) ≫
        ((β_ U (D ⊗ S)).hom ≫ (β_ (D ⊗ S) U).hom) ≫ (α_ U D S).inv := by
  calc
    _ = (β_ (U ⊗ D) S).hom ≫ S ◁ ((β_ U D).hom ≫ (β_ D U).hom) ≫ (β_ S (U ⊗ D)).hom := by
      rw [BraidedCategory.braiding_naturality_left_assoc]
    _ = (α_ U D S).hom ≫ U ◁ (β_ D S).hom ≫
          ((β_ U (S ⊗ D)).hom ≫ (β_ (S ⊗ D) U).hom ≫ U ◁ (β_ S D).hom) ≫ (α_ U D S).inv := by
      simp only [BraidedCategory.braiding_tensor_left_hom,
        BraidedCategory.braiding_tensor_right_hom]
      monoidal
    _ = _ := by
      rw [show (β_ U (S ⊗ D)).hom ≫ (β_ (S ⊗ D) U).hom ≫ U ◁ (β_ S D).hom =
        U ◁ (β_ S D).hom ≫ (β_ U (D ⊗ S)).hom ≫ (β_ (D ⊗ S) U).hom by
          rw [BraidedCategory.braiding_naturality_right_assoc,
            BraidedCategory.braiding_naturality_left]]
      simp

/-- The closure of `f` by the pairing of `X` with `X'` and the inverse braiding. -/
def braidedClosure (X X' : C) [ExactPairing X X'] (f : X ⟶ X) : 𝟙_ C ⟶ 𝟙_ C :=
  η_ X X' ≫ f ▷ X' ≫ (β_ X' X).inv ≫ ε_ X X'

variable [RightRigidCategory C]

/-- The trace of an endomorphism closed by the inverse braiding. -/
def braidedTrace {X : C} (f : X ⟶ X) : 𝟙_ C ⟶ 𝟙_ C :=
  braidedClosure X (Xᘁ : C) f

/-- The braided trace may be computed with any dual. -/
theorem braidedTrace_eq_closure {X : C} (X' : C) [p : ExactPairing X X'] (f : X ⟶ X) :
    braidedTrace f = braidedClosure X X' f := by
  have h1 : η_ X X' = η_ X (Xᘁ : C) ≫
      X ◁ (rightDualIso (HasRightDual.exact : ExactPairing X (Xᘁ : C)) p).hom :=
    (coevaluation_comp_rightDualIso_hom HasRightDual.exact p).symm
  have h2 : (rightDualIso (HasRightDual.exact : ExactPairing X (Xᘁ : C)) p).hom ▷ X ≫ ε_ X X' =
      ε_ X (Xᘁ : C) :=
    rightDualIso_hom_whiskerRight_comp_evaluation HasRightDual.exact p
  rw [braidedTrace, braidedClosure, braidedClosure, h1, Category.assoc, whisker_exchange_assoc,
    BraidedCategory.braiding_inv_naturality_right_assoc, h2]

/-- The braided trace is cyclic. -/
theorem braidedTrace_comm {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X) :
    braidedTrace (f ≫ g) = braidedTrace (g ≫ f) := by
  rw [braidedTrace, braidedTrace, braidedClosure, braidedClosure, comp_whiskerRight_assoc,
    ← coevaluation_comp_rightAdjointMate_assoc, whisker_exchange_assoc,
    BraidedCategory.braiding_inv_naturality_right_assoc, rightAdjointMate_comp_evaluation,
    ← BraidedCategory.braiding_inv_naturality_left_assoc, ← comp_whiskerRight_assoc]

variable (S S' : C) [ExactPairing S S'] [p : ExactPairing S' S]

/-- The trace on `S ⊗ A` is the trace of the closure of `S` after a double braiding. -/
theorem braidedTrace_tensor_left (A : C) (hp : η_ S' S = η_ S S' ≫ (β_ S' S).inv)
    (g : S ⊗ A ⟶ S ⊗ A) :
    braidedTrace g = braidedTrace (loopLeft S S' (((β_ S A).hom ≫ (β_ A S).hom) ≫ g)) := by
  have n1 : S ◁ η_ A (Aᘁ : C) ⊗≫ S ◁ (β_ (Aᘁ : C) A).inv ⊗≫ (β_ (Aᘁ : C) S).inv ▷ A =
      𝟙 _ ⊗≫ (η_ A (Aᘁ : C) ≫ (β_ (Aᘁ : C) A).inv) ▷ S ⊗≫ (Aᘁ : C) ◁ (β_ A S).hom ⊗≫ 𝟙 _ := by
    have h := BraidedCategory.braiding_naturality_left (η_ A (Aᘁ : C) ≫ (β_ (Aᘁ : C) A).inv) S
    rw [BraidedCategory.braiding_tensor_left_hom, braiding_tensorUnit_left] at h
    calc _ = 𝟙 _ ⊗≫ (((λ_ S).hom ≫ (ρ_ S).inv) ≫
          S ◁ (η_ A (Aᘁ : C) ≫ (β_ (Aᘁ : C) A).inv)) ⊗≫ (β_ (Aᘁ : C) S).inv ▷ A := by monoidal
      _ = _ := by rw [← h]; simp [monoidalComp]
  have n2 : A ◁ η_ S S' ⊗≫ (β_ A S).hom ▷ S' =
      𝟙 _ ⊗≫ η_ S S' ▷ A ⊗≫ S ◁ (β_ A S').inv ⊗≫ 𝟙 _ := by
    have h := BraidedCategory.braiding_naturality_right A (η_ S S')
    rw [BraidedCategory.braiding_tensor_right_hom, braiding_tensorUnit_right] at h
    calc _ = 𝟙 _ ⊗≫ (A ◁ η_ S S' ≫ (α_ A S S').inv ≫ (β_ A S).hom ▷ S' ≫ (α_ S A S').hom ≫
          S ◁ (β_ A S').hom ≫ (α_ S S' A).inv) ⊗≫ S ◁ (β_ A S').inv ⊗≫ 𝟙 _ := by
          simp [monoidalComp]
      _ = _ := by rw [h]; monoidal
  have n3 : η_ S S' ▷ A ⊗≫ S ◁ (β_ A S').inv =
      𝟙 _ ⊗≫ η_ S S' ▷ A ⊗≫ S ◁ (β_ S' A).hom ⊗≫
        ((β_ S A).hom ≫ (β_ A S).hom) ▷ S' ⊗≫ 𝟙 _ := by
    have h := BraidedCategory.braiding_naturality_left_assoc (η_ S S') A (β_ A (S ⊗ S')).hom
    rw [BraidedCategory.braiding_naturality_right, braiding_tensorUnit_left,
      braiding_tensorUnit_right, BraidedCategory.braiding_tensor_left_hom,
      BraidedCategory.braiding_tensor_right_hom] at h
    calc _ = 𝟙 _ ⊗≫ (((λ_ A).hom ≫ (ρ_ A).inv) ≫ ((ρ_ A).hom ≫ (λ_ A).inv) ≫ η_ S S' ▷ A) ⊗≫
          S ◁ (β_ A S').inv := by monoidal
      _ = _ := by rw [← h]; simp [monoidalComp, ← MonoidalCategory.whiskerLeft_comp]
  let : ExactPairing (S ⊗ A) ((Aᘁ : C) ⊗ S') := ExactPairing.tensor
  rw [braidedTrace_eq_closure (X := S ⊗ A) ((Aᘁ : C) ⊗ S'), braidedClosure,
    ExactPairing.tensor_coevaluation, ExactPairing.tensor_evaluation]
  calc
    _ = η_ S S' ⊗≫ S ◁ η_ A (Aᘁ : C) ▷ S' ⊗≫ g ▷ ((Aᘁ : C) ⊗ S') ⊗≫
          S ◁ (β_ (Aᘁ : C) A).inv ▷ S' ⊗≫
          ((S ⊗ (Aᘁ : C)) ◁ (β_ S' A).inv ≫ (β_ (Aᘁ : C) S).inv ▷ (S' ⊗ A)) ⊗≫
          (Aᘁ : C) ◁ ((β_ S' S).inv ≫ ε_ S S') ▷ A ⊗≫ ε_ A (Aᘁ : C) := by
      simp only [BraidedCategory.braiding_tensor_left_inv,
        BraidedCategory.braiding_tensor_right_inv]
      monoidal
    _ = η_ S S' ⊗≫ S ◁ η_ A (Aᘁ : C) ▷ S' ⊗≫
          (g ▷ (Aᘁ : C) ≫ (β_ (Aᘁ : C) (S ⊗ A)).inv) ▷ S' ⊗≫
          (Aᘁ : C) ◁ (S ◁ (β_ S' A).inv ⊗≫ ((β_ S' S).inv ≫ ε_ S S') ▷ A) ⊗≫
          ε_ A (Aᘁ : C) := by
      rw [whisker_exchange, BraidedCategory.braiding_tensor_right_inv]
      monoidal
    _ = η_ S S' ⊗≫ (S ◁ η_ A (Aᘁ : C) ⊗≫ S ◁ (β_ (Aᘁ : C) A).inv ⊗≫
          (β_ (Aᘁ : C) S).inv ▷ A) ▷ S' ⊗≫ (Aᘁ : C) ◁ g ▷ S' ⊗≫
          (Aᘁ : C) ◁ (S ◁ (β_ S' A).inv ⊗≫ ((β_ S' S).inv ≫ ε_ S S') ▷ A) ⊗≫
          ε_ A (Aᘁ : C) := by
      rw [BraidedCategory.braiding_inv_naturality_left,
        BraidedCategory.braiding_tensor_right_inv]
      monoidal
    _ = 𝟙 _ ⊗≫ ((η_ A (Aᘁ : C) ≫ (β_ (Aᘁ : C) A).inv) ▷ 𝟙_ C ≫ ((Aᘁ : C) ⊗ A) ◁ η_ S S') ⊗≫
          (Aᘁ : C) ◁ ((β_ A S).hom ▷ S' ⊗≫ g ▷ S' ⊗≫
            S ◁ (β_ S' A).inv ⊗≫ ((β_ S' S).inv ≫ ε_ S S') ▷ A) ⊗≫ ε_ A (Aᘁ : C) := by
      rw [n1, ← whisker_exchange]; monoidal
    _ = (η_ A (Aᘁ : C) ≫ (β_ (Aᘁ : C) A).inv) ⊗≫
          (Aᘁ : C) ◁ (𝟙 A ⊗≫ (A ◁ η_ S S' ⊗≫ (β_ A S).hom ▷ S') ⊗≫
            (g ▷ S' ≫ (β_ S' (S ⊗ A)).inv) ⊗≫ ε_ S S' ▷ A) ⊗≫ ε_ A (Aᘁ : C) := by
      simp only [BraidedCategory.braiding_tensor_right_inv]; monoidal
    _ = (η_ A (Aᘁ : C) ≫ (β_ (Aᘁ : C) A).inv) ⊗≫
          (Aᘁ : C) ◁ (𝟙 A ⊗≫ (η_ S S' ▷ A ⊗≫ S ◁ (β_ A S').inv) ⊗≫
            (β_ S' (S ⊗ A)).inv ⊗≫ S' ◁ g ⊗≫ ε_ S S' ▷ A) ⊗≫ ε_ A (Aᘁ : C) := by
      rw [n2, BraidedCategory.braiding_inv_naturality_left]; monoidal
    _ = (η_ A (Aᘁ : C) ≫ (β_ (Aᘁ : C) A).inv) ⊗≫
          (Aᘁ : C) ◁ (𝟙 A ⊗≫ η_ S S' ▷ A ⊗≫ S ◁ (β_ S' A).hom ⊗≫
            (((β_ S A).hom ≫ (β_ A S).hom) ▷ S' ≫ (β_ S' (S ⊗ A)).inv) ⊗≫ S' ◁ g ⊗≫
            ε_ S S' ▷ A) ⊗≫ ε_ A (Aᘁ : C) := by
      rw [n3]; monoidal
    _ = (η_ A (Aᘁ : C) ≫ (β_ (Aᘁ : C) A).inv) ⊗≫
          (Aᘁ : C) ◁ (𝟙 A ⊗≫ η_ S S' ▷ A ⊗≫ S ◁ ((β_ S' A).hom ≫ (β_ S' A).inv) ⊗≫
            (β_ S' S).inv ▷ A ⊗≫ S' ◁ (((β_ S A).hom ≫ (β_ A S).hom) ≫ g) ⊗≫
            ε_ S S' ▷ A) ⊗≫ ε_ A (Aᘁ : C) := by
      rw [BraidedCategory.braiding_inv_naturality_left,
        BraidedCategory.braiding_tensor_right_inv]
      monoidal
    _ = η_ A (Aᘁ : C) ≫ (β_ (Aᘁ : C) A).inv ≫
          (Aᘁ : C) ◁ loopLeft S S' (((β_ S A).hom ≫ (β_ A S).hom) ≫ g) ≫ ε_ A (Aᘁ : C) := by
      rw [Iso.hom_inv_id, loopLeft, hp]; monoidal
    _ = _ := by
      rw [braidedTrace, braidedClosure, ← BraidedCategory.braiding_inv_naturality_left_assoc]

/-- The trace on `A ⊗ S'` is the trace of the closure of `S'` after a double braiding. -/
theorem braidedTrace_tensor_right (A : C)
    (hp' : ε_ S' S = (β_ S S').hom ≫ ε_ S S') (g : A ⊗ S' ⟶ A ⊗ S') :
    braidedTrace g = braidedTrace (loopRight S S' (((β_ A S').hom ≫ (β_ S' A).hom) ≫ g)) := by
  let A' : C := (Aᘁ : C)
  let : ExactPairing (A ⊗ S') (S ⊗ A') := ExactPairing.tensor
  let e : A ⊗ A' ⟶ 𝟙_ C := (β_ A' A).inv ≫ ε_ A A'
  have n4 : (β_ A' S').inv ▷ S ⊗≫ A' ◁ ε_ S S' =
      𝟙 _ ⊗≫ S' ◁ (β_ A' S).hom ⊗≫ ε_ S S' ▷ A' ⊗≫ 𝟙 _ := by
    have h := BraidedCategory.braiding_naturality_right A' (ε_ S S')
    rw [BraidedCategory.braiding_tensor_right_hom, braiding_tensorUnit_right] at h
    calc _ = 𝟙 _ ⊗≫ (β_ A' S').inv ▷ S ⊗≫
          (A' ◁ ε_ S S' ≫ (ρ_ A').hom ≫ (λ_ A').inv) ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by rw [h]; simp [monoidalComp, ← comp_whiskerRight_assoc]
  have m1 : η_ S' S ▷ A' ⊗≫ S' ◁ (β_ S A').hom =
      𝟙 _ ⊗≫ A' ◁ η_ S' S ⊗≫ (β_ S' A').inv ▷ S ⊗≫ 𝟙 _ := by
    have h := BraidedCategory.braiding_naturality_left (η_ S' S) A'
    rw [BraidedCategory.braiding_tensor_left_hom, braiding_tensorUnit_left] at h
    calc _ = 𝟙 _ ⊗≫ (η_ S' S ▷ A' ≫ (α_ S' S A').hom ≫ S' ◁ (β_ S A').hom ≫ (α_ S' A' S).inv ≫
          (β_ S' A').hom ▷ S ≫ (α_ A' S' S).hom) ⊗≫ (β_ S' A').inv ▷ S ⊗≫ 𝟙 _ := by
          simp [monoidalComp, ← comp_whiskerRight_assoc]
      _ = _ := by rw [h]; monoidal
  have m2 : η_ A A' ▷ S' ⊗≫ A ◁ (β_ S' A').inv =
      𝟙 _ ⊗≫ S' ◁ η_ A A' ⊗≫ (β_ S' A).hom ▷ A' ⊗≫ 𝟙 _ := by
    have h := BraidedCategory.braiding_naturality_right S' (η_ A A')
    rw [BraidedCategory.braiding_tensor_right_hom, braiding_tensorUnit_right] at h
    calc _ = 𝟙 _ ⊗≫ (((ρ_ S').hom ≫ (λ_ S').inv) ≫ η_ A A' ▷ S') ⊗≫
          A ◁ (β_ S' A').inv := by monoidal
      _ = _ := by rw [← h]; simp [monoidalComp, ← MonoidalCategory.whiskerLeft_comp]
  have m3 : η_ A A' ▷ S ⊗≫ A ◁ (β_ A' S).hom =
      𝟙 _ ⊗≫ S ◁ η_ A A' ⊗≫ (β_ A S).inv ▷ A' ⊗≫ 𝟙 _ := by
    have h := BraidedCategory.braiding_naturality_left (η_ A A') S
    rw [BraidedCategory.braiding_tensor_left_hom, braiding_tensorUnit_left] at h
    calc _ = 𝟙 _ ⊗≫ (η_ A A' ▷ S ≫ (α_ A A' S).hom ≫ A ◁ (β_ A' S).hom ≫ (α_ A S A').inv ≫
          (β_ A S).hom ▷ A' ≫ (α_ S A A').hom) ⊗≫ (β_ A S).inv ▷ A' ⊗≫ 𝟙 _ := by
          simp [monoidalComp, ← comp_whiskerRight_assoc]
      _ = _ := by rw [h]; monoidal
  have m4 : η_ S' S ▷ A ⊗≫ S' ◁ (β_ A S).inv =
      𝟙 _ ⊗≫ A ◁ η_ S' S ⊗≫ (β_ A S').hom ▷ S ⊗≫ 𝟙 _ := by
    have h := BraidedCategory.braiding_naturality_right A (η_ S' S)
    rw [BraidedCategory.braiding_tensor_right_hom, braiding_tensorUnit_right] at h
    calc _ = 𝟙 _ ⊗≫ (((ρ_ A).hom ≫ (λ_ A).inv) ≫ η_ S' S ▷ A) ⊗≫
          S' ◁ (β_ A S).inv := by monoidal
      _ = _ := by rw [← h]; simp [monoidalComp, ← MonoidalCategory.whiskerLeft_comp]
  rw [braidedTrace_eq_closure (X := A ⊗ S') (S ⊗ A'), braidedClosure,
    ExactPairing.tensor_coevaluation, ExactPairing.tensor_evaluation, hp']
  calc
    _ = η_ A A' ⊗≫ A ◁ η_ S' S ▷ A' ⊗≫ g ▷ (S ⊗ A') ⊗≫
          A ◁ (β_ S S').inv ▷ A' ⊗≫
          ((A ⊗ S) ◁ (β_ A' S').inv ≫ (β_ S A).inv ▷ (A' ⊗ S')) ⊗≫
          S ◁ e ▷ S' ⊗≫ (β_ S S').hom ≫ ε_ S S' := by
      simp only [BraidedCategory.braiding_tensor_left_inv,
        BraidedCategory.braiding_tensor_right_inv, e, A']
      monoidal
    _ = η_ A A' ⊗≫ A ◁ η_ S' S ▷ A' ⊗≫ g ▷ (S ⊗ A') ⊗≫
          (β_ S (A ⊗ S')).inv ▷ A' ⊗≫
          (S ◁ (A ◁ (β_ A' S').inv ⊗≫ e ▷ S' ⊗≫ 𝟙 S') ≫ (β_ S S').hom) ≫ ε_ S S' := by
      rw [whisker_exchange, BraidedCategory.braiding_tensor_right_inv]
      monoidal
    _ = η_ A A' ⊗≫ A ◁ η_ S' S ▷ A' ⊗≫ g ▷ (S ⊗ A') ⊗≫
          ((β_ S (A ⊗ S')).inv ≫ (β_ S (A ⊗ S')).hom) ▷ A' ⊗≫ (A ⊗ S') ◁ (β_ S A').hom ⊗≫
          A ◁ (β_ A' S').inv ▷ S ⊗≫ (e ▷ (S' ⊗ S) ≫ 𝟙_ C ◁ ε_ S S') ⊗≫ 𝟙 _ := by
      rw [BraidedCategory.braiding_naturality_right S]
      simp only [BraidedCategory.braiding_tensor_right_hom]
      monoidal
    _ = η_ A A' ⊗≫ A ◁ η_ S' S ▷ A' ⊗≫ (g ▷ (S ⊗ A') ≫
          (A ⊗ S') ◁ (β_ S A').hom) ⊗≫
          A ◁ ((β_ A' S').inv ▷ S ⊗≫ A' ◁ ε_ S S') ⊗≫ e := by
      rw [Iso.inv_hom_id, ← whisker_exchange]; monoidal
    _ = η_ A A' ⊗≫ A ◁ (η_ S' S ▷ A' ⊗≫ S' ◁ (β_ S A').hom) ⊗≫ (g ▷ (A' ⊗ S) ≫
          (A ⊗ S') ◁ (β_ A' S).hom) ⊗≫ A ◁ ε_ S S' ▷ A' ⊗≫ e := by
      rw [← whisker_exchange, n4]; monoidal
    _ = 𝟙 _ ⊗≫ (η_ A A' ▷ 𝟙_ C ≫ (A ⊗ A') ◁ η_ S' S) ⊗≫ A ◁ (β_ S' A').inv ▷ S ⊗≫
          (A ⊗ S') ◁ (β_ A' S).hom ⊗≫ g ▷ (S ⊗ A') ⊗≫ A ◁ ε_ S S' ▷ A' ⊗≫ e := by
      rw [← whisker_exchange, m1]; monoidal
    _ = η_ S' S ⊗≫ (η_ A A' ▷ S' ⊗≫ A ◁ (β_ S' A').inv) ▷ S ⊗≫
          (A ⊗ S') ◁ (β_ A' S).hom ⊗≫ g ▷ (S ⊗ A') ⊗≫ A ◁ ε_ S S' ▷ A' ⊗≫ e := by
      rw [← whisker_exchange]; monoidal
    _ = η_ S' S ⊗≫ S' ◁ η_ A A' ▷ S ⊗≫ ((β_ S' A).hom ▷ (A' ⊗ S) ≫
          (A ⊗ S') ◁ (β_ A' S).hom) ⊗≫ g ▷ (S ⊗ A') ⊗≫ A ◁ ε_ S S' ▷ A' ⊗≫ e := by
      rw [m2]; monoidal
    _ = η_ S' S ⊗≫ S' ◁ (η_ A A' ▷ S ⊗≫ A ◁ (β_ A' S).hom) ⊗≫
          (β_ S' A).hom ▷ (S ⊗ A') ⊗≫ g ▷ (S ⊗ A') ⊗≫ A ◁ ε_ S S' ▷ A' ⊗≫ e := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (η_ S' S ▷ 𝟙_ C ≫ (S' ⊗ S) ◁ η_ A A') ⊗≫ S' ◁ (β_ A S).inv ▷ A' ⊗≫
          (β_ S' A).hom ▷ (S ⊗ A') ⊗≫ g ▷ (S ⊗ A') ⊗≫ A ◁ ε_ S S' ▷ A' ⊗≫ e := by
      rw [m3]; monoidal
    _ = η_ A A' ⊗≫ (η_ S' S ▷ A ⊗≫ S' ◁ (β_ A S).inv) ▷ A' ⊗≫
          (β_ S' A).hom ▷ (S ⊗ A') ⊗≫ g ▷ (S ⊗ A') ⊗≫ A ◁ ε_ S S' ▷ A' ⊗≫ e := by
      rw [← whisker_exchange]; monoidal
    _ = η_ A A' ≫ loopRight S S' (((β_ A S').hom ≫ (β_ S' A).hom) ≫ g) ▷ A' ≫ e := by
      rw [m4, loopRight]; monoidal
    _ = _ := rfl

end Canon
