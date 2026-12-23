/-
Averaging over a symmetric separable algebra as loops around an axis.
-/
import Canon.Lemmas.Pivotal.AxisLoop
import Canon.Lemmas.TensorCat.FRS.ShiftCentral

/-!
# Averaging as a loop around an axis

Let `b` be a central copairing of an algebra `A`, invariant under the braiding followed by an
endomorphism `t` that is the curl of `A`, and let `D = TensorCat.copairingComul b`.

* `TensorCat.rightAxisLoop_mul_copairingComul`, `TensorCat.leftAxisLoop_mul_copairingComul`: the
  loops of `A` around an axis `W` through `μ ≫ D`.
* `TensorCat.average_evaluation_right`, `TensorCat.average_evaluation_left`: averaging, carried
  along a pairing of `W` with a dual, is composition with these loops.
-/

universe v u

open CategoryTheory MonoidalCategory MonObj BraidedCategory

namespace TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A : C} [MonObj A]

/-- The comultiplication of a copairing is right linear. -/
theorem mul_comp_copairingComul (b : 𝟙_ C ⟶ A ⊗ A) :
    μ[A] ≫ copairingComul b =
      copairingComul b ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A] := by
  dsimp only [copairingComul]
  calc _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ μ[A] ≫ b ▷ A) ⊗≫ A ◁ μ[A] := by monoidal
    _ = 𝟙 _ ⊗≫ b ▷ (A ⊗ A) ⊗≫ A ◁ (A ◁ μ[A] ≫ μ[A]) := by rw [whisker_exchange]; monoidal
    _ = _ := by rw [MonObj.mul_assoc_flip]; monoidal

/-- The comultiplication of a central copairing is left linear. -/
theorem mul_comp_copairingComul_left {b : 𝟙_ C ⟶ A ⊗ A}
    (hc : copairingComul b = (ρ_ A).inv ≫ A ◁ b ≫ (α_ A A A).inv ≫ μ[A] ▷ A) :
    μ[A] ≫ copairingComul b =
      A ◁ copairingComul b ≫ (α_ A A A).inv ≫ μ[A] ▷ A := by
  rw [hc]
  calc _ = 𝟙 _ ⊗≫ (μ[A] ▷ 𝟙_ C ≫ A ◁ b) ⊗≫ μ[A] ▷ A := by monoidal
    _ = 𝟙 _ ⊗≫ (A ⊗ A) ◁ b ⊗≫ (μ[A] ▷ A ≫ μ[A]) ▷ A := by rw [← whisker_exchange]; monoidal
    _ = _ := by rw [MonObj.mul_assoc]; monoidal

variable [BraidedCategory C]

/-- The comultiplication of a symmetric copairing followed by the braiding and the curl of the
second leg. -/
theorem copairingComul_comp_braiding_right {t : A ⟶ A} {b : 𝟙_ C ⟶ A ⊗ A}
    (ht : b ≫ (β_ A A).hom ≫ A ◁ t = b) :
    copairingComul b ≫ (β_ A A).hom ≫ A ◁ t =
      (λ_ A).inv ≫ b ▷ A ≫ (α_ A A A).hom ≫ A ◁ (β_ A A).hom ≫ (α_ A A A).inv ≫ μ[A] ▷ A := by
  dsimp only [copairingComul]
  calc _ = 𝟙 _ ⊗≫ b ▷ A ⊗≫ (A ◁ μ[A] ≫ (β_ A A).hom) ≫ A ◁ t := by monoidal
    _ = 𝟙 _ ⊗≫ (b ≫ (β_ A A).hom) ▷ A ⊗≫ A ◁ (β_ A A).hom ⊗≫ (μ[A] ▷ A ≫ A ◁ t) := by
      rw [braiding_naturality_right, braiding_tensor_right_hom]; monoidal
    _ = 𝟙 _ ⊗≫ (b ≫ (β_ A A).hom) ▷ A ⊗≫ A ◁ ((β_ A A).hom ≫ A ◁ t) ⊗≫ μ[A] ▷ A := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (b ≫ (β_ A A).hom ≫ A ◁ t) ▷ A ⊗≫ A ◁ (β_ A A).hom ⊗≫ μ[A] ▷ A := by
      conv_lhs => rw [← braiding_naturality_left t A]
      monoidal
    _ = _ := by rw [ht]; monoidal

/-- The comultiplication of a central symmetric copairing followed by the braiding and the curl of
the first leg. -/
theorem copairingComul_comp_braiding_left {t : A ⟶ A} {b : 𝟙_ C ⟶ A ⊗ A}
    (hc : copairingComul b = (ρ_ A).inv ≫ A ◁ b ≫ (α_ A A A).inv ≫ μ[A] ▷ A)
    (ht : b ≫ (β_ A A).hom ≫ t ▷ A = b) :
    copairingComul b ≫ (β_ A A).hom ≫ t ▷ A =
      (λ_ A).inv ≫ b ▷ A ≫ (α_ A A A).hom ≫ A ◁ ((β_ A A).inv ≫ μ[A]) := by
  have h2 : (ρ_ A).inv ≫ A ◁ b ≫ (α_ A A A).inv ≫ (β_ A A).hom ▷ A =
      (λ_ A).inv ≫ b ▷ A ≫ (α_ A A A).hom ≫ A ◁ (β_ A A).inv ≫ (α_ A A A).inv := by
    have h : (λ_ A).inv ≫ b ▷ A = (ρ_ A).inv ≫ A ◁ b ≫ (β_ A (A ⊗ A)).hom := by
      rw [braiding_naturality_right, braiding_tensorUnit_right]; simp
    rw [reassoc_of% h, braiding_tensor_right_hom]
    simp
  rw [hc]
  calc _ = 𝟙 _ ⊗≫ A ◁ b ⊗≫ (μ[A] ▷ A ≫ (β_ A A).hom) ≫ t ▷ A := by monoidal
    _ = 𝟙 _ ⊗≫ A ◁ (b ≫ (β_ A A).hom) ⊗≫ (β_ A A).hom ▷ A ⊗≫ (A ◁ μ[A] ≫ t ▷ A) := by
      rw [braiding_naturality_left, braiding_tensor_left_hom]; monoidal
    _ = 𝟙 _ ⊗≫ A ◁ (b ≫ (β_ A A).hom) ⊗≫ ((β_ A A).hom ≫ t ▷ A) ▷ A ⊗≫ A ◁ μ[A] := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ A ◁ (b ≫ (β_ A A).hom ≫ t ▷ A) ⊗≫ (β_ A A).hom ▷ A ⊗≫ A ◁ μ[A] := by
      conv_lhs => rw [← braiding_naturality_right A t]
      monoidal
    _ = 𝟙 _ ⊗≫ ((ρ_ A).inv ≫ A ◁ b ≫ (α_ A A A).inv ≫ (β_ A A).hom ▷ A) ⊗≫ A ◁ μ[A] := by
      rw [ht]; monoidal
    _ = _ := by rw [h2]; monoidal

variable (W : C) (A' : C) [ExactPairing A A'] [ExactPairing A' A]

/-- The loop of `A` around an axis on the right through `μ ≫ D`. -/
theorem rightAxisLoop_mul_copairingComul {t : A ⟶ A}
    (hcurl : Pivotal.rightPartialTrace A A' (β_ A A).hom = t) (b : 𝟙_ C ⟶ A ⊗ A) :
    Pivotal.rightAxisLoop W A A A' (μ[A] ≫ copairingComul b) =
      (copairingComul b ≫ (β_ A A).hom ≫ A ◁ t) ▷ W ≫ (α_ A A W).hom ≫
        A ◁ Pivotal.monodromy A W ≫ (α_ A A W).inv ≫ μ[A] ▷ W := by
  set D := copairingComul b with hD
  have hcore : Pivotal.rightAxisCore W A A (μ[A] ≫ D) =
      ((D ≫ (β_ A A).hom) ▷ W ≫ (α_ A A W).hom) ▷ A ≫
        ((α_ A (A ⊗ W) A).hom ≫ A ◁ Pivotal.rightAxisCore W A A (𝟙 (A ⊗ A)) ≫
          (α_ A (A ⊗ W) A).inv) ≫ ((α_ A A W).inv ≫ μ[A] ▷ W) ▷ A := by
    dsimp only [Pivotal.rightAxisCore]
    calc _ = 𝟙 _ ⊗≫ A ◁ (β_ W A).hom ⊗≫ (μ[A] ≫ D) ▷ W ⊗≫ (β_ A A).hom ▷ W ⊗≫
          A ◁ (β_ A W).hom ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ (A ◁ (β_ W A).hom ≫ D ▷ (A ⊗ W)) ⊗≫ (A ◁ μ[A] ≫ (β_ A A).hom) ▷ W ⊗≫
          A ◁ (β_ A W).hom ⊗≫ 𝟙 _ := by rw [hD, mul_comp_copairingComul]; monoidal
      _ = 𝟙 _ ⊗≫ D ▷ W ▷ A ⊗≫ ((A ⊗ A) ◁ (β_ W A).hom ≫ (β_ A A).hom ▷ (A ⊗ W)) ⊗≫
          A ◁ (β_ A A).hom ▷ W ⊗≫ (μ[A] ▷ (A ⊗ W) ≫ A ◁ (β_ A W).hom) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange D, braiding_naturality_right, braiding_tensor_right_hom]; monoidal
      _ = _ := by rw [whisker_exchange (β_ A A).hom, ← whisker_exchange μ[A]]; monoidal
  rw [Pivotal.rightAxisLoop, hcore, Pivotal.rightPartialTrace_comp_left,
    Pivotal.rightPartialTrace_comp_right, Pivotal.rightPartialTrace_whiskerLeft,
    ← Pivotal.rightAxisLoop, Pivotal.rightAxisLoop_id, hcurl]
  monoidal

/-- The loop of `A` around an axis on the left through `μ ≫ D`. -/
theorem leftAxisLoop_mul_copairingComul {t : A ⟶ A}
    (hcurl : Pivotal.leftPartialTrace A A' (β_ A A).hom = t) {b : 𝟙_ C ⟶ A ⊗ A}
    (hc : copairingComul b = (ρ_ A).inv ≫ A ◁ b ≫ (α_ A A A).inv ≫ μ[A] ▷ A) :
    Pivotal.leftAxisLoop W A A A' (μ[A] ≫ copairingComul b) =
      W ◁ (copairingComul b ≫ (β_ A A).hom ≫ t ▷ A) ≫ (α_ W A A).inv ≫
        Pivotal.monodromy W A ▷ A ≫ (α_ W A A).hom ≫ W ◁ μ[A] := by
  rw [mul_comp_copairingComul_left hc]
  set D := copairingComul b
  have hcore : Pivotal.leftAxisCore W A A (A ◁ D ≫ (α_ A A A).inv ≫ μ[A] ▷ A) =
      A ◁ (W ◁ (D ≫ (β_ A A).hom) ≫ (α_ W A A).inv) ≫
        ((α_ A (W ⊗ A) A).inv ≫ Pivotal.leftAxisCore W A A (𝟙 (A ⊗ A)) ▷ A ≫
          (α_ A (W ⊗ A) A).hom) ≫ A ◁ ((α_ W A A).hom ≫ W ◁ μ[A]) := by
    dsimp only [Pivotal.leftAxisCore]
    calc _ = 𝟙 _ ⊗≫ ((β_ A W).hom ▷ A ≫ (W ⊗ A) ◁ D) ⊗≫ W ◁ (μ[A] ▷ A ≫ (β_ A A).hom) ⊗≫
          (β_ W A).hom ▷ A ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ A ◁ W ◁ D ⊗≫ ((β_ A W).hom ▷ (A ⊗ A) ≫ (W ⊗ A) ◁ (β_ A A).hom) ⊗≫
          W ◁ (β_ A A).hom ▷ A ⊗≫ ((W ⊗ A) ◁ μ[A] ≫ (β_ W A).hom ▷ A) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange, braiding_naturality_left, braiding_tensor_left_hom]; monoidal
      _ = _ := by rw [← whisker_exchange (β_ A W).hom, whisker_exchange (β_ W A).hom]; monoidal
  rw [Pivotal.leftAxisLoop, hcore, Pivotal.leftPartialTrace_comp_left,
    Pivotal.leftPartialTrace_comp_right, Pivotal.leftPartialTrace_whiskerRight,
    ← Pivotal.leftAxisLoop, Pivotal.leftAxisLoop_id, hcurl]
  monoidal

omit [ExactPairing A A'] [ExactPairing A' A] in
/-- Averaging carried along a pairing `e : W ⊗ W' ⟶ 𝟙` on the right. -/
theorem average_evaluation_right {t : A ⟶ A} {b : 𝟙_ C ⟶ A ⊗ A}
    (ht : b ≫ (β_ A A).hom ≫ A ◁ t = b) {W' : C} (e : W ⊗ W' ⟶ 𝟙_ C) :
    average (oppositeCrossing A (A ⊗ W) W') b ((α_ A W W').hom ≫ A ◁ e ≫ (ρ_ A).hom) =
      ((copairingComul b ≫ (β_ A A).hom ≫ A ◁ t) ▷ W ≫ (α_ A A W).hom ≫
        A ◁ Pivotal.monodromy A W ≫ (α_ A A W).inv ≫ μ[A] ▷ W) ▷ W' ≫
      (α_ A W W').hom ≫ A ◁ e ≫ (ρ_ A).hom := by
  have hs : W ◁ (β_ W' A).inv ≫ (α_ W W' A).inv ≫ e ▷ A ≫ (λ_ A).hom =
      (α_ W A W').inv ≫ (β_ W A).hom ▷ W' ≫ (α_ A W W').hom ≫ A ◁ e ≫ (ρ_ A).hom := by
    have h := braiding_naturality_left e A
    rw [braiding_tensor_left_hom, braiding_tensorUnit_left] at h
    have h' : e ▷ A ≫ (λ_ A).hom = (α_ W W' A).hom ≫ W ◁ (β_ W' A).hom ≫ (α_ W A W').inv ≫
        (β_ W A).hom ▷ W' ≫ (α_ A W W').hom ≫ A ◁ e ≫ (ρ_ A).hom := by
      calc _ = (e ▷ A ≫ (λ_ A).hom ≫ (ρ_ A).inv) ≫ (ρ_ A).hom := by simp
        _ = _ := by rw [h]; simp
    rw [h']; simp
  have hin : oppositeCrossing A (A ⊗ W) W' ≫ ((α_ A W W').hom ≫ A ◁ e ≫ (ρ_ A).hom) ▷ A ≫ μ[A] =
      𝟙 _ ⊗≫ ((α_ A A W).inv ≫ (β_ A A).hom ▷ W ≫ (α_ A A W).hom ≫
        A ◁ Pivotal.monodromy A W) ▷ W' ⊗≫ A ◁ A ◁ e ⊗≫ μ[A] := by
    dsimp only [oppositeCrossing, Pivotal.monodromy]
    calc _ = 𝟙 _ ⊗≫ (β_ A (A ⊗ W)).hom ▷ W' ⊗≫
          A ◁ (W ◁ (β_ W' A).inv ≫ (α_ W W' A).inv ≫ e ▷ A ≫ (λ_ A).hom) ⊗≫ μ[A] := by monoidal
      _ = _ := by rw [hs, braiding_tensor_right_hom]; monoidal
  rw [copairingComul_comp_braiding_right ht, average, hin]
  calc _ = 𝟙 _ ⊗≫ (b ▷ A ≫ (α_ A A A).hom ≫ A ◁ (β_ A A).hom) ▷ W ▷ W' ⊗≫
        A ◁ A ◁ Pivotal.monodromy A W ▷ W' ⊗≫ A ◁ A ◁ A ◁ e ⊗≫ (A ◁ μ[A] ≫ μ[A]) := by monoidal
    _ = 𝟙 _ ⊗≫ (b ▷ A ≫ (α_ A A A).hom ≫ A ◁ (β_ A A).hom) ▷ W ▷ W' ⊗≫
        A ◁ A ◁ Pivotal.monodromy A W ▷ W' ⊗≫ ((A ⊗ A) ⊗ A) ◁ e ⊗≫ (μ[A] ▷ A ≫ μ[A]) := by
      rw [MonObj.mul_assoc_flip]; monoidal
    _ = 𝟙 _ ⊗≫ (b ▷ A ≫ (α_ A A A).hom ≫ A ◁ (β_ A A).hom) ▷ W ▷ W' ⊗≫
        A ◁ A ◁ Pivotal.monodromy A W ▷ W' ⊗≫
          (((A ⊗ A) ⊗ A) ◁ e ≫ (μ[A] ▷ A ≫ μ[A]) ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (b ▷ A ≫ (α_ A A A).hom ≫ A ◁ (β_ A A).hom) ▷ W ▷ W' ⊗≫
        ((A ⊗ A) ◁ Pivotal.monodromy A W ≫ μ[A] ▷ (A ⊗ W)) ▷ W' ⊗≫
          μ[A] ▷ W ▷ W' ⊗≫ A ◁ e ⊗≫ 𝟙 _ := by rw [whisker_exchange]; monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

omit [ExactPairing A A'] [ExactPairing A' A] in
/-- Averaging carried along a pairing `e : W' ⊗ W ⟶ 𝟙` on the left. -/
theorem average_evaluation_left {t : A ⟶ A} {b : 𝟙_ C ⟶ A ⊗ A}
    (hc : copairingComul b = (ρ_ A).inv ≫ A ◁ b ≫ (α_ A A A).inv ≫ μ[A] ▷ A)
    (ht : b ≫ (β_ A A).hom ≫ t ▷ A = b) {W' : C} (e : W' ⊗ W ⟶ 𝟙_ C) :
    average (oppositeCrossing A W' (W ⊗ A)) b ((α_ W' W A).inv ≫ e ▷ A ≫ (λ_ A).hom) =
      W' ◁ (W ◁ (copairingComul b ≫ (β_ A A).hom ≫ t ▷ A) ≫ (α_ W A A).inv ≫
        Pivotal.monodromy W A ▷ A ≫ (α_ W A A).hom ≫ W ◁ μ[A]) ≫
      (α_ W' W A).inv ≫ e ▷ A ≫ (λ_ A).hom := by
  have hs₁ : b ▷ W' ≫ (α_ A A W').hom ≫ A ◁ (β_ A W').hom =
      (λ_ W').hom ≫ (ρ_ W').inv ≫ W' ◁ b ≫ (α_ W' A A).inv ≫ (β_ A W').inv ▷ A ≫
        (α_ A W' A).hom := by
    have h := braiding_naturality_left b W'
    rw [braiding_tensor_left_hom, braiding_tensorUnit_left] at h
    simp only [Category.assoc] at h
    rw [← reassoc_of% h]; simp
  have hs₂ : (β_ A W').inv ▷ W ≫ (α_ A W' W).hom ≫ A ◁ e ≫ (ρ_ A).hom =
      (α_ W' A W).hom ≫ W' ◁ (β_ A W).hom ≫ (α_ W' W A).inv ≫ e ▷ A ≫ (λ_ A).hom := by
    have h := braiding_naturality_right A e
    rw [braiding_tensor_right_hom, braiding_tensorUnit_right] at h
    calc _ = (β_ A W').inv ▷ W ≫ (α_ A W' W).hom ≫
          (A ◁ e ≫ (ρ_ A).hom ≫ (λ_ A).inv) ≫ (λ_ A).hom := by simp
      _ = _ := by rw [h]; simp
  have hs₃ : b ▷ W ≫ (α_ A A W).hom ≫ A ◁ (β_ W A).inv =
      (λ_ W).hom ≫ (ρ_ W).inv ≫ W ◁ b ≫ (α_ W A A).inv ≫ (β_ W A).hom ▷ A ≫
        (α_ A W A).hom := by
    have h := braiding_naturality_right W b
    rw [braiding_tensor_right_hom, braiding_tensorUnit_right] at h
    calc _ = (λ_ W).hom ≫ (ρ_ W).inv ≫
          (((ρ_ W).hom ≫ (λ_ W).inv) ≫ b ▷ W) ≫ (α_ A A W).hom ≫ A ◁ (β_ W A).inv := by simp
      _ = _ := by rw [← h]; simp
  rw [copairingComul_comp_braiding_left hc ht]
  dsimp only [average, oppositeCrossing, Pivotal.monodromy]
  calc _ = 𝟙 _ ⊗≫ (b ▷ W' ≫ (α_ A A W').hom ≫ A ◁ (β_ A W').hom) ▷ W ▷ A ⊗≫
        A ◁ W' ◁ (β_ (W ⊗ A) A).inv ⊗≫ A ◁ e ▷ A ▷ A ⊗≫ (A ◁ μ[A] ≫ μ[A]) := by monoidal
    _ = 𝟙 _ ⊗≫ W' ◁ b ▷ W ▷ A ⊗≫ ((β_ A W').inv ▷ (A ⊗ (W ⊗ A)) ≫
        (A ⊗ W') ◁ (β_ (W ⊗ A) A).inv) ⊗≫ A ◁ e ▷ A ▷ A ⊗≫ (A ◁ μ[A] ≫ μ[A]) := by
      rw [hs₁]; monoidal
    _ = 𝟙 _ ⊗≫ W' ◁ (b ▷ (W ⊗ A) ⊗≫ A ◁ (β_ (W ⊗ A) A).inv) ⊗≫
        ((β_ A W').inv ▷ W ≫ (α_ A W' W).hom ≫ A ◁ e ≫ (ρ_ A).hom) ▷ (A ⊗ A) ⊗≫
          (A ◁ μ[A] ≫ μ[A]) := by rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ W' ◁ ((b ▷ W ≫ (α_ A A W).hom ≫ A ◁ (β_ W A).inv) ▷ A ⊗≫
        A ◁ W ◁ (β_ A A).inv) ⊗≫ W' ◁ (β_ A W).hom ▷ (A ⊗ A) ⊗≫ e ▷ (A ⊗ (A ⊗ A)) ⊗≫
          (A ◁ μ[A] ≫ μ[A]) := by rw [hs₂, braiding_tensor_left_inv]; monoidal
    _ = 𝟙 _ ⊗≫ W' ◁ (W ◁ b ▷ A ⊗≫ (β_ W A).hom ▷ A ▷ A ⊗≫ ((A ⊗ W) ◁ (β_ A A).inv ≫
        (β_ A W).hom ▷ (A ⊗ A))) ⊗≫ (e ▷ (A ⊗ (A ⊗ A)) ≫ 𝟙_ C ◁ (A ◁ μ[A] ≫ μ[A])) ⊗≫ 𝟙 _ := by
      rw [hs₃]; monoidal
    _ = 𝟙 _ ⊗≫ W' ◁ (W ◁ b ▷ A ⊗≫ (((β_ W A).hom ≫ (β_ A W).hom) ▷ (A ⊗ A) ≫
        (W ⊗ A) ◁ ((β_ A A).inv ≫ μ[A])) ⊗≫ W ◁ μ[A]) ⊗≫ e ▷ A ⊗≫ 𝟙 _ := by
      rw [whisker_exchange (β_ A W).hom, ← whisker_exchange e]; monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

end TensorCat
