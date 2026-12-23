import Canon.Other.Proofs.Lemmas.Category.Center.Induction.Loops
import Canon.Other.Proofs.Lemmas.Category.Center.Induction.Retract

/-!
# Loops recovered from morphisms into an induced object

Closing loops around the embedding of `W` into its induced object is a bijection between the
families of loop components from `V` to `W` and the morphisms from `V` into the induced object:
the components are the crossings of a morphism, seen through the projection onto `W`.

## Main statements

* `Canon.DrinfeldCenter.IsInduced.loopsEquiv`: the bijection.
-/

open CategoryTheory MonoidalCategory ExactPairing Module

noncomputable section

namespace Canon

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A morphism from `Lᘁ ⊗ J` to the unit is the evaluation after a morphism `J ⟶ L`. -/
theorem eq_whiskerLeft_comp_evaluation {L J : C} (f : (Lᘁ : C) ⊗ J ⟶ 𝟙_ C) :
    f = (Lᘁ : C) ◁ (𝟙 _ ⊗≫ η_ L (Lᘁ : C) ▷ J ⊗≫ L ◁ f ⊗≫ 𝟙 L) ≫ ε_ L (Lᘁ : C) := by
  symm
  calc
    _ = 𝟙 _ ⊗≫ (Lᘁ : C) ◁ η_ L (Lᘁ : C) ▷ J ⊗≫
        (((Lᘁ : C) ⊗ L) ◁ f ≫ ε_ L (Lᘁ : C) ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ ((Lᘁ : C) ◁ η_ L (Lᘁ : C) ⊗≫ ε_ L (Lᘁ : C) ▷ (Lᘁ : C)) ▷ J ⊗≫ f ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = _ := by rw [coevaluation_evaluation'']; monoidal

namespace DrinfeldCenter

/-- Crossing out of the closed loop of `A` and then past `B`. -/
theorem rightPartialTrace_whiskerRight_β [PivotalCategory C] (Z : DrinfeldCenter C) {V W A B : C}
    (G : V ⊗ A ⟶ A ⊗ W) (g : W ⟶ Z.1) :
    rightPartialTrace A (G ≫ A ◁ g ≫ (Z.2.β A).inv) ▷ B ≫ (Z.2.β B).hom =
      𝟙 _ ⊗≫ V ◁ η_ A (Aᘁ : C) ▷ B ⊗≫ G ▷ ((Aᘁ : C) ⊗ B) ⊗≫
        A ◁ (g ▷ ((Aᘁ : C) ⊗ B) ≫ (Z.2.β ((Aᘁ : C) ⊗ B)).hom) ⊗≫
          pivotalEvaluation A ▷ (B ⊗ Z.1) ⊗≫ 𝟙 _ := by
  have key : ∀ {T B' : C} (f : A ⊗ T ⟶ B'),
      (Z.2.β A).inv ▷ T ≫ (α_ Z.1 A T).hom ≫ Z.1 ◁ f ≫ (Z.2.β B').hom =
        (α_ A Z.1 T).hom ≫ A ◁ (Z.2.β T).hom ≫ (α_ A T Z.1).inv ≫ f ▷ Z.1 := fun {T B'} f => by
    rw [Z.2.naturality f, Z.2.monoidal]
    simp
  calc
    _ = 𝟙 _ ⊗≫ V ◁ η_ A (Aᘁ : C) ▷ B ⊗≫ G ▷ ((Aᘁ : C) ⊗ B) ⊗≫
        (A ◁ g) ▷ ((Aᘁ : C) ⊗ B) ⊗≫
        ((Z.2.β A).inv ▷ ((Aᘁ : C) ⊗ B) ≫ (α_ Z.1 A ((Aᘁ : C) ⊗ B)).hom ≫
          Z.1 ◁ ((α_ A (Aᘁ : C) B).inv ≫ pivotalEvaluation A ▷ B ≫ (λ_ B).hom) ≫
            (Z.2.β B).hom) := by
      rw [rightPartialTrace_eq]; monoidal
    _ = _ := by rw [key]; monoidal

variable {k : Type*} [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [PivotalCategory C] {ι : Type w} [Fintype ι] {s : ι → C}
  (h : IsSplittingFamily k s) {u : ι} (e : s u ≅ 𝟙_ C) (δ : ι → k) (X : C)

omit [MonoidalLinear k C] [PivotalCategory C] in
/-- The crossing through the unit at the dual of one member next to another vanishes. -/
theorem unitSwap_rightDual_tensor_of_ne {l j : ι} (hlj : l ≠ j) :
    unitSwap h e X (((s l)ᘁ : C) ⊗ s j) = 0 :=
  Finset.sum_eq_zero fun b _ => by
    have h0 : h.proj (((s l)ᘁ : C) ⊗ s j) u b ≫ e.hom = 0 := by
      rw [eq_whiskerLeft_comp_evaluation (h.proj _ u b ≫ e.hom),
        h.eq_zero j l hlj.symm (𝟙 _ ⊗≫ _ ⊗≫ _ ⊗≫ 𝟙 _), MonoidalPreadditive.whiskerLeft_zero,
        Limits.zero_comp]
    simp [crossUnit, h0]

variable (hδ : ∀ i, rightQuantumTrace (PivotalCategory.pivotalIso (s i)).inv = δ i • 𝟙 (𝟙_ C))
  (hδ0 : ∀ i, δ i ≠ 0)
include hδ hδ0

/-- The crossing through the unit at the dual of a member next to the member itself. -/
theorem unitSwap_rightDual_tensor_self (j : ι) :
    unitSwap h e X (((s j)ᘁ : C) ⊗ s j) =
      (δ j)⁻¹ • crossUnit X (pivotalCoevaluation (s j)) (ε_ (s j) ((s j)ᘁ : C)) := by
  set A : C := ((s j)ᘁ : C) ⊗ s j
  choose c hc using fun b => h.exists_smul j (𝟙 _ ⊗≫ η_ (s j) ((s j)ᘁ : C) ▷ s j ⊗≫
    s j ◁ (h.proj A u b ≫ e.hom) ⊗≫ 𝟙 (s j))
  have hp : ∀ b, h.proj A u b ≫ e.hom = c b • ε_ (s j) ((s j)ᘁ : C) := fun b => by
    rw [eq_whiskerLeft_comp_evaluation (h.proj A u b ≫ e.hom), hc]
    simp
  have hr : ∀ b, (e.hom ≫ pivotalCoevaluation (s j)) ≫ h.proj A u b = (c b * δ j) • 𝟙 (s u) :=
    fun b => by
      rw [← cancel_mono e.hom, Category.assoc, Category.assoc, hp, Linear.comp_smul,
        show pivotalCoevaluation (s j) ≫ ε_ (s j) ((s j)ᘁ : C) = δ j • 𝟙 (𝟙_ C) by
          rw [← hδ j]; simp [pivotalCoevaluation, rightQuantumTrace]]
      simp [smul_smul]
  have hsum : e.hom ≫ pivotalCoevaluation (s j) = δ j • ∑ b, c b • h.incl A u b := by
    refine (h.eq_sum_incl _).trans (Eq.trans ?_ Finset.smul_sum.symm)
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hr, Linear.smul_comp, Category.id_comp, smul_smul, mul_comm]
  have hinv : ∑ b, c b • h.incl A u b = (δ j)⁻¹ • (e.hom ≫ pivotalCoevaluation (s j)) := by
    rw [hsum, inv_smul_smul₀ (hδ0 j)]
  calc
    _ = crossUnit X (e.inv ≫ ∑ b, c b • h.incl A u b) (ε_ (s j) ((s j)ᘁ : C)) := by
      refine (Finset.sum_congr rfl fun b _ => congrArg _ (hp b)).trans ?_
      simp only [← crossUnitHom_apply (k := k), map_smul, Preadditive.comp_sum, map_sum,
        LinearMap.sum_apply, Linear.comp_smul, LinearMap.smul_apply]
      rfl
    _ = _ := by
      rw [hinv, ← crossUnitHom_apply (k := k), ← crossUnitHom_apply (k := k), Linear.comp_smul,
        Iso.inv_hom_id_assoc, map_smul, LinearMap.smul_apply]

omit hδ hδ0

variable (s) {X} in
/-- The loop components of a morphism into an induced object. -/
def loopsOf {V : C} {Y : DrinfeldCenter C} (p : Y.1 ⟶ X) (m : V ⟶ Y.1) : Loops s V X :=
  fun l => δ l • (m ▷ s l ≫ (Y.2.β (s l)).hom ≫ s l ◁ p)

namespace IsInduced

variable {h e δ X} {V : C} {Y : DrinfeldCenter C} {i : X ⟶ Y.1} {p : Y.1 ⟶ X}
  (H : IsInduced h e (fun l => PivotalCategory.pivotalIso (s l)) δ X Y i p)
include H

/-- Closing the loop components of a morphism gives it back. -/
theorem loopsAct_loopsOf (m : V ⟶ Y.1) : loopsAct Y (loopsOf s δ p m) i = m := by
  have hav := H.average_eq_id
  simp only [average, loopVia_pivotalIso] at hav
  conv_rhs => rw [← Category.comp_id m, ← hav]
  simp only [loopsAct, loopsOf, Linear.smul_comp, rightPartialTrace_smul, Preadditive.comp_sum,
    Linear.comp_smul]
  refine Finset.sum_congr rfl fun l _ => congrArg _ ?_
  rw [Category.assoc, Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc]
  simpa [conjBraiding] using rightPartialTrace_naturality m
    ((Y.2.β (s l)).hom ≫ s l ◁ (p ≫ i) ≫ (Y.2.β (s l)).inv) (𝟙 Y.1)

include hδ hδ0

/-- The loop components of a closed family are the family. -/
theorem loopsOf_loopsAct (G : Loops s V X) :
    loopsOf s δ p (loopsAct Y G i) = G := by
  funext j
  have hl : ∀ l, rightPartialTrace (s l) (G l ≫ s l ◁ i ≫ (Y.2.β (s l)).inv) ▷ s j ≫
      (Y.2.β (s j)).hom ≫ s j ◁ p =
        𝟙 _ ⊗≫ V ◁ η_ (s l) ((s l)ᘁ : C) ▷ s j ⊗≫ G l ▷ (((s l)ᘁ : C) ⊗ s j) ⊗≫
          s l ◁ unitSwap h e X (((s l)ᘁ : C) ⊗ s j) ⊗≫
            pivotalEvaluation (s l) ▷ (s j ⊗ X) ⊗≫ 𝟙 _ := fun l => by
    rw [reassoc_of% (rightPartialTrace_whiskerRight_β Y (G l) i)]
    rw [← H.braiding]
    calc
      _ = 𝟙 _ ⊗≫ V ◁ η_ (s l) ((s l)ᘁ : C) ▷ s j ⊗≫ G l ▷ (((s l)ᘁ : C) ⊗ s j) ⊗≫
          s l ◁ (i ▷ (((s l)ᘁ : C) ⊗ s j) ≫ (Y.2.β (((s l)ᘁ : C) ⊗ s j)).hom) ⊗≫
          (pivotalEvaluation (s l) ▷ (s j ⊗ Y.1) ≫ 𝟙_ C ◁ (s j ◁ p)) ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by rw [← whisker_exchange]; monoidal
  simp only [loopsOf, loopsAct, sum_whiskerRight, Preadditive.sum_comp, hl]
  rw [Finset.sum_eq_single j]
  · rw [unitSwap_rightDual_tensor_self h e δ X hδ hδ0 j]
    have hzz : 𝟙 _ ⊗≫ V ◁ η_ (s j) ((s j)ᘁ : C) ▷ s j ⊗≫ G j ▷ (((s j)ᘁ : C) ⊗ s j) ⊗≫
        s j ◁ crossUnit X (pivotalCoevaluation (s j)) (ε_ (s j) ((s j)ᘁ : C)) ⊗≫
          pivotalEvaluation (s j) ▷ (s j ⊗ X) ⊗≫ 𝟙 _ = G j := by
      calc
        _ = 𝟙 _ ⊗≫ V ◁ η_ (s j) ((s j)ᘁ : C) ▷ s j ⊗≫
            (G j ▷ (((s j)ᘁ : C) ⊗ s j) ≫ (s j ⊗ X) ◁ ε_ (s j) ((s j)ᘁ : C)) ⊗≫
            (s j ◁ coevalVia (PivotalCategory.pivotalIso (s j)) ⊗≫
              evalVia (PivotalCategory.pivotalIso (s j)) ▷ s j) ▷ X ⊗≫ 𝟙 _ := by
          dsimp only [crossUnit, pivotalCoevaluation, pivotalEvaluation, coevalVia, evalVia]
          monoidal
        _ = 𝟙 _ ⊗≫ V ◁ (η_ (s j) ((s j)ᘁ : C) ▷ s j ⊗≫ s j ◁ ε_ (s j) ((s j)ᘁ : C)) ⊗≫
            G j ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange, evalVia_zigzag]; monoidal
        _ = _ := by rw [evaluation_coevaluation'']; monoidal
    simp only [monoidalComp, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul,
      smul_smul, mul_inv_cancel₀ (hδ0 j), one_smul] at hzz ⊢
    exact hzz
  · intro l _ hlj
    simp [unitSwap_rightDual_tensor_of_ne h e X hlj, monoidalComp]
  · simp

/-- Closing loops around the embedding identifies the families of loop components with the
morphisms into an induced object. -/
def loopsEquiv (V : C) : Loops s V X ≃ₗ[k] (V ⟶ Y.1) where
  toFun G := loopsAct Y G i
  map_add' G G' := loopsAct_add Y G G' i
  map_smul' c G := loopsAct_smul Y c G i
  invFun := loopsOf s δ p
  left_inv := H.loopsOf_loopsAct hδ hδ0
  right_inv := H.loopsAct_loopsOf

end IsInduced

end DrinfeldCenter

end Canon
