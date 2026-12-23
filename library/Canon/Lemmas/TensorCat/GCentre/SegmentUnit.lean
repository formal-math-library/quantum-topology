/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.TensorCat.GCentre.InductionAdjoint
import Canon.Lemmas.TensorCat.GCentre.SegmentCrossing
import Canon.Lemmas.TensorCat.GCentre.SegmentDual

/-!
# Morphisms to and from crossed induced objects

The canonical morphism of an object to its induction, pushed by an object of degree `g`, is the
inclusion of a part of the induced object of degree `g`. So a crossed morphism from or to an induced
object is determined on the parts of the crossed object by the morphism and by its crossing.

## Main results

* `Grading.GCentre.indUnit_segHom`, `Grading.GCentre.indUnit_segInv`: the canonical morphism,
  pushed.
* `Grading.GCentre.segIota_comp_of_isOver`: crossed morphisms from an induced object.
* `Grading.GCentre.segIota_comp_rightMate`: the mates of crossed morphisms to an induced object.
-/

universe w w' v u

noncomputable section

namespace TensorCat.Grading.GCentre

open CategoryTheory CategoryTheory.Limits MonoidalCategory CategoryTheory.Semisimple
open CenterInduction Pivotal

/-- The mate of a coevaluation is an evaluation. -/
theorem rightMate_coevaluation {D : Type u} [Category.{v} D] [MonoidalCategory D] (Z U U' : D)
    [ExactPairing Z U] [ExactPairing U U'] :
    rightMate (𝟙_ D) (𝟙_ D) (Z ⊗ U) (U' ⊗ U) (η_ Z U) = ε_ U U' := by
  symm
  apply eq_rightMate_of_evaluation
  rw [ExactPairing.tensor_evaluation, show ε_ (𝟙_ D) (𝟙_ D) = (ρ_ (𝟙_ D)).hom from rfl]
  symm
  calc _ = 𝟙 _ ⊗≫ U' ◁ (U ◁ η_ Z U ⊗≫ ε_ Z U ▷ U) ⊗≫ ε_ U U' ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [ExactPairing.coevaluation_evaluation'']; monoidal

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] {γ : Grading G C}

section Unit

variable {g a : G} {n m : ℕ} {S : Fin n → C} {S₁ : Fin m → C}
  (h₁ : γ.IsRepresentativeSimples k 1 S₁) (hS : γ.IsRepresentativeSimples k a S) (W : C)
  [HasBiproduct (summand S₁ (duals S₁) W)] [HasBiproduct (summand S (duals S) W)]

/-- The canonical morphism of an object, pushed. -/
theorem indUnit_segHom (Z Z' Z'' : C) [ExactPairing Z Z'] [ExactPairing Z Z'']
    (hZ : γ.component a Z) :
    indUnit h₁ W ▷ Z ≫ segHom h₁ hS W Z Z'' hZ (one_mul a) =
      𝟙 _ ⊗≫ η_ Z Z' ▷ (W ⊗ Z) ⊗≫ Z ◁ segIota hS W Z hZ Z' := by
  rw [segHom_congr h₁ hS W Z Z'' Z']
  have h := segIota_segHom h₁ hS W Z Z' (𝟙_ C) (𝟙_ C) hZ (one_mul a) γ.unit_mem
  have hd := segIota_dinatural hS W (mem_mul (one_mul a) γ.unit_mem hZ) hZ (Z' ⊗ 𝟙_ C) Z'
    (λ_ Z).hom
  rw [rightMate_leftUnitor_hom] at hd
  have hd' : segIota hS W (𝟙_ C ⊗ Z) (mem_mul (one_mul a) γ.unit_mem hZ) (Z' ⊗ 𝟙_ C) =
      dmap W (ρ_ Z').hom (λ_ Z).hom ≫ segIota hS W Z hZ Z' := by
    calc _ = dmap W (ρ_ Z').hom (𝟙 _) ≫ dmap W (ρ_ Z').inv (𝟙 _) ≫
          segIota hS W (𝟙_ C ⊗ Z) (mem_mul (one_mul a) γ.unit_mem hZ) (Z' ⊗ 𝟙_ C) := by
          rw [dmap_comp_assoc, Iso.hom_inv_id, Category.comp_id, dmap_id, Category.id_comp]
      _ = _ := by rw [hd, dmap_comp_assoc, Category.comp_id, Category.id_comp]
  have hi : indUnit h₁ W = (λ_ W).inv ≫ 𝟙_ C ◁ (ρ_ W).inv ≫
      segIota h₁ W (𝟙_ C) γ.unit_mem (𝟙_ C) := rfl
  rw [hi, comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc, h, segComp, hd']
  dsimp only [pushR, dmap]
  monoidal

variable [PivotalCategoryB C]

/-- The canonical morphism of an object, pushed back. -/
theorem indUnit_segInv (Z U : C) [ExactPairing Z U] (hZ : γ.component a Z)
    (hU : γ.component g U) (he : a * g = 1) :
    U ◁ indUnit h₁ W ≫ segInv hS h₁ W U hU he =
      𝟙 _ ⊗≫ (U ⊗ W) ◁ η_ Z U ⊗≫ segIota hS W Z hZ U ▷ U := by
  rw [← segIso_inv, Iso.comp_inv_eq, segIso_hom]
  have h := segIota_segHom hS h₁ W U (Uᘁ : C) Z U hU he hZ
  have hd := segIota_dinatural h₁ W γ.unit_mem (mem_mul he hZ hU) (𝟙_ C) ((Uᘁ : C) ⊗ U) (η_ Z U)
  rw [rightMate_coevaluation] at hd
  symm
  calc _ = 𝟙 _ ⊗≫ (U ⊗ W) ◁ η_ Z U ⊗≫
          (segIota hS W Z hZ U ▷ U ≫ segHom hS h₁ W U (Uᘁ : C) hU he) := by
        monoidal
    _ = 𝟙 _ ⊗≫ η_ U (Uᘁ : C) ▷ (U ⊗ W) ⊗≫ U ◁ (dmap W (𝟙 ((Uᘁ : C) ⊗ U)) (η_ Z U) ≫
          segIota h₁ W (Z ⊗ U) (mem_mul he hZ hU) ((Uᘁ : C) ⊗ U)) := by
        rw [h, segComp]
        dsimp only [pushR, dmap]
        calc _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ ((U ⊗ W) ◁ η_ Z U) ≫ η_ U (Uᘁ : C) ▷ ((U ⊗ W) ⊗ (Z ⊗ U))) ⊗≫
              U ◁ segIota h₁ W (Z ⊗ U) (mem_mul he hZ hU) ((Uᘁ : C) ⊗ U) := by monoidal
          _ = _ := by rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (η_ U (Uᘁ : C) ▷ U ⊗≫ U ◁ ε_ U (Uᘁ : C)) ▷ W ⊗≫
          U ◁ (dmap W (𝟙 (𝟙_ C)) (𝟙 (𝟙_ C)) ≫ segIota h₁ W (𝟙_ C) γ.unit_mem (𝟙_ C)) := by
        rw [← hd]
        dsimp only [dmap]
        monoidal
    _ = _ := by
        have hi : indUnit h₁ W = (λ_ W).inv ≫ 𝟙_ C ◁ (ρ_ W).inv ≫
          segIota h₁ W (𝟙_ C) γ.unit_mem (𝟙_ C) := rfl
        rw [ExactPairing.evaluation_coevaluation'', hi]
        dsimp only [dmap]
        monoidal

end Unit

section Crossed

variable [PivotalCategoryB C] {n : G → ℕ} {R : ∀ g, Fin (n g) → C}
  (hR : ∀ g, γ.IsRepresentativeSimples k g (R g))
  [∀ g V, HasBiproduct (summand (R g) (duals (R g)) V)] (an : ∀ g, Anchor k γ g)
  (cr : ∀ (g : G) (A : γ.GCentre), Crossing γ g A) {g : G} {V : γ.GCentre} (W : C)

/-- A crossed morphism from an induced object on a part of the crossed object. -/
theorem segIota_comp_of_isOver {q : induced (hR 1) W ⟶ V}
    {h : (cr g (induced (hR 1) W)).pt ⟶ (cr g V).pt}
    (H : (cr g (induced (hR 1) W)).IsOver (cr g V) q h) (Z Z' : C) [ExactPairing Z Z']
    (hZ : γ.component g⁻¹ Z) (hZ' : γ.component g Z') :
    segIota (hR g⁻¹) W Z hZ Z' ≫ (inducedCrossingIso hR an cr g W).inv ≫ h.f =
      𝟙 _ ⊗≫ (Z' ◁ (indUnit (hR 1) W ≫ q.f) ≫ ((cr g V).e Z' hZ').hom) ▷ Z ⊗≫
        (cr g V).pt.1 ◁ ε_ Z Z' ⊗≫ 𝟙 _ := by
  have h₁ := e_inducedCrossingIso hR an cr g W Z' hZ'
  have h₂ := indUnit_segInv (hR 1) (hR g⁻¹) W Z Z' hZ hZ' (inv_mul_cancel g)
  have h₃ : Z' ◁ (indUnit (hR 1) W ≫ q.f) ≫ ((cr g V).e Z' hZ').hom =
      (𝟙 _ ⊗≫ (Z' ⊗ W) ◁ η_ Z Z' ⊗≫ segIota (hR g⁻¹) W Z hZ Z' ▷ Z') ≫
        ((inducedCrossingIso hR an cr g W).inv ≫ h.f) ▷ Z' := by
    have key : ∀ {A B I P Q J : C} (u : A ⟶ I) (f : I ⟶ B) (e : Z' ⊗ I ⟶ P ⊗ Z')
        (e' : Z' ⊗ B ⟶ Q ⊗ Z') (h : P ⟶ Q) (i : P ≅ J), e ≫ h ▷ Z' = Z' ◁ f ≫ e' →
        Z' ◁ (u ≫ f) ≫ e' = (Z' ◁ u ≫ e ≫ i.hom ▷ Z') ≫ (i.inv ≫ h) ▷ Z' := by
      intro A B I P Q J u f e e' h i H
      rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, ← H]
      simp only [Category.assoc, ← comp_whiskerRight, Iso.hom_inv_id_assoc]
    rw [← h₂, ← h₁]
    exact key _ _ _ _ _ (inducedCrossingIso hR an cr g W) (H Z' hZ')
  rw [h₃]
  symm
  calc _ = 𝟙 _ ⊗≫ (Z' ⊗ W) ◁ (η_ Z Z' ▷ Z) ⊗≫
        ((segIota (hR g⁻¹) W Z hZ Z' ≫ (inducedCrossingIso hR an cr g W).inv ≫ h.f) ▷ (Z' ⊗ Z) ≫
          (cr g V).pt.1 ◁ ε_ Z Z') ⊗≫ 𝟙 _ := by
        monoidal
    _ = 𝟙 _ ⊗≫ (Z' ⊗ W) ◁ (η_ Z Z' ▷ Z ⊗≫ Z ◁ ε_ Z Z') ⊗≫
        (segIota (hR g⁻¹) W Z hZ Z' ≫ (inducedCrossingIso hR an cr g W).inv ≫ h.f) := by
        rw [← whisker_exchange]; monoidal
    _ = _ := by
        rw [ExactPairing.evaluation_coevaluation'']; monoidal

attribute [local instance] PivotalCategoryB.leftDualPairing summandPairing

variable (W' : C) [ExactPairing W W'] {d : ∀ g, Fin (n g) → k}
  (hd : ∀ g i, rightTrace (R g i) ((R g i)ᘁ : C) (𝟙 _) = d g i • 𝟙 _) (hd0 : ∀ g i, d g i ≠ 0)

/-- The weighted pairing of induced objects. -/
@[instance_reducible]
def indPairing (g : G) : ExactPairing (indObj (R g) (duals (R g)) W)
    (indObj (R g) (duals (R g)) W') :=
  biprodPairing (summand (R g) (duals (R g)) W) (summand (R g) (duals (R g)) W')
    (fun i => (d g i)⁻¹) fun i => inv_ne_zero (hd0 g i)

include hd in
/-- The mate of a crossed morphism to an induced object on a part of the dual induced object. -/
theorem segIota_comp_rightMate {p : V ⟶ induced (hR 1) W}
    {h : (cr g V).pt ⟶ (cr g (induced (hR 1) W)).pt}
    (H : (cr g V).IsOver (cr g (induced (hR 1) W)) p h) (N₁ N : C) [ExactPairing V.1 N₁]
    [ExactPairing (cr g V).pt.1 N] (U Z Z' : C) [ExactPairing U Z] [ExactPairing Z Z']
    (hU : γ.component g U) (hZ : γ.component g⁻¹ Z) :
    letI := indPairing W W' hd0 (R := R)
    segIota (hR g⁻¹) W' Z hZ Z' ≫ rightMate (cr g V).pt.1 N (indObj (R g⁻¹) (duals (R g⁻¹)) W)
        (indObj (R g⁻¹) (duals (R g⁻¹)) W') (h.f ≫ (inducedCrossingIso hR an cr g W).hom) =
      𝟙 _ ⊗≫ Z' ◁ ((indUnit (hR 1) W' ≫ rightMate V.1 N₁ (indObj (R 1) (duals (R 1)) W)
          (indObj (R 1) (duals (R 1)) W') p.f) ▷ Z ≫
        rightMate ((cr g V).pt.1 ⊗ U) (Z ⊗ N) (U ⊗ V.1) (N₁ ⊗ Z) ((cr g V).e U hU).inv) ⊗≫
        ε_ Z Z' ▷ N ⊗≫ 𝟙 _ := by
  let _ := indPairing W W' hd0 (R := R)
  set Q := rightMate (cr g V).pt.1 N (indObj (R g⁻¹) (duals (R g⁻¹)) W)
        (indObj (R g⁻¹) (duals (R g⁻¹)) W') (h.f ≫ (inducedCrossingIso hR an cr g W).hom)
  have h₁ := e_inducedCrossingIso hR an cr g W U hU
  have h₂ := indUnit_segHom (hR 1) (hR g⁻¹) W' Z Z' (Zᘁ : C) hZ
  have hinv : segHom (hR 1) (hR g⁻¹) W' Z (Zᘁ : C) hZ (one_mul _) ≫
      segInv (hR 1) (hR g⁻¹) W' Z hZ (one_mul _) = 𝟙 _ := segHom_segInv _ _ _ _ _ _
  have hm := rightMate_segInv (hR g⁻¹) (hR 1) W W' (hd g⁻¹) (hd0 g⁻¹) (hd 1) (hd0 1) U Z hU
    (inv_mul_cancel g) hZ (one_mul _)
  have key : ∀ {A B I P J : C} (B' J' : C) [ExactPairing A N₁] [ExactPairing B B']
      [ExactPairing P N] [ExactPairing J J'] (f : A ⟶ B)
      (e : U ⊗ A ≅ P ⊗ U) (e' : U ⊗ B ⟶ I ⊗ U) (h : P ⟶ I) (i : I ⟶ J) (s : U ⊗ B ⟶ J ⊗ U),
      e.hom ≫ h ▷ U = U ◁ f ≫ e' → e' ≫ i ▷ U = s →
      Z ◁ rightMate P N J J' (h ≫ i) = rightMate (U ⊗ B) (B' ⊗ Z) (J ⊗ U) (Z ⊗ J') s ≫
        rightMate A N₁ B B' f ▷ Z ≫ rightMate (P ⊗ U) (Z ⊗ N) (U ⊗ A) (N₁ ⊗ Z) e.inv := by
    intro A B I P J B' J' _ _ _ _ f e e' h i s H hs
    have : (h ≫ i) ▷ U = e.inv ≫ U ◁ f ≫ s := by
      rw [← hs, ← reassoc_of% H, Iso.inv_hom_id_assoc, comp_whiskerRight]
    rw [← rightMate_whiskerRight (h ≫ i) U Z, this, rightMate_comp (Y' := N₁ ⊗ Z),
      rightMate_comp (Y' := B' ⊗ Z), rightMate_whiskerLeft, Category.assoc]
  have h₃ := key (A := V.1) (B := indObj (R 1) (duals (R 1)) W)
    (I := (cr g (induced (hR 1) W)).pt.1) (P := (cr g V).pt.1)
    (J := indObj (R g⁻¹) (duals (R g⁻¹)) W) (indObj (R 1) (duals (R 1)) W')
    (indObj (R g⁻¹) (duals (R g⁻¹)) W') p.f _ _ h.f
    (inducedCrossingIso hR an cr g W).hom _ (H U hU) h₁
  have h₄ : Z ◁ Q = _ := h₃.trans (congrArg (· ≫ _) hm)
  have h₅ := congrArg (indUnit (hR 1) W' ▷ Z ≫
    segHom (hR 1) (hR g⁻¹) W' Z (Zᘁ : C) hZ (one_mul _) ≫ ·) h₄
  simp only [reassoc_of% hinv] at h₅
  rw [reassoc_of% h₂] at h₅
  rw [comp_whiskerRight, Category.assoc]
  symm
  refine (congrArg (fun f => 𝟙 _ ⊗≫ Z' ◁ f ⊗≫ ε_ Z Z' ▷ N ⊗≫ 𝟙 N) h₅.symm).trans ?_
  have zig : ∀ {A B : C} (f : Z' ⊗ A ⟶ B),
      (𝟙 (Z' ⊗ A) ⊗≫ Z' ◁ (η_ Z Z' ▷ A ⊗≫ Z ◁ f) ⊗≫ ε_ Z Z' ▷ B ⊗≫ 𝟙 B) = f := by
    intro A B f
    calc _ = 𝟙 (Z' ⊗ A) ⊗≫ Z' ◁ (η_ Z Z' ▷ A) ⊗≫ ((Z' ⊗ Z) ◁ f ≫ ε_ Z Z' ▷ B) ⊗≫ 𝟙 B := by
          monoidal
      _ = 𝟙 (Z' ⊗ A) ⊗≫ (Z' ◁ η_ Z Z' ⊗≫ ε_ Z Z' ▷ Z') ▷ A ⊗≫ f := by
          rw [whisker_exchange]; monoidal
      _ = _ := by rw [ExactPairing.coevaluation_evaluation'']; monoidal
  refine Eq.trans ?_ (zig (segIota (hR g⁻¹) W' Z hZ Z' ≫ Q))
  monoidal

end Crossed

end TensorCat.Grading.GCentre

end
