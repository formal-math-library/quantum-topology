/-
The loop along a leg is the transpose of the twist for the pairing.
-/
import Canon.Lemmas.TensorCat.STransformIso
import Canon.Lyubashenko.Proofs.MappingClass.BraidLeft

/-!
# Transposes

Let `μ` insert the integral twisted back and `N` be the twist of `F`. For the pairing, each
of `μ` and `N` is the transpose of the other on both sides.

## Main results

* `Lyubashenko.MappingClass.insert_whiskerRight_pairing`: `ω(μ x, y) = ω(x, N y)`.
* `Lyubashenko.MappingClass.whiskerLeft_insert_pairing`: `ω(x, μ y) = ω(N x, y)`.
-/

universe v u

namespace Lyubashenko.MappingClass

open CategoryTheory MonoidalCategory BraidedCategory TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]
  {θ : 𝟭 C ≅ 𝟭 C} {F : C} {i : ∀ L : C, L ⊗ (ᘁL : C) ⟶ F} {ω : F ⊗ F ⟶ 𝟙_ C}
  {m : F ⊗ F ⟶ F} {N : F ≅ F} {e : F ⟶ 𝟙_ C} {Λ : 𝟙_ C ⟶ F}
  (hi : IsLegFamily i) (hθ : IsRibbon θ)
  (hω : ∀ X Y : C, (i X ⊗ₘ i Y) ≫ ω = coendPairingTangle X Y) (hm : IsLegMul i m)
  (hN : ∀ L : C, i L ≫ N.hom = θ.hom.app L ▷ (ᘁL : C) ≫ i L)
  (hN' : ∀ L : C, i L ≫ N.inv = θ.inv.app L ▷ (ᘁL : C) ≫ i L)
  (he : ∀ X : C, i X ≫ e = ε_ (ᘁX : C) X) (hΛ : IsTwoSidedIntegral m e Λ)
  (hd : Λ ≫ N.inv ≫ e = 𝟙 (𝟙_ C))

include hi hθ hω hm hN' he hΛ hd in
/-- The element `Λ N⁻¹` pairs on the left to the form of the twist. -/
theorem loop_left : (λ_ F).inv ≫ (Λ ≫ N.inv) ▷ F ≫ ω = N.hom ≫ e := by
  have h := congrArg (fun x => (λ_ F).inv ≫ Λ ▷ F ≫ x) (hi.mul_comp_inv_twist hθ hω hm he hN')
  rw [reassoc_of% hΛ.1, hd, Category.comp_id] at h
  rw [← cancel_epi N.inv, Iso.inv_hom_id_assoc, h, MonoidalCategory.tensorHom_def, Category.assoc,
    leftUnitor_inv_naturality_assoc, comp_whiskerRight, Category.assoc, whisker_exchange_assoc,
    whisker_exchange_assoc]

include hi hθ hω hm hN hN' he hΛ hd in
/-- **The first transpose**: `ω(μ x, y) = ω(x, N y)`. -/
theorem insert_whiskerRight_pairing {Δ : F ⟶ F ⊗ F}
    (hΔ : ∀ X : C, i X ≫ Δ = coendComulLeg X ≫ (i X ⊗ₘ i X)) :
    insert m (Λ ≫ N.inv) ▷ F ≫ ω = F ◁ N.hom ≫ ω := by
  obtain ⟨t, ht⟩ : ∃ t : ∀ X : C, X ⟶ X, t = fun X => θ.hom.app X := ⟨_, rfl⟩
  have hN0 : ∀ X : C, i X ≫ N.hom = t X ▷ (ᘁX : C) ≫ i X := fun X => by rw [ht]; exact hN X
  have hcon : Δ ≫ (N.hom ≫ e) ▷ F ≫ (λ_ F).hom = N.hom := by
    refine hi.hom_ext fun X => ?_
    have hL : (i X ⊗ₘ i X) ≫ (N.hom ≫ e) ▷ F ≫ (λ_ F).hom =
        (t X ▷ (ᘁX : C) ≫ ε_ (ᘁX : C) X) ▷ (X ⊗ (ᘁX : C)) ≫ (λ_ _).hom ≫ i X := by
      rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, reassoc_of% hN0 X, he,
        Category.comp_id, MonoidalCategory.tensorHom_def, Category.assoc, leftUnitor_naturality]
    rw [reassoc_of% hΔ X, hL, hN0, reassoc_of% coendComulLeg_evaluate_left (t X)]
  calc insert m (Λ ≫ N.inv) ▷ F ≫ ω
      = 𝟙 _ ⊗≫ (F ◁ (Λ ≫ N.inv)) ▷ F ≫ ((α_ F F F).hom ≫
          F ◁ (F ◁ Δ ≫ (α_ F F F).inv ≫ ω ▷ F ≫ (λ_ F).hom) ≫ ω) := by
        rw [← hi.pairing_mul hω hm hΔ, insert]
        simp only [monoidalComp]; monoidal
    _ = 𝟙 _ ⊗≫ F ◁ ((Λ ≫ N.inv) ▷ F ≫ F ◁ Δ) ⊗≫ F ◁ (ω ▷ F ≫ (λ_ F).hom) ≫ ω := by
        monoidal
    _ = 𝟙 _ ⊗≫ F ◁ (Δ ≫ ((λ_ F).inv ≫ (Λ ≫ N.inv) ▷ F ≫ ω) ▷ F ≫ (λ_ F).hom) ≫ ω := by
        rw [← whisker_exchange]; monoidal
    _ = _ := by
        rw [loop_left hi hθ hω hm hN' he hΛ hd, hcon]; monoidal

include hi hθ hω hm hN hN' he hΛ hd in
/-- The loop of framing `-1` linked with a dual strand is its twist. -/
theorem loop_strand {X : C} {L : (ᘁX : C) ⊗ F ⟶ (ᘁX : C) ⊗ F}
    (hM : ∀ A : C, (ᘁX : C) ◁ i A ≫ L =
      𝟙 _ ⊗≫ ((β_ (ᘁX : C) A).hom ≫ (β_ A (ᘁX : C)).hom) ▷ (ᘁA : C) ⊗≫ (ᘁX : C) ◁ i A) :
    (ρ_ _).inv ≫ (ᘁX : C) ◁ (Λ ≫ N.inv) ≫ L ≫ (ᘁX : C) ◁ e ≫ (ρ_ _).hom =
      θ.hom.app (ᘁX : C) := by
  revert L
  set V : C := (ᘁX : C)
  intro L hM
  obtain ⟨t, ht⟩ : ∃ t : ∀ X : C, X ⟶ X, t = fun X => θ.hom.app X := ⟨_, rfl⟩
  rw [show θ.hom.app V = t V by rw [ht]]
  have hN0 : i X ≫ N.hom = t X ▷ V ≫ i X := by rw [ht]; exact hN X
  have key : i X ▷ F ≫ ω = 𝟙 _ ⊗≫ X ◁ (L ≫ V ◁ e ≫ (ρ_ V).hom) ≫ ε_ V X := by
    refine hi.left_hom_ext fun A => ?_
    calc (X ⊗ V) ◁ i A ≫ i X ▷ F ≫ ω = coendPairingTangle X A := by
          rw [← hω, MonoidalCategory.tensorHom_def', Category.assoc]
      _ = 𝟙 _ ⊗≫ X ◁ (𝟙 (V ⊗ (A ⊗ (ᘁA : C))) ⊗≫
            ((β_ V A).hom ≫ (β_ A V).hom) ▷ (ᘁA : C) ⊗≫ V ◁ (i A ≫ e) ≫ (ρ_ V).hom) ≫
              ε_ V X := by
          rw [he]
          simp only [coendPairingTangle, monoidalComp, MonoidalCategory.tensorHom_def', V]
          monoidal
      _ = 𝟙 _ ⊗≫ X ◁ (V ◁ i A ≫ L ≫ V ◁ e ≫ (ρ_ V).hom) ≫ ε_ V X := by
          rw [reassoc_of% hM A]
          simp only [monoidalComp, MonoidalCategory.whiskerLeft_comp, Category.assoc, V]
      _ = _ := by simp only [monoidalComp, V]; monoidal
  apply hom_ext_whiskerLeft_comp_evaluation
  calc X ◁ ((ρ_ V).inv ≫ V ◁ (Λ ≫ N.inv) ≫ L ≫ V ◁ e ≫ (ρ_ V).hom) ≫ ε_ V X
      = (ρ_ _).inv ≫ (X ⊗ V) ◁ (Λ ≫ N.inv) ≫ i X ▷ F ≫ ω := by
        rw [key]; simp only [monoidalComp, V]; monoidal
    _ = i X ≫ (ρ_ F).inv ≫ F ◁ (Λ ≫ N.inv) ≫ ω := by
        rw [whisker_exchange_assoc, ← rightUnitor_inv_naturality_assoc]
    _ = t X ▷ V ≫ ε_ V X := by
        rw [hi.loop_inv_twist hθ hω hm he hN' hΛ.2, hd, Category.comp_id, reassoc_of% hN0, he]
    _ = _ := by
        subst ht; exact hθ.app_whiskerRight_comp_evaluation _ _

include hθ hω hm hN hN' he hΛ hd in
/-- **The second transpose**: `ω(x, μ y) = ω(N x, y)`. -/
theorem whiskerLeft_insert_pairing (H : HasStrandTwists θ i) :
    F ◁ insert m (Λ ≫ N.inv) ≫ ω = N.hom ▷ F ≫ ω := by
  have hi := H.toIsLegFamily
  refine hi.pair_hom_ext fun X Y => ?_
  set V : C := (ᘁX : C)
  set W : C := (ᘁY : C)
  set P := X ⊗ V
  obtain ⟨L, hM⟩ : ∃ L : V ⊗ F ⟶ V ⊗ F, ∀ A : C, V ◁ i A ≫ L =
      𝟙 _ ⊗≫ ((β_ V A).hom ≫ (β_ A V).hom) ▷ (ᘁA : C) ⊗≫ V ◁ i A := by
    obtain ⟨L, hL, -⟩ := exists_monodromy H hθ hN hN' V
    exact ⟨L.hom, hL⟩
  obtain ⟨t, ht⟩ : ∃ t : ∀ X : C, X ⟶ X, t = fun X => θ.hom.app X := ⟨_, rfl⟩
  have htd : t X ▷ V ≫ ε_ V X = X ◁ t V ≫ ε_ V X := by
    subst ht; exact hθ.app_whiskerRight_comp_evaluation _ _ |>.trans rfl
  have hN0 : i X ≫ N.hom = t X ▷ V ≫ i X := by rw [ht]; exact hN X
  have hk : (ρ_ V).inv ≫ V ◁ (Λ ≫ N.inv) ≫ L ≫ V ◁ e ≫ (ρ_ V).hom = t V := by
    rw [ht]; exact loop_strand hi hθ hω hm hN hN' he hΛ hd hM
  set M := (β_ V Y).hom ≫ (β_ Y V).hom with hMdef
  let G : (V ⊗ Y) ⊗ F ⟶ V ⊗ Y := (β_ V Y).hom ▷ F ≫ (α_ Y V F).hom ≫
    Y ◁ (L ≫ V ◁ e ≫ (ρ_ V).hom) ≫ (β_ V Y).inv ≫ M
  have hΦ : P ◁ insertMap i m Y ≫ i X ▷ F ≫ ω =
      𝟙 _ ⊗≫ X ◁ (G ▷ W) ⊗≫ X ◁ (V ◁ ε_ W Y ≫ (ρ_ V).hom) ≫ ε_ V X := by
    rw [← cancel_epi (α_ P (Y ⊗ F) W).hom, ← cancel_epi ((α_ P Y F).hom ▷ W)]
    apply (tensorRightHomEquiv _ W Y (𝟙_ C)).injective
    refine hi.left_hom_ext fun A => ?_
    apply (tensorRightHomEquiv _ W Y (𝟙_ C)).symm.injective
    rw [tensorRightHomEquiv_symm_naturality, tensorRightHomEquiv_symm_naturality,
      Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    calc _ = 𝟙 _ ⊗≫ P ◁ ((Y ◁ i A) ▷ W ≫ insertMap i m Y) ≫ i X ▷ F ≫ ω := by
          simp only [monoidalComp, P]; monoidal
      _ = 𝟙 _ ⊗≫ P ◁ ((Y ⊗ A) ◁ (leftDualTensorIso Y A).inv) ≫ coendPairingTangle X (Y ⊗ A) := by
          rw [leg_insertMap hm, nest, ← hω, MonoidalCategory.tensorHom_def', Category.assoc]
          simp only [monoidalComp, MonoidalCategory.whiskerLeft_comp, Category.assoc, P, V, W]
          monoidal
      _ = 𝟙 _ ⊗≫ X ◁ (((V ⊗ (Y ⊗ A)) ◁ (leftDualTensorIso Y A).inv) ≫
            ((β_ V (Y ⊗ A)).hom ≫ (β_ (Y ⊗ A) V).hom) ▷ (ᘁ(Y ⊗ A) : C)) ⊗≫
            X ◁ (V ◁ ε_ (ᘁ(Y ⊗ A) : C) (Y ⊗ A) ≫ (ρ_ V).hom) ≫ ε_ V X := by
          simp only [coendPairingTangle, monoidalComp, MonoidalCategory.tensorHom_def', P, V, W]
          monoidal
      _ = 𝟙 _ ⊗≫ X ◁ (((β_ V (Y ⊗ A)).hom ≫ (β_ (Y ⊗ A) V).hom) ▷ ((ᘁA : C) ⊗ W)) ⊗≫
            X ◁ (V ◁ ((Y ⊗ A) ◁ (leftDualTensorIso Y A).inv ≫
              ε_ (ᘁ(Y ⊗ A) : C) (Y ⊗ A)) ≫ (ρ_ V).hom) ≫ ε_ V X := by
          rw [whisker_exchange]
          simp only [monoidalComp, P, V, W]
          monoidal
      _ = 𝟙 _ ⊗≫ X ◁ (((β_ V Y).hom ▷ A ⊗≫ Y ◁ ((β_ V A).hom ≫ (β_ A V).hom) ⊗≫
            (β_ Y V).hom ▷ A) ▷ ((ᘁA : C) ⊗ W)) ⊗≫
            X ◁ ((V ⊗ Y) ◁ ε_ (ᘁA : C) A) ▷ W ⊗≫
            X ◁ (V ◁ ε_ W Y ≫ (ρ_ V).hom) ≫ ε_ V X := by
          rw [leftDualTensorIso_inv_comp_evaluation, braiding_tensor_right_hom,
            braiding_tensor_left_hom]
          simp only [monoidalComp, P, V, W]
          monoidal
      _ = 𝟙 _ ⊗≫ X ◁ ((β_ V Y).hom ▷ A ▷ ((ᘁA : C) ⊗ W)) ⊗≫
            X ◁ (Y ◁ (((β_ V A).hom ≫ (β_ A V).hom))) ▷ ((ᘁA : C) ⊗ W) ⊗≫
            X ◁ (((β_ Y V).hom ▷ (A ⊗ (ᘁA : C)) ≫ (V ⊗ Y) ◁ ε_ (ᘁA : C) A)) ▷ W ⊗≫
            X ◁ (V ◁ ε_ W Y ≫ (ρ_ V).hom) ≫ ε_ V X := by
          simp only [monoidalComp, P, V, W]; monoidal
      _ = 𝟙 _ ⊗≫ X ◁ ((β_ V Y).hom ▷ (A ⊗ (ᘁA : C))) ▷ W ⊗≫
            X ◁ (Y ◁ (𝟙 (V ⊗ (A ⊗ (ᘁA : C))) ⊗≫ ((β_ V A).hom ≫ (β_ A V).hom) ▷ (ᘁA : C) ⊗≫
              V ◁ (i A ≫ e) ≫ (ρ_ V).hom)) ▷ W ⊗≫
            X ◁ (β_ Y V).hom ▷ W ⊗≫
            X ◁ (V ◁ ε_ W Y ≫ (ρ_ V).hom) ≫ ε_ V X := by
          rw [he, ← whisker_exchange]
          simp only [monoidalComp, P, V, W]; monoidal
      _ = 𝟙 _ ⊗≫ X ◁ ((β_ V Y).hom ▷ (A ⊗ (ᘁA : C))) ▷ W ⊗≫
            X ◁ (Y ◁ (V ◁ i A ≫ L ≫ V ◁ e ≫ (ρ_ V).hom)) ▷ W ⊗≫
            X ◁ ((β_ V Y).inv ≫ M) ▷ W ⊗≫
            X ◁ (V ◁ ε_ W Y ≫ (ρ_ V).hom) ≫ ε_ V X := by
          rw [reassoc_of% hM A, hMdef, Iso.inv_hom_id_assoc]
          simp only [monoidalComp, P, V, W]; monoidal
      _ = 𝟙 _ ⊗≫ X ◁ ((β_ V Y).hom ▷ (A ⊗ (ᘁA : C)) ≫ (Y ⊗ V) ◁ i A) ▷ W ⊗≫
            X ◁ (Y ◁ (L ≫ V ◁ e ≫ (ρ_ V).hom)) ▷ W ⊗≫
            X ◁ ((β_ V Y).inv ≫ M) ▷ W ⊗≫
            X ◁ (V ◁ ε_ W Y ≫ (ρ_ V).hom) ≫ ε_ V X := by
          simp only [monoidalComp, P, V, W]; monoidal
      _ = _ := by
          rw [← whisker_exchange]
          simp only [G, monoidalComp, P, V, W]; monoidal
  have hG : (ρ_ (V ⊗ Y)).inv ≫ (V ⊗ Y) ◁ (Λ ≫ N.inv) ≫ G = t V ▷ Y ≫ M := by
    calc _ = 𝟙 _ ⊗≫ ((β_ V Y).hom ≫ Y ◁ ((ρ_ V).inv ≫ V ◁ (Λ ≫ N.inv) ≫ L ≫ V ◁ e ≫
          (ρ_ V).hom)) ≫ (β_ V Y).inv ≫ M := by
          simp only [G]
          rw [whisker_exchange_assoc]
          simp only [monoidalComp]; monoidal
      _ = _ := by
          rw [hk, ← braiding_naturality_left]; simp [monoidalComp]
  calc (i X ⊗ₘ i Y) ≫ F ◁ insert m (Λ ≫ N.inv) ≫ ω
      = P ◁ (((ρ_ Y).inv ≫ Y ◁ (Λ ≫ N.inv)) ▷ W) ≫ (P ◁ insertMap i m Y ≫ i X ▷ F ≫ ω) := by
        rw [MonoidalCategory.tensorHom_def', Category.assoc, ← whisker_exchange_assoc,
          ← MonoidalCategory.whiskerLeft_comp_assoc, leg_insert hi hm,
          MonoidalCategory.whiskerLeft_comp_assoc]
    _ = 𝟙 _ ⊗≫ X ◁ (((ρ_ (V ⊗ Y)).inv ≫ (V ⊗ Y) ◁ (Λ ≫ N.inv) ≫ G) ▷ W) ⊗≫
          X ◁ (V ◁ ε_ W Y ≫ (ρ_ V).hom) ≫ ε_ V X := by
        rw [hΦ]; simp only [monoidalComp, P, V, W]; monoidal
    _ = 𝟙 _ ⊗≫ X ◁ (t V ▷ Y ≫ M) ▷ W ⊗≫ X ◁ (V ◁ ε_ W Y ≫ (ρ_ V).hom) ≫ ε_ V X := by
        rw [hG]
    _ = 𝟙 _ ⊗≫ X ◁ (M ≫ t V ▷ Y) ▷ W ⊗≫ X ◁ (V ◁ ε_ W Y ≫ (ρ_ V).hom) ≫ ε_ V X := by
        simp only [hMdef, Category.assoc, braiding_naturality_left_assoc,
          braiding_naturality_right]
    _ = 𝟙 _ ⊗≫ X ◁ M ▷ W ⊗≫ X ◁ (t V ▷ (Y ⊗ W) ≫ V ◁ ε_ W Y) ⊗≫ ε_ V X := by
        simp only [monoidalComp]; monoidal
    _ = 𝟙 _ ⊗≫ X ◁ M ▷ W ⊗≫ X ◁ V ◁ ε_ W Y ⊗≫ (X ◁ t V ≫ ε_ V X) := by
        rw [← whisker_exchange]; simp only [monoidalComp]; monoidal
    _ = 𝟙 _ ⊗≫ ((X ◁ (M ▷ W) ⊗≫ X ◁ V ◁ ε_ W Y ⊗≫ 𝟙 (X ⊗ V)) ≫ t X ▷ V) ⊗≫ ε_ V X := by
        rw [← htd]; simp only [monoidalComp]; monoidal
    _ = (t X ▷ V) ▷ (Y ⊗ W) ≫ coendPairingTangle X Y := by
        calc _ = 𝟙 _ ⊗≫ (X ◁ ((M ▷ W) ⊗≫ V ◁ ε_ W Y ⊗≫ 𝟙 V) ≫ t X ▷ V) ⊗≫ ε_ V X := by
              simp only [monoidalComp]; monoidal
          _ = _ := by
              rw [whisker_exchange]
              simp only [coendPairingTangle, monoidalComp, MonoidalCategory.tensorHom_def', hMdef,
                V, W]
              monoidal
    _ = _ := by
        rw [← hω, ← tensorHom_id (t X ▷ V), tensorHom_comp_tensorHom_assoc, ← hN0,
          Category.id_comp, ← tensorHom_id N.hom F, tensorHom_comp_tensorHom_assoc,
          Category.comp_id]

end Lyubashenko.MappingClass
