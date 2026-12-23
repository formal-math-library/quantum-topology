/-
The twist forms of the coend do not vanish on the integral.
-/
import Canon.Lemmas.TensorCat.AntipodeIntegral
import Canon.Lemmas.TensorCat.BraidingTranspose

/-!
# The loops of framing `±1` of the integral

Let `N` be the automorphism `θ ⊗ X∨` of the coend of a ribbon category, `g` and `g'` the forms
`ev ∘ N` and `ev ∘ N⁻¹`, and `ω` the pairing.  Then `g'(x y) = ω(N⁻¹ x, N⁻¹ y)` and
`g(γ x y) = ω(N x, N y)`.  So, for a left integral `Λ`, the loops `ω(x, N^±1 Λ)` are the
multiples `δ± g^∓1(x)`, `δ± = g^±1(Λ)`, and neither `δ±` is zero when `ω` is non-degenerate and
`Λ` is not.

* `TensorCat.IsRibbon.leftAdjointMate_app`: the dual of a twist component.
* `TensorCat.IsDualCoend.exists_twistAuto`: the automorphism `N`.
* `TensorCat.IsDualCoend.mul_comp_inv_twist`, `TensorCat.IsDualCoend.antipode_mul_comp_twist`:
  the two forms on products.
* `TensorCat.IsDualCoend.loop_twist`, `TensorCat.IsDualCoend.loop_inv_twist`: the two loops.
* `TensorCat.IsDualCoend.integral_comp_inv_twist_ne_zero`,
  `TensorCat.IsDualCoend.integral_comp_twist_ne_zero`: `δ± ≠ 0`.
-/

universe w v u

namespace TensorCat

open CategoryTheory Limits MonoidalCategory BraidedCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

section Tangle

variable [LeftRigidCategory C]

/-- The tangle of the product is natural in both strands. -/
theorem dualCoendBraidLM_naturality {L M : C} (f : L ⟶ L) (g : M ⟶ M) :
    dualCoendBraidLM L M ≫ (f ⊗ₘ g) ▷ (ᘁ(L ⊗ M) : C) =
      (f ▷ (ᘁL : C) ⊗ₘ g ▷ (ᘁM : C)) ≫ dualCoendBraidLM L M := by
  calc _ = 𝟙 _ ⊗≫ L ◁ ((β_ (ᘁL : C) (M ⊗ (ᘁM : C))).hom ≫
          (g ▷ (ᘁM : C)) ▷ (ᘁL : C)) ⊗≫ f ▷ (M ⊗ ((ᘁM : C) ⊗ (ᘁL : C))) ⊗≫
          (L ⊗ M) ◁ (leftDualTensorIso L M).inv := by
        rw [dualCoendBraidLM, Category.assoc, Category.assoc, Category.assoc, Category.assoc,
          whisker_exchange, MonoidalCategory.tensorHom_def']
        monoidal
    _ = 𝟙 _ ⊗≫ L ◁ (ᘁL : C) ◁ (g ▷ (ᘁM : C)) ⊗≫
          (L ◁ (β_ (ᘁL : C) (M ⊗ (ᘁM : C))).hom ≫ f ▷ ((M ⊗ (ᘁM : C)) ⊗ (ᘁL : C))) ⊗≫
          (L ⊗ M) ◁ (leftDualTensorIso L M).inv := by
        rw [← braiding_naturality_right]; monoidal
    _ = _ := by
        rw [whisker_exchange, dualCoendBraidLM, MonoidalCategory.tensorHom_def']
        monoidal

/-- The inverse double braiding under the tangle of the product and the evaluation is the
pairing tangle. -/
theorem dualCoendBraidLM_comp_inv_doubleBraiding_evaluation (L M : C) :
    dualCoendBraidLM L M ≫ ((β_ M L).inv ≫ (β_ L M).inv) ▷ (ᘁ(L ⊗ M) : C) ≫
        ε_ (ᘁ(L ⊗ M) : C) (L ⊗ M) = coendPairingTangle L M := by
  have h1 : L ◁ ((β_ (ᘁL : C) M).hom ≫
      (β_ M (ᘁL : C)).hom) ⊗≫ ε_ (ᘁL : C) L ▷ M ⊗≫ 𝟙 M =
      𝟙 _ ⊗≫ L ◁ (β_ (ᘁL : C) M).hom ⊗≫ (β_ M L).inv ▷ (ᘁL : C) ⊗≫ M ◁ ε_ (ᘁL : C) L ⊗≫
        𝟙 M := by
    have h := @braiding_whiskerRight_comp_evaluation C _ _ _ (reverseBraiding C) L M
    have h' : (β_ M L).inv ▷ (ᘁL : C) ≫ (α_ M L (ᘁL : C)).hom ≫ M ◁ ε_ (ᘁL : C) L =
        (α_ L M (ᘁL : C)).hom ≫ L ◁ (β_ M (ᘁL : C)).hom ≫ (α_ L (ᘁL : C) M).inv ≫
          ε_ (ᘁL : C) L ▷ M ≫ (λ_ M).hom ≫ (ρ_ M).inv := h
    symm
    calc _ = 𝟙 _ ⊗≫ L ◁ (β_ (ᘁL : C) M).hom ⊗≫ ((β_ M L).inv ▷ (ᘁL : C) ≫
          (α_ M L (ᘁL : C)).hom ≫ M ◁ ε_ (ᘁL : C) L) ⊗≫ 𝟙 M := by monoidal
      _ = _ := by rw [h']; monoidal
  obtain ⟨K, hK⟩ : ∃ K, K =
      L ◁ ((β_ (ᘁL : C) M).hom ≫ (β_ M (ᘁL : C)).hom) ⊗≫ ε_ (ᘁL : C) L ▷ M ⊗≫ 𝟙 M := ⟨_, rfl⟩
  calc _ = 𝟙 _ ⊗≫ L ◁ (β_ (ᘁL : C) (M ⊗ (ᘁM : C))).hom ⊗≫
        ((β_ M L).inv ≫ (β_ L M).inv) ▷ ((ᘁM : C) ⊗ (ᘁL : C)) ⊗≫
        ((L ⊗ M) ◁ (leftDualTensorIso L M).inv ≫ ε_ (ᘁ(L ⊗ M) : C) (L ⊗ M)) ⊗≫ 𝟙 _ := by
        rw [dualCoendBraidLM, Category.assoc, Category.assoc, Category.assoc, Category.assoc,
          whisker_exchange_assoc]
        monoidal
    _ = 𝟙 _ ⊗≫ L ◁ (β_ (ᘁL : C) M).hom ▷ (ᘁM : C) ⊗≫
        (((L ⊗ M) ◁ (β_ (ᘁL : C) (ᘁM : C)).hom) ≫
          ((β_ M L).inv ≫ (β_ L M).inv) ▷ ((ᘁM : C) ⊗ (ᘁL : C))) ⊗≫
        L ◁ (ε_ (ᘁM : C) M ▷ (ᘁL : C)) ⊗≫ ε_ (ᘁL : C) L := by
        rw [leftDualTensorIso_inv_comp_evaluation, braiding_tensor_right_hom]
        monoidal
    _ = 𝟙 _ ⊗≫ L ◁ (β_ (ᘁL : C) M).hom ▷ (ᘁM : C) ⊗≫
        ((β_ M L).inv ≫ (β_ L M).inv) ▷ ((ᘁL : C) ⊗ (ᘁM : C)) ⊗≫
        L ◁ (M ◁ (β_ (ᘁL : C) (ᘁM : C)).hom ≫ (α_ M (ᘁM : C) (ᘁL : C)).inv ≫
          ε_ (ᘁM : C) M ▷ (ᘁL : C)) ⊗≫ ε_ (ᘁL : C) L := by
        rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ L ◁ (β_ (ᘁL : C) M).hom ▷ (ᘁM : C) ⊗≫
        ((β_ M L).inv ≫ (β_ L M).inv) ▷ ((ᘁL : C) ⊗ (ᘁM : C)) ⊗≫
        L ◁ (β_ (ᘁL : C) M).inv ▷ (ᘁM : C) ⊗≫
        ((L ⊗ (ᘁL : C)) ◁ ε_ (ᘁM : C) M ≫ ε_ (ᘁL : C) L ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
        rw [whiskerLeft_braiding_comp_evaluation]; monoidal
    _ = 𝟙 _ ⊗≫ L ◁ (β_ (ᘁL : C) M).hom ▷ (ᘁM : C) ⊗≫
        ((β_ M L).inv ≫ (β_ L M).inv) ▷ ((ᘁL : C) ⊗ (ᘁM : C)) ⊗≫
        ((α_ L M (ᘁL : C)).hom ≫ L ◁ (β_ (ᘁL : C) M).inv ≫ (α_ L (ᘁL : C) M).inv ≫
          ε_ (ᘁL : C) L ▷ M ≫ (λ_ M).hom ≫ (ρ_ M).inv) ▷ (ᘁM : C) ⊗≫ ε_ (ᘁM : C) M := by
        rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (L ◁ (β_ (ᘁL : C) M).hom ⊗≫
        ((β_ M L).inv ≫ (β_ L M).inv ≫ (β_ L M).hom) ▷ (ᘁL : C) ⊗≫ M ◁ ε_ (ᘁL : C) L ⊗≫
          𝟙 M) ▷ (ᘁM : C) ⊗≫ ε_ (ᘁM : C) M := by
        rw [← braiding_whiskerRight_comp_evaluation L M]; monoidal
    _ = 𝟙 _ ⊗≫ K ▷ (ᘁM : C) ⊗≫ ε_ (ᘁM : C) M := by
        rw [Iso.inv_hom_id, Category.comp_id, hK, h1]
        monoidal
    _ = _ := by
        simp only [hK, coendPairingTangle, MonoidalCategory.tensorHom_def]
        monoidal

/-- The double braiding under the tangle of the product and the evaluation, after the antipode
on the first pair of strands, is the pairing tangle. -/
theorem antipode_comp_doubleBraiding_evaluation (L M : C) :
    dualCoendAntipodeTangle L ▷ (M ⊗ (ᘁM : C)) ≫ dualCoendBraidLM (ᘁL : C) M ≫
        ((β_ (ᘁL : C) M).hom ≫ (β_ M (ᘁL : C)).hom) ▷ (ᘁ((ᘁL : C) ⊗ M) : C) ≫
        ε_ (ᘁ((ᘁL : C) ⊗ M) : C) ((ᘁL : C) ⊗ M) = coendPairingTangle L M := by
  set V : C := (ᘁL : C)
  set W : C := (ᘁM : C)
  set u := leftDualLoop L (β_ L V).inv
  set μ := (β_ V M).hom ≫ (β_ M V).hom
  have hu : V ◁ u ≫ ε_ (ᘁV : C) V = (β_ L V).inv ≫ ε_ V L :=
    whiskerLeft_leftDualLoop_comp_evaluation L _
  have hμ : L ◁ μ ≫ (β_ L (V ⊗ M)).hom = (β_ L (V ⊗ M)).hom ≫ μ ▷ L :=
    braiding_naturality_right _ _
  calc _ = 𝟙 _ ⊗≫ (β_ L V).hom ▷ (M ⊗ W) ⊗≫
        V ◁ (u ▷ (M ⊗ W) ≫ (β_ (ᘁV : C) (M ⊗ W)).hom) ⊗≫
        μ ▷ (W ⊗ (ᘁV : C)) ⊗≫
        ((V ⊗ M) ◁ (leftDualTensorIso V M).inv ≫ ε_ (ᘁ(V ⊗ M) : C) (V ⊗ M)) ⊗≫ 𝟙 _ := by
        rw [dualCoendBraidLM, Category.assoc, Category.assoc, Category.assoc, Category.assoc,
          whisker_exchange_assoc]
        simp only [dualCoendAntipodeTangle, V, W, u, μ]
        monoidal
    _ = 𝟙 _ ⊗≫ (β_ L V).hom ▷ (M ⊗ W) ⊗≫ V ◁ (β_ L (M ⊗ W)).hom ⊗≫
        ((V ⊗ M) ◁ (W ◁ u) ≫ μ ▷ (W ⊗ (ᘁV : C))) ⊗≫
        V ◁ (ε_ W M ▷ (ᘁV : C)) ⊗≫ ε_ (ᘁV : C) V := by
        rw [leftDualTensorIso_inv_comp_evaluation, braiding_naturality_left]
        monoidal
    _ = 𝟙 _ ⊗≫ (β_ L V).hom ▷ (M ⊗ W) ⊗≫ V ◁ (β_ L (M ⊗ W)).hom ⊗≫
        μ ▷ (W ⊗ L) ⊗≫ V ◁ ((M ⊗ W) ◁ u ≫ ε_ W M ▷ (ᘁV : C)) ⊗≫ ε_ (ᘁV : C) V := by
        rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (β_ L V).hom ▷ (M ⊗ W) ⊗≫ V ◁ (β_ L M).hom ▷ W ⊗≫
        ((V ⊗ M) ◁ (β_ L W).hom ≫ μ ▷ (W ⊗ L)) ⊗≫ V ◁ (ε_ W M ▷ L) ⊗≫
        (V ◁ u ≫ ε_ (ᘁV : C) V) := by
        rw [whisker_exchange, braiding_tensor_right_hom]; monoidal
    _ = 𝟙 _ ⊗≫ (β_ L V).hom ▷ (M ⊗ W) ⊗≫ V ◁ (β_ L M).hom ▷ W ⊗≫
        μ ▷ (L ⊗ W) ⊗≫ V ◁ (M ◁ (β_ L W).hom ≫ (α_ M W L).inv ≫ ε_ W M ▷ L) ⊗≫
        ((β_ L V).inv ≫ ε_ V L) := by
        rw [whisker_exchange, hu]; monoidal
    _ = 𝟙 _ ⊗≫ (β_ L V).hom ▷ (M ⊗ W) ⊗≫ V ◁ (β_ L M).hom ▷ W ⊗≫
        μ ▷ (L ⊗ W) ⊗≫ V ◁ ((α_ M L W).inv ≫ (β_ L M).inv ▷ W ≫ (α_ L M W).hom) ⊗≫
        ((V ⊗ L) ◁ ε_ W M ≫ ((β_ L V).inv ≫ ε_ V L) ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
        have n := braiding_naturality_right L (ε_ W M)
        rw [braiding_tensor_right_hom, braiding_tensorUnit_right] at n
        simp only [Category.assoc] at n
        have h : M ◁ (β_ L W).hom ≫ (α_ M W L).inv ≫ ε_ W M ▷ L =
            (α_ M L W).inv ≫ (β_ L M).inv ▷ W ≫ (α_ L M W).hom ≫ L ◁ ε_ W M ≫
              (ρ_ L).hom ≫ (λ_ L).inv := by
          rw [n]
          simp only [Iso.hom_inv_id_assoc, inv_hom_whiskerRight_assoc, Iso.inv_hom_id_assoc]
        rw [h]
        monoidal
    _ = 𝟙 _ ⊗≫ ((β_ L (V ⊗ M)).hom ≫ μ ▷ L) ▷ W ⊗≫ V ◁ (β_ L M).inv ▷ W ⊗≫
        (((β_ L V).inv ≫ ε_ V L) ▷ (M ⊗ W) ≫ 𝟙_ C ◁ ε_ W M) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange, braiding_tensor_right_hom L V M]; monoidal
    _ = 𝟙 _ ⊗≫ L ◁ μ ▷ W ⊗≫ (β_ L V).hom ▷ M ▷ W ⊗≫
        V ◁ ((β_ L M).hom ≫ (β_ L M).inv) ▷ W ⊗≫
        (((β_ L V).inv ≫ ε_ V L) ▷ (M ⊗ W) ≫ 𝟙_ C ◁ ε_ W M) ⊗≫ 𝟙 _ := by
        rw [← hμ, braiding_tensor_right_hom L V M]; monoidal
    _ = 𝟙 _ ⊗≫ L ◁ μ ▷ W ⊗≫ ((β_ L V).hom ≫ (β_ L V).inv ≫ ε_ V L) ▷ (M ⊗ W) ⊗≫
        ε_ W M := by
        rw [Iso.hom_inv_id]; monoidal
    _ = _ := by
        rw [Iso.hom_inv_id_assoc]
        simp only [coendPairingTangle, MonoidalCategory.tensorHom_def, V, W, μ]
        monoidal

end Tangle

variable [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- The dual of a component of a ribbon twist is the component at the dual. -/
theorem IsRibbon.leftAdjointMate_app (hθ : IsRibbon θ) (X : C) :
    (ᘁ(θ.hom.app X : X ⟶ X)) = θ.hom.app (ᘁX : C) :=
  hom_ext_whiskerLeft_comp_evaluation ((leftAdjointMate_comp_evaluation _).trans
    (hθ.app_whiskerRight_comp_evaluation (ᘁX : C) X))

variable {F : C} {i : ∀ L : C, L ⊗ (ᘁL : C) ⟶ F}

omit [BraidedCategory C] in
/-- The twist gives an automorphism of the coend. -/
theorem IsDualCoend.exists_twistAuto (hF : IsDualCoend (𝟭 C) F i) (θ : 𝟭 C ≅ 𝟭 C) :
    ∃ N : F ≅ F, (∀ L : C, i L ≫ N.hom = θ.hom.app L ▷ (ᘁL : C) ≫ i L) ∧
      ∀ L : C, i L ≫ N.inv = θ.inv.app L ▷ (ᘁL : C) ≫ i L := by
  have hd : ∀ t : 𝟭 C ⟶ 𝟭 C, ∃ N : F ⟶ F, ∀ L : C, i L ≫ N = t.app L ▷ (ᘁL : C) ≫ i L := by
    intro t
    obtain ⟨e, he⟩ : ∃ e : ∀ X : C, X ⟶ X, e = fun X => t.app X := ⟨_, rfl⟩
    have henat : ∀ ⦃A B : C⦄ (f : A ⟶ B), f ≫ e B = e A ≫ f := fun A B f => by
      subst he; exact t.naturality f
    have hdin : ∀ ⦃A B : C⦄ (f : A ⟶ B),
        f ▷ (ᘁB : C) ≫ i B = A ◁ (ᘁf) ≫ i A := fun A B f => hF.1 f
    obtain ⟨N, hN, -⟩ := hF.2 (fun L => e L ▷ (ᘁL : C) ≫ i L) fun A B f => by
      change f ▷ (ᘁB : C) ≫ e B ▷ (ᘁB : C) ≫ i B = A ◁ (ᘁf) ≫ e A ▷ (ᘁA : C) ≫ i A
      rw [← comp_whiskerRight_assoc, henat f, comp_whiskerRight_assoc, hdin f,
        whisker_exchange_assoc]
    exact ⟨N, fun L => by subst he; exact hN L⟩
  obtain ⟨a, ha⟩ := hd θ.hom
  obtain ⟨b, hb⟩ := hd θ.inv
  refine ⟨⟨a, b, hF.hom_ext fun L => ?_, hF.hom_ext fun L => ?_⟩, ha, hb⟩
  · change i L ≫ a ≫ b = i L ≫ 𝟙 F
    rw [reassoc_of% ha L, hb, ← comp_whiskerRight_assoc, Iso.hom_inv_id_app, Category.comp_id]
    simp
  · change i L ≫ b ≫ a = i L ≫ 𝟙 F
    rw [reassoc_of% hb L, ha, ← comp_whiskerRight_assoc, Iso.inv_hom_id_app, Category.comp_id]
    simp

variable {ω : F ⊗ F ⟶ 𝟙_ C} {m : F ⊗ F ⟶ F} {γ : F ⟶ F} {N : F ≅ F} {e g : F ⟶ 𝟙_ C}

/-- The inverse twist form of a product is the pairing after the inverse twists. -/
theorem IsLegFamily.mul_comp_inv_twist (hi : IsLegFamily i) (hθ : IsRibbon θ)
    (hω : ∀ X Y : C, (i X ⊗ₘ i Y) ≫ ω = coendPairingTangle X Y)
    (hm : IsLegMul i m) (he : ∀ X : C, i X ≫ e = ε_ (ᘁX : C) X)
    (hN : ∀ L : C, i L ≫ N.inv = θ.inv.app L ▷ (ᘁL : C) ≫ i L) :
    m ≫ N.inv ≫ e = (N.inv ⊗ₘ N.inv) ≫ ω := by
  refine hi.pair_hom_ext fun L M => ?_
  obtain ⟨t, ht⟩ : ∃ t : ∀ X : C, X ≅ X, t = fun X => θ.app X := ⟨_, rfl⟩
  have hN' : ∀ X : C, i X ≫ N.inv = (t X).inv ▷ (ᘁX : C) ≫ i X := fun X => by
    subst ht; exact hN X
  have htw : (t (L ⊗ M)).inv =
      ((t L).inv ⊗ₘ (t M).inv) ≫ (β_ M L).inv ≫ (β_ L M).inv := by
    rw [← cancel_epi (t (L ⊗ M)).hom, Iso.hom_inv_id]
    have : (t (L ⊗ M)).hom = (β_ L M).hom ≫ (β_ M L).hom ≫ ((t L).hom ⊗ₘ (t M).hom) := by
      subst ht; exact hθ.1 L M
    rw [this]
    simp
  rw [reassoc_of% hm.left L M, reassoc_of% hN' (L ⊗ M), he, tensorHom_comp_tensorHom_assoc, hN' L,
    hN' M, ← tensorHom_comp_tensorHom_assoc, hω, htw, comp_whiskerRight_assoc,
    reassoc_of% dualCoendBraidLM_naturality (t L).inv (t M).inv,
    dualCoendBraidLM_comp_inv_doubleBraiding_evaluation]

/-- The inverse twist form of a product is the pairing after the inverse twists. -/
theorem IsDualCoend.mul_comp_inv_twist (hF : IsDualCoend (𝟭 C) F i) (hθ : IsRibbon θ)
    (hω : ∀ X Y : C, (i X ⊗ₘ i Y) ≫ ω = coendPairingTangle X Y)
    (hm : IsDualCoendMul (𝟭 C) hF m) (he : ∀ X : C, i X ≫ e = ε_ (ᘁX : C) X)
    (hN : ∀ L : C, i L ≫ N.inv = θ.inv.app L ▷ (ᘁL : C) ≫ i L) :
    m ≫ N.inv ≫ e = (N.inv ⊗ₘ N.inv) ≫ ω :=
  hF.isLegFamily.mul_comp_inv_twist hθ hω hm.isLegMul he hN

/-- The twist form of a product, after the antipode on the first factor, is the pairing after the
twists. -/
theorem IsLegFamily.antipode_mul_comp_twist (hi : IsLegFamily i) (hθ : IsRibbon θ)
    (hω : ∀ X Y : C, (i X ⊗ₘ i Y) ≫ ω = coendPairingTangle X Y)
    (hm : IsLegMul i m) (he : ∀ X : C, i X ≫ e = ε_ (ᘁX : C) X)
    (hγ : ∀ X : C, i X ≫ γ = dualCoendAntipodeTangle X ≫ i (ᘁX : C))
    (hN : ∀ L : C, i L ≫ N.hom = θ.hom.app L ▷ (ᘁL : C) ≫ i L) :
    γ ▷ F ≫ m ≫ N.hom ≫ e = (N.hom ⊗ₘ N.hom) ≫ ω := by
  refine hi.pair_hom_ext fun L M => ?_
  set V : C := (ᘁL : C)
  obtain ⟨t, ht⟩ : ∃ t : ∀ X : C, X ⟶ X, t = fun X => θ.hom.app X := ⟨_, rfl⟩
  have hN' : ∀ X : C, i X ≫ N.hom = t X ▷ (ᘁX : C) ≫ i X := fun X => by
    subst ht; exact hN X
  have hmate : (ᘁ(t L)) = t V := by subst ht; exact hθ.leftAdjointMate_app L
  have htw : t (V ⊗ M) = (t V ⊗ₘ t M) ≫ (β_ V M).hom ≫ (β_ M V).hom := by
    have : t (V ⊗ M) = (β_ V M).hom ≫ (β_ M V).hom ≫ (t V ⊗ₘ t M) := by
      subst ht; exact hθ.1 V M
    rw [this]
    simp [MonoidalCategory.tensorHom_def, BraidedCategory.braiding_naturality_left,
      BraidedCategory.braiding_naturality_left_assoc,
      BraidedCategory.braiding_naturality_right_assoc]
  have hT : dualCoendAntipodeTangle L ≫ t V ▷ (ᘁV : C) = L ◁ t V ≫ dualCoendAntipodeTangle L := by
    rw [dualCoendAntipodeTangle, Category.assoc, whisker_exchange,
      ← braiding_naturality_right_assoc]
  calc (i L ⊗ₘ i M) ≫ γ ▷ F ≫ m ≫ N.hom ≫ e
      = dualCoendAntipodeTangle L ▷ (M ⊗ (ᘁM : C)) ≫ (t V ▷ (ᘁV : C) ⊗ₘ t M ▷ (ᘁM : C)) ≫
          dualCoendBraidLM V M ≫ ((β_ V M).hom ≫ (β_ M V).hom) ▷ (ᘁ(V ⊗ M) : C) ≫
            ε_ (ᘁ(V ⊗ M) : C) (V ⊗ M) := by
        rw [← tensorHom_id γ F, tensorHom_comp_tensorHom_assoc, Category.comp_id, hγ L,
          ← Category.id_comp (i M), ← tensorHom_comp_tensorHom_assoc, tensorHom_id,
          reassoc_of% hm.left V M, reassoc_of% hN' (V ⊗ M), he, htw, comp_whiskerRight_assoc,
          reassoc_of% dualCoendBraidLM_naturality (t V) (t M)]
    _ = ((L ◁ t V) ⊗ₘ t M ▷ (ᘁM : C)) ≫ coendPairingTangle L M := by
        rw [← antipode_comp_doubleBraiding_evaluation, ← tensorHom_id,
          tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, hT, Category.id_comp,
          Category.comp_id]
    _ = _ := by
        rw [tensorHom_comp_tensorHom_assoc, hN' L, hN' M, ← tensorHom_comp_tensorHom_assoc, hω,
          ← hmate, MonoidalCategory.tensorHom_def', MonoidalCategory.tensorHom_def',
          Category.assoc, Category.assoc, ← whiskerRight_comp_coendPairingTangle (t L) M]

/-- The twist form of a product, after the antipode on the first factor, is the pairing after the
twists. -/
theorem IsDualCoend.antipode_mul_comp_twist (hF : IsDualCoend (𝟭 C) F i) (hθ : IsRibbon θ)
    (hω : ∀ X Y : C, (i X ⊗ₘ i Y) ≫ ω = coendPairingTangle X Y)
    (hm : IsDualCoendMul (𝟭 C) hF m) (he : ∀ X : C, i X ≫ e = ε_ (ᘁX : C) X)
    (hγ : IsDualCoendAntipode (𝟭 C) F i γ)
    (hN : ∀ L : C, i L ≫ N.hom = θ.hom.app L ▷ (ᘁL : C) ≫ i L) :
    γ ▷ F ≫ m ≫ N.hom ≫ e = (N.hom ⊗ₘ N.hom) ≫ ω :=
  hF.isLegFamily.antipode_mul_comp_twist hθ hω hm.isLegMul he (fun X => hγ.2 X) hN

/-- The loop of framing `-1`: `ω(x, N⁻¹ Λ) = δ₋ g(x)`. -/
theorem IsLegFamily.loop_inv_twist (hi : IsLegFamily i) (hθ : IsRibbon θ)
    (hω : ∀ X Y : C, (i X ⊗ₘ i Y) ≫ ω = coendPairingTangle X Y)
    (hm : IsLegMul i m) (he : ∀ X : C, i X ≫ e = ε_ (ᘁX : C) X)
    (hN : ∀ L : C, i L ≫ N.inv = θ.inv.app L ▷ (ᘁL : C) ≫ i L) {Λ : 𝟙_ C ⟶ F}
    (hΛ : (ρ_ F).inv ≫ F ◁ Λ ≫ m = e ≫ Λ) :
    (ρ_ F).inv ≫ F ◁ (Λ ≫ N.inv) ≫ ω = N.hom ≫ e ≫ Λ ≫ N.inv ≫ e := by
  have h := congrArg (fun x => N.hom ≫ x ≫ N.inv ≫ e) hΛ
  simp only [Category.assoc] at h
  rw [hi.mul_comp_inv_twist hθ hω hm he hN] at h
  rw [← h, MonoidalCategory.tensorHom_def', Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, whisker_exchange_assoc,
    ← rightUnitor_inv_naturality_assoc, Iso.hom_inv_id_assoc]

/-- The loop of framing `-1`: `ω(x, N⁻¹ Λ) = δ₋ g(x)`. -/
theorem IsDualCoend.loop_inv_twist (hF : IsDualCoend (𝟭 C) F i) (hθ : IsRibbon θ)
    (hω : ∀ X Y : C, (i X ⊗ₘ i Y) ≫ ω = coendPairingTangle X Y)
    (hm : IsDualCoendMul (𝟭 C) hF m) (he : ∀ X : C, i X ≫ e = ε_ (ᘁX : C) X)
    (hN : ∀ L : C, i L ≫ N.inv = θ.inv.app L ▷ (ᘁL : C) ≫ i L) {Λ : 𝟙_ C ⟶ F}
    (hΛ : (ρ_ F).inv ≫ F ◁ Λ ≫ m = e ≫ Λ) :
    (ρ_ F).inv ≫ F ◁ (Λ ≫ N.inv) ≫ ω = N.hom ≫ e ≫ Λ ≫ N.inv ≫ e :=
  hF.isLegFamily.loop_inv_twist hθ hω hm.isLegMul he hN hΛ

/-- The loop of framing `+1`: `ω(x, N Λ) = δ₊ g⁻¹(x)`. -/
theorem IsLegFamily.loop_twist (hi : IsLegFamily i) (hθ : IsRibbon θ)
    (hω : ∀ X Y : C, (i X ⊗ₘ i Y) ≫ ω = coendPairingTangle X Y)
    (hm : IsLegMul i m) (he : ∀ X : C, i X ≫ e = ε_ (ᘁX : C) X)
    (hγ : ∀ X : C, i X ≫ γ = dualCoendAntipodeTangle X ≫ i (ᘁX : C))
    (hN : ∀ L : C, i L ≫ N.hom = θ.hom.app L ▷ (ᘁL : C) ≫ i L) {Λ : 𝟙_ C ⟶ F}
    (hΛ : (ρ_ F).inv ≫ F ◁ Λ ≫ m = e ≫ Λ) :
    (ρ_ F).inv ≫ F ◁ (Λ ≫ N.hom) ≫ ω = N.inv ≫ e ≫ Λ ≫ N.hom ≫ e := by
  have hγe : γ ≫ e = e := hi.antipode_comp_eq_of_natEndo hγ (f := fun X => 𝟙 X)
    (fun X => by simp) fun X => by simp [he]
  have h := congrArg (fun x => N.inv ≫ γ ≫ x ≫ N.hom ≫ e) hΛ
  simp only [Category.assoc] at h
  rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
    hi.antipode_mul_comp_twist hθ hω hm he hγ hN, reassoc_of% hγe] at h
  rw [← h, MonoidalCategory.tensorHom_def', Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, whisker_exchange_assoc,
    ← rightUnitor_inv_naturality_assoc, Iso.inv_hom_id_assoc]

/-- The loop of framing `+1`: `ω(x, N Λ) = δ₊ g⁻¹(x)`. -/
theorem IsDualCoend.loop_twist (hF : IsDualCoend (𝟭 C) F i) (hθ : IsRibbon θ)
    (hω : ∀ X Y : C, (i X ⊗ₘ i Y) ≫ ω = coendPairingTangle X Y)
    (hm : IsDualCoendMul (𝟭 C) hF m) (he : ∀ X : C, i X ≫ e = ε_ (ᘁX : C) X)
    (hγ : IsDualCoendAntipode (𝟭 C) F i γ)
    (hN : ∀ L : C, i L ≫ N.hom = θ.hom.app L ▷ (ᘁL : C) ≫ i L) {Λ : 𝟙_ C ⟶ F}
    (hΛ : (ρ_ F).inv ≫ F ◁ Λ ≫ m = e ≫ Λ) :
    (ρ_ F).inv ≫ F ◁ (Λ ≫ N.hom) ≫ ω = N.inv ≫ e ≫ Λ ≫ N.hom ≫ e :=
  hF.isLegFamily.loop_twist hθ hω hm.isLegMul he (fun X => hγ.2 X) hN hΛ

variable [Preadditive C] [MonoidalPreadditive C]

omit [BraidedCategory C] in
/-- An element that pairs to zero is zero. -/
theorem IsNondegeneratePairing.eq_zero_of_loop (hnd : IsNondegeneratePairing ω)
    {a : 𝟙_ C ⟶ F} (h : (ρ_ F).inv ≫ F ◁ a ≫ ω = 0) : a = 0 :=
  hnd.hom_ext_right <| by
    rw [← cancel_epi (ρ_ F).inv, h]
    simp

/-- The inverse twist form does not vanish on a nonzero integral. -/
theorem IsLegFamily.integral_comp_inv_twist_ne_zero (hi : IsLegFamily i)
    (hθ : IsRibbon θ) (hω : ∀ X Y : C, (i X ⊗ₘ i Y) ≫ ω = coendPairingTangle X Y)
    (hnd : IsNondegeneratePairing ω) (hm : IsLegMul i m)
    (he : ∀ X : C, i X ≫ e = ε_ (ᘁX : C) X)
    (hN : ∀ L : C, i L ≫ N.inv = θ.inv.app L ▷ (ᘁL : C) ≫ i L)
    {Λ : 𝟙_ C ⟶ F} (hΛ : (ρ_ F).inv ≫ F ◁ Λ ≫ m = e ≫ Λ) (hΛ0 : Λ ≠ 0) :
    Λ ≫ N.inv ≫ e ≠ 0 := by
  intro h
  apply hΛ0
  rw [← cancel_mono N.inv, zero_comp]
  refine hnd.eq_zero_of_loop ?_
  rw [hi.loop_inv_twist hθ hω hm he hN hΛ, h, comp_zero, comp_zero]

/-- The inverse twist form does not vanish on a nonzero integral. -/
theorem IsDualCoend.integral_comp_inv_twist_ne_zero (hF : IsDualCoend (𝟭 C) F i)
    (hθ : IsRibbon θ) (hω : ∀ X Y : C, (i X ⊗ₘ i Y) ≫ ω = coendPairingTangle X Y)
    (hnd : IsNondegeneratePairing ω)
    (hm : IsDualCoendMul (𝟭 C) hF m) (he : ∀ X : C, i X ≫ e = ε_ (ᘁX : C) X)
    {Λ : 𝟙_ C ⟶ F} (hΛ : (ρ_ F).inv ≫ F ◁ Λ ≫ m = e ≫ Λ) (hΛ0 : Λ ≠ 0)
    (hg : ∀ X : C, i X ≫ g = θ.inv.app X ▷ (ᘁX : C) ≫ ε_ (ᘁX : C) X) : Λ ≫ g ≠ 0 := by
  obtain ⟨N, -, hN⟩ := hF.exists_twistAuto θ
  have hgN : g = N.inv ≫ e := hF.isLegFamily.hom_ext fun X => by rw [hg, reassoc_of% hN X, he]
  exact hgN ▸ hF.isLegFamily.integral_comp_inv_twist_ne_zero hθ hω hnd hm.isLegMul he hN hΛ hΛ0

/-- The twist form does not vanish on a nonzero integral. -/
theorem IsLegFamily.integral_comp_twist_ne_zero (hi : IsLegFamily i)
    (hθ : IsRibbon θ) (hω : ∀ X Y : C, (i X ⊗ₘ i Y) ≫ ω = coendPairingTangle X Y)
    (hnd : IsNondegeneratePairing ω)
    (hγ : ∀ X : C, i X ≫ γ = dualCoendAntipodeTangle X ≫ i (ᘁX : C))
    (hm : IsLegMul i m) (he : ∀ X : C, i X ≫ e = ε_ (ᘁX : C) X)
    (hN : ∀ L : C, i L ≫ N.hom = θ.hom.app L ▷ (ᘁL : C) ≫ i L)
    {Λ : 𝟙_ C ⟶ F} (hΛ : (ρ_ F).inv ≫ F ◁ Λ ≫ m = e ≫ Λ) (hΛ0 : Λ ≠ 0) :
    Λ ≫ N.hom ≫ e ≠ 0 := by
  intro h
  apply hΛ0
  rw [← cancel_mono N.hom, zero_comp]
  refine hnd.eq_zero_of_loop ?_
  rw [hi.loop_twist hθ hω hm he hγ hN hΛ, h, comp_zero, comp_zero]

/-- The twist form does not vanish on a nonzero integral. -/
theorem IsDualCoend.integral_comp_twist_ne_zero (hF : IsDualCoend (𝟭 C) F i)
    (hθ : IsRibbon θ) (hω : ∀ X Y : C, (i X ⊗ₘ i Y) ≫ ω = coendPairingTangle X Y)
    (hnd : IsNondegeneratePairing ω) (hγ : IsDualCoendAntipode (𝟭 C) F i γ)
    (hm : IsDualCoendMul (𝟭 C) hF m) (he : ∀ X : C, i X ≫ e = ε_ (ᘁX : C) X)
    {Λ : 𝟙_ C ⟶ F} (hΛ : (ρ_ F).inv ≫ F ◁ Λ ≫ m = e ≫ Λ) (hΛ0 : Λ ≠ 0)
    (hg : ∀ X : C, i X ≫ g = θ.hom.app X ▷ (ᘁX : C) ≫ ε_ (ᘁX : C) X) : Λ ≫ g ≠ 0 := by
  obtain ⟨N, hN, -⟩ := hF.exists_twistAuto θ
  have hgN : g = N.hom ≫ e := hF.isLegFamily.hom_ext fun X => by rw [hg, reassoc_of% hN X, he]
  exact hgN ▸ hF.isLegFamily.integral_comp_twist_ne_zero hθ hω hnd (fun X => hγ.2 X) hm.isLegMul he
    hN hΛ hΛ0

end TensorCat
