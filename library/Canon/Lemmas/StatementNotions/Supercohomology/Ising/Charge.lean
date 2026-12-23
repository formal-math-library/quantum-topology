import Canon.Lemmas.FurtherProofs.MultifusionClassification.BaseChange.Labels
import Canon.Lemmas.TensorCat.SVec

/-!
# Charges

In a braided category with a functor from super vector spaces an object has the charge `s`, a sign,
if its double braidings with the images of super vector spaces are the actions of `s` on them.

## Main definitions

* `StatementNotions.HasCharge`: the objects with a charge.
-/

universe u v w

open CategoryTheory MonoidalCategory HigherFusion TensorCat
open FurtherProofs.MultifusionClassification

namespace StatementNotions

variable {k : Type u} [Field k] {D : Type w} [Category.{v} D] [MonoidalCategory D]
  [BraidedCategory D] {j : (SuperVec k).1 ⥤ D} {s t : Multiplicative (ZMod 2)} {V W : D}

theorem sign_mul_self (s : Multiplicative (ZMod 2)) : s * s = 1 := by
  revert s; unfold Multiplicative; decide

/-- The action of a sign is monoidal. -/
theorem signHom_tensor (s : Multiplicative (ZMod 2)) (X Y : (SuperVec k).1) :
    signHom k s (X ⊗ Y) = (signHom k s X ⊗ₘ signHom k s Y) := by
  obtain rfl | rfl := SVec.eq_one_or_eq_ofAdd_one s
  · rw [signHom_one, signHom_one, signHom_one, id_tensorHom_id]
  · rw [signHom_neg, signHom_neg, signHom_neg]
    exact (parity k).tensor X Y

variable (j s V) in
/-- The object `V` has the charge `s`. -/
def HasCharge : Prop :=
  ∀ e, (β_ (j.obj e) V).hom ≫ (β_ V (j.obj e)).hom = j.map (signHom k s e) ▷ V

namespace HasCharge

theorem unit : HasCharge j 1 (𝟙_ D) := fun e => by
  rw [signHom_one, j.map_id]
  simp

/-- The double braiding with a tensor product whose second factor has a charge. -/
theorem braiding_tensor (h : HasCharge j t W) (V : D) (e : (SuperVec k).1) :
    (β_ (j.obj e) (V ⊗ W)).hom ≫ (β_ (V ⊗ W) (j.obj e)).hom = (α_ _ V W).inv ≫
      ((β_ (j.obj e) V).hom ≫ (β_ V (j.obj e)).hom ≫ j.map (signHom k t e) ▷ V) ▷ W ≫
        (α_ _ V W).hom := by
  rw [BraidedCategory.braiding_tensor_right_hom, BraidedCategory.braiding_tensor_left_hom]
  calc
    _ = 𝟙 _ ⊗≫ (β_ (j.obj e) V).hom ▷ W ⊗≫
        V ◁ ((β_ (j.obj e) W).hom ≫ (β_ W (j.obj e)).hom) ⊗≫ (β_ V (j.obj e)).hom ▷ W ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ ((β_ (j.obj e) V).hom ≫ V ◁ j.map (signHom k t e) ≫ (β_ V (j.obj e)).hom) ▷ W ⊗≫
        𝟙 _ := by
      rw [h e]
      monoidal
    _ = _ := by
      rw [BraidedCategory.braiding_naturality_right]
      monoidal

theorem tensor (h : HasCharge j s V) (h' : HasCharge j t W) : HasCharge j (s * t) (V ⊗ W) :=
  fun e => by
    rw [h'.braiding_tensor, reassoc_of% h e, ← comp_whiskerRight, ← j.map_comp, signHom_comp]
    simp

theorem dual [ExactPairing V W] (h : HasCharge j s V) : HasCharge j s W := fun e => by
  have h₁ : j.obj e ◁ ((ρ_ W).inv ≫ (W ◁ η_ V W ≫ (α_ W V W).inv ≫ ε_ V W ▷ W) ≫ (λ_ W).hom) =
      𝟙 _ := by
    rw [ExactPairing.coevaluation_evaluation]
    simp
  have h₂ : (β_ (j.obj e) (W ⊗ V)).hom ≫ (β_ (W ⊗ V) (j.obj e)).hom ≫ j.obj e ◁ ε_ V W =
      j.obj e ◁ ε_ V W := by
    rw [← BraidedCategory.braiding_naturality_left,
      ← BraidedCategory.braiding_naturality_right_assoc]
    simp
  rw [← Category.assoc, h.braiding_tensor] at h₂
  generalize hN : (β_ (j.obj e) W).hom ≫ (β_ W (j.obj e)).hom ≫ j.map (signHom k s e) ▷ W = N at h₂
  have h₃ : N = 𝟙 _ := by
    calc
      N = N ≫ j.obj e ◁ ((ρ_ W).inv ≫ (W ◁ η_ V W ≫ (α_ W V W).inv ≫ ε_ V W ▷ W) ≫
          (λ_ W).hom) := by
        rw [h₁, Category.comp_id]
      _ = 𝟙 _ ⊗≫ (N ▷ 𝟙_ D ≫ (j.obj e ⊗ W) ◁ η_ V W) ⊗≫ j.obj e ◁ ε_ V W ▷ W ⊗≫ 𝟙 _ := by
        monoidal
      _ = 𝟙 _ ⊗≫ (j.obj e ⊗ W) ◁ η_ V W ⊗≫
          (((α_ _ W V).inv ≫ N ▷ V ≫ (α_ _ W V).hom) ≫ j.obj e ◁ ε_ V W) ▷ W ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
        monoidal
      _ = j.obj e ◁ ((ρ_ W).inv ≫ (W ◁ η_ V W ≫ (α_ W V W).inv ≫ ε_ V W ▷ W) ≫ (λ_ W).hom) := by
        rw [h₂]
        monoidal
      _ = 𝟙 _ := h₁
  have hs : j.map (signHom k s e) ≫ j.map (signHom k s e) = 𝟙 _ := by
    rw [← j.map_comp, signHom_comp, sign_mul_self, signHom_one, j.map_id]
  rw [← Category.comp_id ((β_ (j.obj e) W).hom ≫ _), ← id_whiskerRight, ← hs, comp_whiskerRight,
    Category.assoc, reassoc_of% hN, h₃, Category.id_comp]

theorem of_sum [Preadditive D] [MonoidalPreadditive D] {ι : Type*} {I : Finset ι} {X : ι → D}
    (h : ∀ i ∈ I, HasCharge j s (X i)) (p : ∀ i, V ⟶ X i) (q : ∀ i, X i ⟶ V)
    (hpq : ∑ i ∈ I, p i ≫ q i = 𝟙 V) : HasCharge j s V := fun e => by
  have h₁ (f : j.obj e ⊗ V ⟶ j.obj e ⊗ V) : f = ∑ i ∈ I, j.obj e ◁ p i ≫ j.obj e ◁ q i ≫ f := by
    simp only [← Category.assoc, ← Preadditive.sum_comp, ← MonoidalCategory.whiskerLeft_comp,
      ← whiskerLeft_sum, hpq]
    simp
  rw [h₁ (_ ≫ _), h₁ (_ ▷ _)]
  refine Finset.sum_congr rfl fun i hi => congrArg (_ ≫ ·) ?_
  rw [BraidedCategory.braiding_naturality_right_assoc, BraidedCategory.braiding_naturality_left,
    reassoc_of% h i hi e, whisker_exchange]

theorem of_iso (h : HasCharge j s V) (i : V ≅ W) : HasCharge j s W := fun e => by
  rw [← cancel_epi (j.obj e ◁ i.hom), BraidedCategory.braiding_naturality_right_assoc,
    BraidedCategory.braiding_naturality_left, reassoc_of% h e, whisker_exchange]

theorem symm (h : HasCharge j s V) (e : (SuperVec k).1) :
    (β_ V (j.obj e)).hom ≫ (β_ (j.obj e) V).hom = V ◁ j.map (signHom k s e) := by
  rw [← cancel_epi (β_ (j.obj e) V).hom, reassoc_of% h e, BraidedCategory.braiding_naturality_left]

theorem obj [j.Braided] (e : (SuperVec k).1) : HasCharge j 1 (j.obj e) := fun e' => by
  rw [signHom_one, j.map_id, id_whiskerRight, ← cancel_mono (Functor.LaxMonoidal.μ j e' e),
    Category.assoc, ← Functor.LaxBraided.braided, ← Functor.LaxBraided.braided_assoc, ← j.map_comp,
    SymmetricCategory.symmetry]
  simp

theorem map_iff {D' : Type*} [Category* D'] [MonoidalCategory D'] [BraidedCategory D'] (G : D ⥤ D')
    [G.Braided] [G.Faithful] : HasCharge (j ⋙ G) s (G.obj V) ↔ HasCharge j s V := by
  refine forall_congr' fun e => ?_
  change (β_ (G.obj (j.obj e)) (G.obj V)).hom ≫ (β_ (G.obj V) (G.obj (j.obj e))).hom =
    G.map (j.map (signHom k s e)) ▷ G.obj V ↔ _
  rw [← cancel_mono (Functor.LaxMonoidal.μ G (j.obj e) V), Category.assoc,
    ← Functor.LaxBraided.braided, ← Functor.LaxBraided.braided_assoc, ← G.map_comp,
    Functor.LaxMonoidal.μ_natural_left, cancel_epi, G.map_injective.eq_iff]

end HasCharge

end StatementNotions
