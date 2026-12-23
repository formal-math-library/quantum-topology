import Canon.Other.Proofs.Lemmas.Category.Coend.Whiskering
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# The algebra structure on a coend

When tensoring with each object is a left adjoint every universal family on the pairs carries the
structure of the coend algebra: the product of two components is dinatural in both, and the dual of
a third object crosses a product of two pairs as it crosses them one after the other, so the
product is associative.

## Main statements

* `Canon.CoendCowedge.IsUniversal.exists_coendAlgebra`
-/

open CategoryTheory MonoidalCategory ExactPairing

noncomputable section

namespace Canon.CoendCowedge

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] (c : CoendCowedge C)

/-- The component at an object with a chosen dual. -/
def ιPair (V V' : C) [ExactPairing V V'] : V' ⊗ V ⟶ c.pt :=
  @ι C _ _ c V ⟨V'⟩

omit [BraidedCategory C] in
/-- The components at two chosen duals identify maps which are adjoint under the evaluations. -/
theorem ιPair_dinatural {V V' W W' : C} [ExactPairing V V'] [ExactPairing W W'] (f : V ⟶ W)
    (h : W' ⟶ V') (he : h ▷ V ≫ ε_ V V' = W' ◁ f ≫ ε_ W W') :
    W' ◁ f ≫ c.ιPair W W' = h ▷ V ≫ c.ιPair V V' :=
  @dinatural_of_comp_evaluation C _ _ c V W ⟨V'⟩ ⟨W'⟩ f h he

/-- `R` crosses the whole of `P ⊗ Q`. -/
def crossing (P Q R S : C) : (P ⊗ Q) ⊗ (R ⊗ S) ⟶ (R ⊗ P) ⊗ (Q ⊗ S) :=
  (α_ (P ⊗ Q) R S).inv ≫ (β_ (P ⊗ Q) R).hom ▷ S ≫ (α_ R (P ⊗ Q) S).hom ≫
    R ◁ (α_ P Q S).hom ≫ (α_ R P (Q ⊗ S)).inv

theorem crossing_natural {P P' Q Q' R R' S S' : C} (p : P ⟶ P') (q : Q ⟶ Q') (r : R ⟶ R')
    (s : S ⟶ S') :
    ((p ⊗ₘ q) ⊗ₘ (r ⊗ₘ s)) ≫ crossing P' Q' R' S' =
      crossing P Q R S ≫ ((r ⊗ₘ p) ⊗ₘ (q ⊗ₘ s)) := by
  simp only [crossing, Category.assoc]
  rw [associator_inv_naturality_assoc, tensorHom_comp_whiskerRight_assoc,
    BraidedCategory.braiding_naturality, ← whiskerRight_comp_tensorHom_assoc,
    associator_naturality_assoc, tensorHom_comp_whiskerLeft_assoc, associator_naturality,
    ← whiskerLeft_comp_tensorHom_assoc, associator_inv_naturality]

/-- The product of two components. -/
def mulComponent (V V' W W' : C) [ExactPairing V V'] [ExactPairing W W'] :
    (V' ⊗ V) ⊗ (W' ⊗ W) ⟶ c.pt :=
  crossing V' V W' W ≫ @ιPair C _ _ c (V ⊗ W) (W' ⊗ V') ExactPairing.tensor

omit [BraidedCategory C] in
theorem tensor_adjoint_evaluation {V V₁ W W₁ V' V₁' W' W₁' : C} [ExactPairing V V']
    [ExactPairing V₁ V₁'] [ExactPairing W W'] [ExactPairing W₁ W₁'] (f : V ⟶ V₁) (g : W ⟶ W₁)
    (f' : V₁' ⟶ V') (g' : W₁' ⟶ W') (hf : f' ▷ V ≫ ε_ V V' = V₁' ◁ f ≫ ε_ V₁ V₁')
    (hg : g' ▷ W ≫ ε_ W W' = W₁' ◁ g ≫ ε_ W₁ W₁') :
    (g' ⊗ₘ f') ▷ (V ⊗ W) ≫ @evaluation C _ _ (V ⊗ W) (W' ⊗ V') ExactPairing.tensor =
      (W₁' ⊗ V₁') ◁ (f ⊗ₘ g) ≫
        @evaluation C _ _ (V₁ ⊗ W₁) (W₁' ⊗ V₁') ExactPairing.tensor := by
  rw [ExactPairing.tensor_evaluation, ExactPairing.tensor_evaluation]
  calc _ = 𝟙 _ ⊗≫ W₁' ◁ (f' ▷ V ≫ ε_ V V') ▷ W ⊗≫ g' ▷ W ≫ ε_ W W' := by
        rw [tensorHom_def', comp_whiskerRight, Category.assoc]
        calc _ = 𝟙 _ ⊗≫ W₁' ◁ f' ▷ V ▷ W ⊗≫
              (g' ▷ ((V' ⊗ V) ⊗ W) ≫ W' ◁ (ε_ V V' ▷ W)) ⊗≫ ε_ W W' := by monoidal
          _ = _ := by rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ W₁' ◁ V₁' ◁ f ▷ W ⊗≫ W₁' ◁ (ε_ V₁ V₁' ▷ W ≫ 𝟙_ C ◁ g) ⊗≫ ε_ W₁ W₁' := by
      rw [hf, hg]; monoidal
    _ = _ := by rw [← whisker_exchange, tensorHom_def f g]; monoidal

theorem mulComponent_dinatural {V V₁ W W₁ V' V₁' W' W₁' : C} [ExactPairing V V']
    [ExactPairing V₁ V₁'] [ExactPairing W W'] [ExactPairing W₁ W₁'] (f : V ⟶ V₁) (g : W ⟶ W₁)
    (f' : V₁' ⟶ V') (g' : W₁' ⟶ W') (hf : f' ▷ V ≫ ε_ V V' = V₁' ◁ f ≫ ε_ V₁ V₁')
    (hg : g' ▷ W ≫ ε_ W W' = W₁' ◁ g ≫ ε_ W₁ W₁') :
    ((V₁' ◁ f) ⊗ₘ (W₁' ◁ g)) ≫ c.mulComponent V₁ V₁' W₁ W₁' =
      ((f' ▷ V) ⊗ₘ (g' ▷ W)) ≫ c.mulComponent V V' W W' := by
  let _ : ExactPairing (V ⊗ W) (W' ⊗ V') := ExactPairing.tensor
  let _ : ExactPairing (V₁ ⊗ W₁) (W₁' ⊗ V₁') := ExactPairing.tensor
  simp only [mulComponent, ← id_tensorHom V₁' f, ← id_tensorHom W₁' g, ← tensorHom_id f' V,
    ← tensorHom_id g' W]
  rw [reassoc_of% (crossing_natural (𝟙 V₁') f (𝟙 W₁') g),
    reassoc_of% (crossing_natural f' (𝟙 V) g' (𝟙 W))]
  simp only [id_tensorHom_id]
  rw [id_tensorHom, tensorHom_id]
  rw [c.ιPair_dinatural (f ⊗ₘ g) (g' ⊗ₘ f') (tensor_adjoint_evaluation f g f' g' hf hg)]

omit [BraidedCategory C] in
theorem associator_evaluation (U U' V V' W W' : C) [ExactPairing U U'] [ExactPairing V V']
    [ExactPairing W W'] :
    letI : ExactPairing (U ⊗ V) (V' ⊗ U') := ExactPairing.tensor
    letI : ExactPairing (V ⊗ W) (W' ⊗ V') := ExactPairing.tensor
    (α_ W' V' U').hom ▷ ((U ⊗ V) ⊗ W) ≫
        @evaluation C _ _ ((U ⊗ V) ⊗ W) (W' ⊗ V' ⊗ U') ExactPairing.tensor =
      ((W' ⊗ V') ⊗ U') ◁ (α_ U V W).hom ≫
        @evaluation C _ _ (U ⊗ V ⊗ W) ((W' ⊗ V') ⊗ U') ExactPairing.tensor := by
  simp only [ExactPairing.tensor_evaluation]
  monoidal

/-- A third object crosses two pairs which are joined as it crosses them one after the other. -/
theorem crossing_assoc (P Q R S T Z : C) :
    crossing P Q R S ▷ (T ⊗ Z) ≫ crossing (R ⊗ P) (Q ⊗ S) T Z ≫
        (α_ T R P).inv ▷ ((Q ⊗ S) ⊗ Z) ≫ _ ◁ (α_ Q S Z).hom =
      (α_ _ _ _).hom ≫ (P ⊗ Q) ◁ crossing R S T Z ≫ crossing P Q (T ⊗ R) (S ⊗ Z) := by
  trans 𝟙 _ ⊗≫ ((P ⊗ Q) ◁ (β_ (R ⊗ S) T).hom) ▷ Z ⊗≫ (β_ (P ⊗ Q) T).hom ▷ (R ⊗ S) ▷ Z ⊗≫
    T ◁ (β_ (P ⊗ Q) R).hom ▷ S ▷ Z ⊗≫ 𝟙 _
  · calc _ = 𝟙 _ ⊗≫ (crossing P Q R S ▷ T ≫
          (β_ ((R ⊗ P) ⊗ (Q ⊗ S)) T).hom) ▷ Z ⊗≫ 𝟙 _ := by
          simp only [crossing]; monoidal
      _ = _ := by
        rw [BraidedCategory.braiding_naturality_left, BraidedCategory.braiding_tensor_left_hom]
        simp only [crossing]; monoidal
  · calc _ = 𝟙 _ ⊗≫ ((P ⊗ Q) ◁ (β_ (R ⊗ S) T).hom) ▷ Z ⊗≫
          (β_ (P ⊗ Q) (T ⊗ R)).hom ▷ (S ⊗ Z) ⊗≫ 𝟙 _ := by
          rw [BraidedCategory.braiding_tensor_right_hom]; monoidal
      _ = _ := by simp only [crossing]; monoidal

theorem unit_crossing (R S : C) :
    (λ_ (𝟙_ C)).inv ▷ (R ⊗ S) ≫ crossing (𝟙_ C) (𝟙_ C) R S =
      (λ_ (R ⊗ S)).hom ≫ R ◁ (λ_ S).inv ≫ (ρ_ R).inv ▷ (𝟙_ C ⊗ S) := by
  simp only [crossing, BraidedCategory.braiding_tensor_left_hom, braiding_tensorUnit_left]
  monoidal

theorem crossing_unit (P Q : C) :
    (P ⊗ Q) ◁ (λ_ (𝟙_ C)).inv ≫ crossing P Q (𝟙_ C) (𝟙_ C) =
      (ρ_ (P ⊗ Q)).hom ≫ P ◁ (ρ_ Q).inv ≫ (λ_ P).inv ▷ (Q ⊗ 𝟙_ C) := by
  simp only [crossing, braiding_tensorUnit_right]
  monoidal

variable {c}

/-- Maps out of the cube of a universal target are fixed on triples of components when those out of
the square are fixed on pairs of components. -/
theorem IsUniversal.tensor₃_hom_ext (hc : c.IsUniversal) [∀ X : C, (tensorLeft X).IsLeftAdjoint]
    (hext : ∀ {X : C} (f g : c.pt ⊗ c.pt ⟶ X),
      (∀ (V W : C) [HasRightDual V] [HasRightDual W],
        (c.ι V ⊗ₘ c.ι W) ≫ f = (c.ι V ⊗ₘ c.ι W) ≫ g) → f = g)
    {X : C} (f g : (c.pt ⊗ c.pt) ⊗ c.pt ⟶ X)
    (h : ∀ (U V W : C) [HasRightDual U] [HasRightDual V] [HasRightDual W],
      ((c.ι U ⊗ₘ c.ι V) ⊗ₘ c.ι W) ≫ f = ((c.ι U ⊗ₘ c.ι V) ⊗ₘ c.ι W) ≫ g) : f = g := by
  refine hc.whiskerLeft_hom_ext _ fun W _ => ?_
  rw [← cancel_epi (β_ ((Wᘁ : C) ⊗ W) (c.pt ⊗ c.pt)).hom]
  let adj := Adjunction.ofIsLeftAdjoint (tensorLeft ((Wᘁ : C) ⊗ W))
  refine (adj.homEquiv _ _).injective (hext _ _ fun U V _ _ => ?_)
  rw [← adj.homEquiv_naturality_left, ← adj.homEquiv_naturality_left]
  congr 1
  simp only [curriedTensor_obj_map]
  rw [BraidedCategory.braiding_naturality_right_assoc,
    BraidedCategory.braiding_naturality_right_assoc]
  congr 1
  simpa [tensorHom_def (c.ι U ⊗ₘ c.ι V)] using h U V W

/-- A universal family on the pairs carries a product and a unit which make it the coend algebra. -/
theorem IsUniversal.exists_coendAlgebra (hc : c.IsUniversal)
    [∀ X : C, (tensorLeft X).IsLeftAdjoint] : Nonempty (CoendAlgebra C) := by
  have hn (V : C) [HasRightDual V] := hc.exists_desc_whiskerLeft ((Vᘁ : C) ⊗ V)
    (fun W _ => c.mulComponent V (Vᘁ : C) W (Wᘁ : C)) fun f => by
      simpa [id_tensorHom] using c.mulComponent_dinatural (𝟙 V) f (𝟙 (Vᘁ : C)) (fᘁ) (by simp)
        (rightAdjointMate_comp_evaluation f)
  choose n hn using hn
  obtain ⟨m, hm⟩ := hc.exists_desc_whiskerRight c.pt (fun V _ => n V) fun {V V'} _ _ f =>
    hc.whiskerLeft_hom_ext _ fun W _ => by
      rw [whisker_exchange_assoc, whisker_exchange_assoc, hn, hn]
      simpa [tensorHom_id] using c.mulComponent_dinatural f (𝟙 W) (fᘁ) (𝟙 (Wᘁ : C))
        (rightAdjointMate_comp_evaluation f) (by simp)
  have hmul (V V' W W' : C) [p : ExactPairing V V'] [q : ExactPairing W W'] :
      (c.ιPair V V' ⊗ₘ c.ιPair W W') ≫ m = c.mulComponent V V' W W' := by
    rw [tensorHom_def', Category.assoc]
    show _ ◁ @ι C _ _ c W ⟨W'⟩ ≫ @ι C _ _ c V ⟨V'⟩ ▷ c.pt ≫ m = _
    rw [@hm V ⟨V'⟩]
    exact @hn V ⟨V'⟩ W ⟨W'⟩
  have hext {X : C} (f g : c.pt ⊗ c.pt ⟶ X) (h : ∀ (V W : C) [HasRightDual V] [HasRightDual W],
      (c.ι V ⊗ₘ c.ι W) ≫ f = (c.ι V ⊗ₘ c.ι W) ≫ g) : f = g :=
    hc.whiskerRight_hom_ext _ fun V _ => hc.whiskerLeft_hom_ext _ fun W _ => by
      simpa [tensorHom_def'] using h V W
  have hu : ε_ (𝟙_ C) (𝟙_ C) = (ρ_ (𝟙_ C)).hom := rfl
  refine ⟨{
    toCoendCowedge := c
    isUniversal := hc
    tensor_hom_ext := hext
    monObj :=
      { one := (λ_ (𝟙_ C)).inv ≫ c.ιPair (𝟙_ C) (𝟙_ C)
        mul := m
        one_mul := hc.whiskerLeft_hom_ext _ fun W _ => ?_
        mul_one := hc.whiskerRight_hom_ext _ fun V _ => ?_
        mul_assoc := hc.tensor₃_hom_ext hext _ _ fun U V W _ _ _ => ?_ }
    mul_ι := fun V W _ _ => hmul V (Vᘁ : C) W (Wᘁ : C)
    one_ι := rfl }⟩
  · let _ : ExactPairing (𝟙_ C ⊗ W) ((Wᘁ : C) ⊗ 𝟙_ C) := ExactPairing.tensor
    have hd := c.ιPair_dinatural (λ_ W).hom (ρ_ (Wᘁ : C)).inv (by
      show _ ≫ @evaluation C _ _ (𝟙_ C ⊗ W) _ ExactPairing.tensor = _
      rw [ExactPairing.tensor_evaluation, hu]
      monoidal)
    change 𝟙_ C ◁ c.ιPair W (Wᘁ : C) ≫ _ ≫ m = 𝟙_ C ◁ c.ιPair W (Wᘁ : C) ≫ _
    rw [whisker_exchange_assoc, comp_whiskerRight_assoc, ← tensorHom_def_assoc, hmul,
      leftUnitor_naturality, mulComponent, reassoc_of% (unit_crossing (Wᘁ : C) W), ← hd,
      ← whiskerLeft_comp_assoc, Iso.inv_hom_id, whiskerLeft_id, Category.id_comp]
  · let _ : ExactPairing (V ⊗ 𝟙_ C) (𝟙_ C ⊗ (Vᘁ : C)) := ExactPairing.tensor
    have hd := c.ιPair_dinatural (ρ_ V).hom (λ_ (Vᘁ : C)).inv (by
      show _ ≫ @evaluation C _ _ (V ⊗ 𝟙_ C) _ ExactPairing.tensor = _
      rw [ExactPairing.tensor_evaluation, hu]
      monoidal)
    change c.ιPair V (Vᘁ : C) ▷ 𝟙_ C ≫ _ ≫ m = c.ιPair V (Vᘁ : C) ▷ 𝟙_ C ≫ _
    rw [← whisker_exchange_assoc, whiskerLeft_comp_assoc, ← tensorHom_def'_assoc, hmul,
      rightUnitor_naturality, mulComponent, reassoc_of% (crossing_unit (Vᘁ : C) V), ← hd,
      ← whiskerLeft_comp_assoc, Iso.inv_hom_id, whiskerLeft_id, Category.id_comp]
  · let _ : ExactPairing (U ⊗ V) ((Vᘁ : C) ⊗ (Uᘁ : C)) := ExactPairing.tensor
    let _ : ExactPairing (V ⊗ W) ((Wᘁ : C) ⊗ (Vᘁ : C)) := ExactPairing.tensor
    let _ : ExactPairing (U ⊗ V ⊗ W) (((Wᘁ : C) ⊗ (Vᘁ : C)) ⊗ (Uᘁ : C)) := ExactPairing.tensor
    let _ : ExactPairing ((U ⊗ V) ⊗ W) ((Wᘁ : C) ⊗ (Vᘁ : C) ⊗ (Uᘁ : C)) := ExactPairing.tensor
    have hd := c.ιPair_dinatural (α_ U V W).hom (α_ (Wᘁ : C) (Vᘁ : C) (Uᘁ : C)).hom
      (associator_evaluation U (Uᘁ : C) V (Vᘁ : C) W (Wᘁ : C))
    change ((c.ιPair U (Uᘁ : C) ⊗ₘ c.ιPair V (Vᘁ : C)) ⊗ₘ c.ιPair W (Wᘁ : C)) ≫ m ▷ _ ≫ m =
      ((c.ιPair U (Uᘁ : C) ⊗ₘ c.ιPair V (Vᘁ : C)) ⊗ₘ c.ιPair W (Wᘁ : C)) ≫ _ ≫ _ ◁ m ≫ m
    rw [tensorHom_comp_whiskerRight_assoc, hmul, mulComponent, associator_naturality_assoc,
      tensorHom_comp_whiskerLeft_assoc, hmul, mulComponent, ← whiskerRight_comp_tensorHom_assoc,
      ← whiskerLeft_comp_tensorHom_assoc, hmul, hmul, mulComponent, mulComponent,
      ← reassoc_of% (crossing_assoc (Uᘁ : C) U (Vᘁ : C) V (Wᘁ : C) W), hd,
      ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp]

end Canon.CoendCowedge

end
