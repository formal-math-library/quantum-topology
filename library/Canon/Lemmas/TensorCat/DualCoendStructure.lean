import Canon.TensorCat.CoendAntipode
import Canon.TensorCat.DualCoendAntipode
import Canon.TensorCat.ThreeModular
import Canon.Lemmas.CategoryTheory.LeftDualMonoidal
import Canon.Lemmas.TensorCat.DoubleDualLoop
import Canon.Lemmas.TensorCat.DualCoendMul
import Canon.Lemmas.TensorCat.DualCoendTensor

/-!
# The structure morphisms of the coend of `X ⊗ X∨`

In a braided category with duals a coend of `X ⊗ X∨` carries a comultiplication, a counit, a
multiplication and an antipode, and the antipode given by its tangle satisfies both laws of the
Hopf algebra axiom.

* `TensorCat.IsDinaturalDual.coendComulLeg`, `TensorCat.IsDinaturalDual.dualCoendBraidLM_left`,
  `TensorCat.IsDinaturalDual.dualCoendBraidLM_right`,
  `TensorCat.IsDinaturalDual.dualCoendAntipodeTangle`: the morphisms that give the comultiplication,
  the multiplication and the antipode are dinatural.
* `TensorCat.IsDualCoend.exists_coendComul`, `TensorCat.IsDualCoend.exists_isCoendCounit`,
  `TensorCat.IsDualCoend.exists_isDualCoendMul`,
  `TensorCat.IsDualCoend.exists_isDualCoendAntipode`: existence.
* `TensorCat.dualCoendAntipodeTangle_laws`, `TensorCat.IsDualCoendAntipode.isCoendAntipode`: both
  convolution laws.
-/

universe v₁ v₂ u₁ u₂

namespace TensorCat

open CategoryTheory MonoidalCategory

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]

section Dinatural

variable [LeftRigidCategory C] {D : Type u₂} [Category.{v₂} D] {ι : C ⥤ D} {Z : D}
  {i : ∀ L : C, ι.obj (L ⊗ (ᘁL : C)) ⟶ Z}

/-- The coproduct of the legs is dinatural. -/
theorem IsDinaturalDual.coendComulLeg [MonoidalCategory D] [ι.Monoidal]
    (hi : IsDinaturalDual ι i) :
    IsDinaturalDual ι fun X => ι.map (coendComulLeg X) ≫ Functor.OplaxMonoidal.δ ι _ _ ≫
      (i X ⊗ₘ i X) := by
  intro A B f
  let u (X : C) : A ⊗ (ᘁB : C) ⟶ (A ⊗ (ᘁX : C)) ⊗ (X ⊗ (ᘁB : C)) :=
    𝟙 _ ⊗≫ (A ◁ η_ (ᘁX : C) X) ▷ (ᘁB : C) ⊗≫ 𝟙 _
  have h1 : f ▷ (ᘁB : C) ≫ TensorCat.coendComulLeg B =
      u B ≫ (f ▷ (ᘁB : C)) ▷ (B ⊗ (ᘁB : C)) := by
    calc _ = 𝟙 _ ⊗≫ (f ▷ 𝟙_ C ≫ B ◁ η_ (ᘁB : C) B) ▷ (ᘁB : C) ⊗≫ 𝟙 _ := by
          simp only [TensorCat.coendComulLeg]; monoidal
      _ = _ := by rw [← whisker_exchange]; monoidal
  have h2 : u B ≫ (A ◁ (ᘁf)) ▷ (B ⊗ (ᘁB : C)) = u A ≫ (A ⊗ (ᘁA : C)) ◁ (f ▷ (ᘁB : C)) := by
    calc _ = 𝟙 _ ⊗≫ (A ◁ (η_ (ᘁB : C) B ≫ (ᘁf) ▷ B)) ▷ (ᘁB : C) ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by rw [coevaluation_comp_leftAdjointMate]; monoidal
  have h3 : u A ≫ (A ⊗ (ᘁA : C)) ◁ (A ◁ (ᘁf)) = A ◁ (ᘁf) ≫ TensorCat.coendComulLeg A := by
    calc _ = 𝟙 _ ⊗≫ ((A ◁ η_ (ᘁA : C) A) ▷ (ᘁB : C) ≫ (A ⊗ ((ᘁA : C) ⊗ A)) ◁ (ᘁf)) ⊗≫ 𝟙 _ := by
          monoidal
      _ = _ := by
          rw [← whisker_exchange]
          simp only [TensorCat.coendComulLeg]; monoidal
  calc _ = ι.map (u B) ≫ Functor.OplaxMonoidal.δ ι _ _ ≫ (ι.map (f ▷ (ᘁB : C)) ≫ i B ⊗ₘ i B) := by
        rw [← ι.map_comp_assoc, h1, ι.map_comp_assoc, ← Functor.OplaxMonoidal.δ_natural_left_assoc,
          whiskerRight_comp_tensorHom]
    _ = ι.map (u A) ≫ Functor.OplaxMonoidal.δ ι _ _ ≫ (i A ⊗ₘ ι.map (f ▷ (ᘁB : C)) ≫ i B) := by
        rw [hi f, ← whiskerRight_comp_tensorHom, Functor.OplaxMonoidal.δ_natural_left_assoc,
          ← ι.map_comp_assoc, h2, ι.map_comp_assoc, ← Functor.OplaxMonoidal.δ_natural_right_assoc,
          whiskerLeft_comp_tensorHom, hi f]
    _ = _ := by
        rw [hi f, ← whiskerLeft_comp_tensorHom, Functor.OplaxMonoidal.δ_natural_right_assoc,
          ← ι.map_comp_assoc, h3, ι.map_comp_assoc]

variable [BraidedCategory C]

/-- The product of the legs is dinatural in the first one. -/
theorem IsDinaturalDual.dualCoendBraidLM_left (hi : IsDinaturalDual ι i) {A B : C} (f : A ⟶ B)
    (Y : C) : ι.map ((f ▷ (ᘁB : C)) ▷ (Y ⊗ (ᘁY : C)) ≫ dualCoendBraidLM B Y) ≫ i (B ⊗ Y) =
      ι.map ((A ◁ (ᘁf)) ▷ (Y ⊗ (ᘁY : C)) ≫ dualCoendBraidLM A Y) ≫ i (A ⊗ Y) := by
  have nl : (leftDualTensorIso B Y).inv ≫ (ᘁ(f ▷ Y)) =
      (ᘁY : C) ◁ (ᘁf) ≫ (leftDualTensorIso A Y).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact (leftDualTensorIso_hom_natural_left f Y).symm
  let u : (A ⊗ (ᘁB : C)) ⊗ (Y ⊗ (ᘁY : C)) ⟶ (A ⊗ Y) ⊗ (ᘁ(B ⊗ Y) : C) :=
    𝟙 _ ⊗≫ A ◁ (β_ (ᘁB : C) (Y ⊗ (ᘁY : C))).hom ⊗≫ (A ⊗ Y) ◁ (leftDualTensorIso B Y).inv
  have h1 : (f ▷ (ᘁB : C)) ▷ (Y ⊗ (ᘁY : C)) ≫ dualCoendBraidLM B Y =
      u ≫ (f ▷ Y) ▷ (ᘁ(B ⊗ Y) : C) := by
    calc _ = 𝟙 _ ⊗≫ (f ▷ ((ᘁB : C) ⊗ Y ⊗ (ᘁY : C)) ≫
          B ◁ (β_ (ᘁB : C) (Y ⊗ (ᘁY : C))).hom) ⊗≫ (B ⊗ Y) ◁ (leftDualTensorIso B Y).inv := by
          simp only [dualCoendBraidLM]; monoidal
      _ = 𝟙 _ ⊗≫ A ◁ (β_ (ᘁB : C) (Y ⊗ (ᘁY : C))).hom ⊗≫
          ((f ▷ Y) ▷ ((ᘁY : C) ⊗ (ᘁB : C)) ≫ (B ⊗ Y) ◁ (leftDualTensorIso B Y).inv) := by
          rw [← whisker_exchange]; monoidal
      _ = _ := by rw [← whisker_exchange]; monoidal
  have h2 : (A ◁ (ᘁf)) ▷ (Y ⊗ (ᘁY : C)) ≫ dualCoendBraidLM A Y =
      u ≫ (A ⊗ Y) ◁ (ᘁ(f ▷ Y)) := by
    symm
    calc _ = 𝟙 _ ⊗≫ A ◁ (β_ (ᘁB : C) (Y ⊗ (ᘁY : C))).hom ⊗≫
          (A ⊗ Y) ◁ ((leftDualTensorIso B Y).inv ≫ (ᘁ(f ▷ Y))) := by monoidal
      _ = 𝟙 _ ⊗≫ A ◁ ((β_ (ᘁB : C) (Y ⊗ (ᘁY : C))).hom ≫ (Y ⊗ (ᘁY : C)) ◁ (ᘁf)) ⊗≫
          (A ⊗ Y) ◁ (leftDualTensorIso A Y).inv := by rw [nl]; monoidal
      _ = _ := by
          rw [← BraidedCategory.braiding_naturality_left]
          simp only [dualCoendBraidLM]; monoidal
  rw [h1, h2, ι.map_comp_assoc, ι.map_comp_assoc, hi (f ▷ Y)]

/-- The product of the legs is dinatural in the second one. -/
theorem IsDinaturalDual.dualCoendBraidLM_right (hi : IsDinaturalDual ι i) (X : C) {A B : C}
    (f : A ⟶ B) : ι.map ((X ⊗ (ᘁX : C)) ◁ (f ▷ (ᘁB : C)) ≫ dualCoendBraidLM X B) ≫ i (X ⊗ B) =
      ι.map ((X ⊗ (ᘁX : C)) ◁ (A ◁ (ᘁf)) ≫ dualCoendBraidLM X A) ≫ i (X ⊗ A) := by
  have nr : (leftDualTensorIso X B).inv ≫ (ᘁ(X ◁ f)) =
      (ᘁf) ▷ (ᘁX : C) ≫ (leftDualTensorIso X A).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact (leftDualTensorIso_hom_natural_right X f).symm
  let u : (X ⊗ (ᘁX : C)) ⊗ (A ⊗ (ᘁB : C)) ⟶ (X ⊗ A) ⊗ (ᘁ(X ⊗ B) : C) :=
    𝟙 _ ⊗≫ X ◁ (β_ (ᘁX : C) (A ⊗ (ᘁB : C))).hom ⊗≫ (X ⊗ A) ◁ (leftDualTensorIso X B).inv
  have h1 : (X ⊗ (ᘁX : C)) ◁ (f ▷ (ᘁB : C)) ≫ dualCoendBraidLM X B =
      u ≫ (X ◁ f) ▷ (ᘁ(X ⊗ B) : C) := by
    calc _ = 𝟙 _ ⊗≫ X ◁ ((ᘁX : C) ◁ (f ▷ (ᘁB : C)) ≫
          (β_ (ᘁX : C) (B ⊗ (ᘁB : C))).hom) ⊗≫ (X ⊗ B) ◁ (leftDualTensorIso X B).inv := by
          simp only [dualCoendBraidLM]; monoidal
      _ = 𝟙 _ ⊗≫ X ◁ (β_ (ᘁX : C) (A ⊗ (ᘁB : C))).hom ⊗≫
          ((X ◁ f) ▷ ((ᘁB : C) ⊗ (ᘁX : C)) ≫ (X ⊗ B) ◁ (leftDualTensorIso X B).inv) := by
          rw [BraidedCategory.braiding_naturality_right]; monoidal
      _ = _ := by rw [← whisker_exchange]; monoidal
  have h2 : (X ⊗ (ᘁX : C)) ◁ (A ◁ (ᘁf)) ≫ dualCoendBraidLM X A = u ≫ (X ⊗ A) ◁ (ᘁ(X ◁ f)) := by
    symm
    calc _ = 𝟙 _ ⊗≫ X ◁ (β_ (ᘁX : C) (A ⊗ (ᘁB : C))).hom ⊗≫
          (X ⊗ A) ◁ ((leftDualTensorIso X B).inv ≫ (ᘁ(X ◁ f))) := by monoidal
      _ = 𝟙 _ ⊗≫ X ◁ ((β_ (ᘁX : C) (A ⊗ (ᘁB : C))).hom ≫ (A ◁ (ᘁf)) ▷ (ᘁX : C)) ⊗≫
          (X ⊗ A) ◁ (leftDualTensorIso X A).inv := by rw [nr]; monoidal
      _ = _ := by
          rw [← BraidedCategory.braiding_naturality_right]
          simp only [dualCoendBraidLM]; monoidal
  rw [h1, h2, ι.map_comp_assoc, ι.map_comp_assoc, hi (X ◁ f)]

/-- The antipode of the legs is dinatural. -/
theorem IsDinaturalDual.dualCoendAntipodeTangle (hi : IsDinaturalDual ι i) :
    IsDinaturalDual ι fun L => ι.map (dualCoendAntipodeTangle L) ≫ i (ᘁL : C) := by
  intro A B f
  have h1 : f ▷ (ᘁB : C) ≫ TensorCat.dualCoendAntipodeTangle B =
      ((β_ A (ᘁB : C)).hom ≫ (ᘁB : C) ◁ leftDualLoop A (β_ A (ᘁA : C)).inv) ≫
        (ᘁB : C) ◁ (ᘁ(ᘁf)) := by
    rw [TensorCat.dualCoendAntipodeTangle, BraidedCategory.braiding_naturality_left_assoc,
      ← MonoidalCategory.whiskerLeft_comp, leftDualLoop_braiding_inv_naturality,
      MonoidalCategory.whiskerLeft_comp, Category.assoc]
  have h2 : A ◁ (ᘁf) ≫ TensorCat.dualCoendAntipodeTangle A =
      ((β_ A (ᘁB : C)).hom ≫ (ᘁB : C) ◁ leftDualLoop A (β_ A (ᘁA : C)).inv) ≫
        (ᘁf) ▷ (ᘁ(ᘁA : C) : C) := by
    rw [TensorCat.dualCoendAntipodeTangle, BraidedCategory.braiding_naturality_right_assoc,
      ← whisker_exchange, Category.assoc]
  rw [← ι.map_comp_assoc, ← ι.map_comp_assoc, h1, h2]
  simp only [ι.map_comp, Category.assoc, hi (ᘁf)]

end Dinatural

section Existence

variable [LeftRigidCategory C] {F : C} {i : ∀ L : C, L ⊗ (ᘁL : C) ⟶ F}

/-- The coend has a comultiplication. -/
theorem IsDualCoend.exists_coendComul (hF : IsDualCoend (𝟭 C) F i) :
    ∃ Δ : F ⟶ F ⊗ F, ∀ X : C, i X ≫ Δ = coendComulLeg X ≫ (i X ⊗ₘ i X) := by
  have hdin : IsDinaturalDual (𝟭 C) fun X : C => coendComulLeg X ≫ (i X ⊗ₘ i X) := by
    simpa using hF.1.coendComulLeg
  exact (hF.2 _ hdin).exists

/-- The coend has a counit. -/
theorem IsDualCoend.exists_isCoendCounit (hF : IsDualCoend (𝟭 C) F i) :
    ∃ e : F ⟶ 𝟙_ C, IsCoendCounit (𝟭 C) F i e := by
  obtain ⟨e, he, -⟩ := hF.2 (Z := 𝟙_ C) (fun L => ε_ (ᘁL : C) L) fun A B f =>
    (leftAdjointMate_comp_evaluation f).symm
  exact ⟨e, hF, fun X => by simpa using he X⟩

variable [BraidedCategory C]

/-- The coend of a rigid category has a multiplication. -/
theorem IsDualCoend.exists_isDualCoendMul [RightRigidCategory C] (hF : IsDualCoend (𝟭 C) F i) :
    ∃ m : F ⊗ F ⟶ F, IsDualCoendMul (𝟭 C) hF m := by
  obtain ⟨m, hm, -⟩ := hF.existsUnique_tensorHom_comp
    (fun X Y => dualCoendBraidLM X Y ≫ i (X ⊗ Y))
    (fun A B f Y => by simpa using hF.1.dualCoendBraidLM_left f Y)
    fun X A B f => by simpa using hF.1.dualCoendBraidLM_right X f
  exact ⟨m, (isDualCoendMul_iff_LM m).2 fun L M => by simpa using hm L M⟩

/-- The coend has an antipode. -/
theorem IsDualCoend.exists_isDualCoendAntipode (hF : IsDualCoend (𝟭 C) F i) :
    ∃ γ : F ⟶ F, IsDualCoendAntipode (𝟭 C) F i γ :=
  (hF.2 _ hF.1.dualCoendAntipodeTangle).exists.imp fun _ hγ => ⟨hF, hγ⟩

end Existence

section Convolution

variable [BraidedCategory C] [LeftRigidCategory C]

/-- The dual of the unit object in the left rigid structure of `C`. -/
@[instance_reducible]
private def dualUnit : HasLeftDual (𝟙_ C) :=
  LeftRigidCategory.leftDual _

attribute [local instance] dualUnit

/-- The coevaluation of `L` followed by the crossing and the loop through the inverse crossing is
the coevaluation of `L∨`. -/
private theorem coevaluation_comp_braiding_loop (L : C) :
    η_ (ᘁL : C) L ≫ (β_ (ᘁL : C) L).hom ≫ leftDualLoop L (β_ L (ᘁL : C)).inv ▷ (ᘁL : C) =
      η_ (ᘁ(ᘁL : C) : C) (ᘁL : C) := by
  let P := @BraidedCategory.exactPairing_swap C _ _ (reverseBraiding C) (ᘁL : C) L _
  have he : @ExactPairing.evaluation C _ _ L (ᘁL : C) P = (β_ L (ᘁL : C)).inv ≫ ε_ (ᘁL : C) L :=
    rfl
  have hc : @ExactPairing.coevaluation C _ _ L (ᘁL : C) P =
      η_ (ᘁL : C) L ≫ (β_ (ᘁL : C) L).hom := rfl
  have hs := @ExactPairing.coevaluation_evaluation'' C _ _ L (ᘁL : C) P
  rw [he, hc] at hs
  calc η_ (ᘁL : C) L ≫ (β_ (ᘁL : C) L).hom ≫ leftDualLoop L (β_ L (ᘁL : C)).inv ▷ (ᘁL : C)
      = 𝟙 _ ⊗≫ (η_ (ᘁL : C) L ≫ (β_ (ᘁL : C) L).hom ≫
          ((λ_ L).inv ≫ η_ (ᘁ(ᘁL : C) : C) (ᘁL : C) ▷ L) ▷ (ᘁL : C)) ⊗≫
          (ᘁ(ᘁL : C) : C) ◁ (((β_ L (ᘁL : C)).inv ≫ ε_ (ᘁL : C) L) ▷ (ᘁL : C)) ⊗≫ 𝟙 _ := by
        dsimp only [leftDualLoop]
        monoidal
    _ = 𝟙 _ ⊗≫ (η_ (ᘁ(ᘁL : C) : C) (ᘁL : C) ▷ 𝟙_ C ≫
          ((ᘁ(ᘁL : C) : C) ⊗ (ᘁL : C)) ◁ (η_ (ᘁL : C) L ≫ (β_ (ᘁL : C) L).hom)) ⊗≫
          (ᘁ(ᘁL : C) : C) ◁ (((β_ L (ᘁL : C)).inv ≫ ε_ (ᘁL : C) L) ▷ (ᘁL : C)) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
        monoidal
    _ = 𝟙 _ ⊗≫ η_ (ᘁ(ᘁL : C) : C) (ᘁL : C) ⊗≫ (ᘁ(ᘁL : C) : C) ◁
          ((ᘁL : C) ◁ (η_ (ᘁL : C) L ≫ (β_ (ᘁL : C) L).hom) ⊗≫
            ((β_ L (ᘁL : C)).inv ≫ ε_ (ᘁL : C) L) ▷ (ᘁL : C)) ⊗≫ 𝟙 _ := by
        monoidal
    _ = _ := by
        rw [hs]
        monoidal

/-- The tangle of the antipode undoes the coevaluation after the braid of the multiplication. -/
private theorem coevaluation_comp_antipode_braid (L : C) :
    η_ (ᘁL : C) L ▷ (ᘁL : C) ≫ (α_ (ᘁL : C) L (ᘁL : C)).hom ≫
      (ᘁL : C) ◁ dualCoendAntipodeTangle L ≫
      (β_ (ᘁL : C) ((ᘁL : C) ⊗ (ᘁ(ᘁL : C) : C))).hom ≫
      (α_ (ᘁL : C) (ᘁ(ᘁL : C) : C) (ᘁL : C)).hom =
    (λ_ (ᘁL : C)).hom ≫ (ρ_ (ᘁL : C)).inv ≫
      (ᘁL : C) ◁ η_ (ᘁ(ᘁL : C) : C) (ᘁL : C) := by
  have yb := BraidedCategory.yang_baxter (ᘁL : C) L (ᘁL : C)
  have nat : η_ (ᘁL : C) L ▷ (ᘁL : C) ≫ (β_ ((ᘁL : C) ⊗ L) (ᘁL : C)).hom =
      (β_ (𝟙_ C) (ᘁL : C)).hom ≫ (ᘁL : C) ◁ η_ (ᘁL : C) L :=
    BraidedCategory.braiding_naturality_left _ _
  rw [BraidedCategory.braiding_naturality_right_assoc, dualCoendAntipodeTangle,
    BraidedCategory.braiding_tensor_right_hom]
  simp only [comp_whiskerRight, Category.assoc, Iso.hom_inv_id_assoc]
  calc _ = η_ (ᘁL : C) L ▷ (ᘁL : C) ≫ ((α_ (ᘁL : C) L (ᘁL : C)).hom ≫
        ((α_ (ᘁL : C) L (ᘁL : C)).inv ≫ (β_ (ᘁL : C) L).hom ▷ (ᘁL : C) ≫
          (α_ L (ᘁL : C) (ᘁL : C)).hom ≫ L ◁ (β_ (ᘁL : C) (ᘁL : C)).hom ≫
          (α_ L (ᘁL : C) (ᘁL : C)).inv ≫ (β_ L (ᘁL : C)).hom ▷ (ᘁL : C) ≫
          (α_ (ᘁL : C) L (ᘁL : C)).hom)) ≫
        (ᘁL : C) ◁ leftDualLoop L (β_ L (ᘁL : C)).inv ▷ (ᘁL : C) := by monoidal
    _ = η_ (ᘁL : C) L ▷ (ᘁL : C) ≫ (β_ ((ᘁL : C) ⊗ L) (ᘁL : C)).hom ≫
        (ᘁL : C) ◁ ((β_ (ᘁL : C) L).hom ≫
          leftDualLoop L (β_ L (ᘁL : C)).inv ▷ (ᘁL : C)) := by
      rw [BraidedCategory.braiding_tensor_left_hom]
      simp only [Category.assoc] at yb ⊢
      simp [← reassoc_of% yb]
    _ = (β_ (𝟙_ C) (ᘁL : C)).hom ≫ (ᘁL : C) ◁ (η_ (ᘁL : C) L ≫ (β_ (ᘁL : C) L).hom ≫
          leftDualLoop L (β_ L (ᘁL : C)).inv ▷ (ᘁL : C)) := by
      rw [reassoc_of% nat, ← MonoidalCategory.whiskerLeft_comp]
    _ = _ := by
      rw [coevaluation_comp_braiding_loop, braiding_tensorUnit_left, Category.assoc]

omit [BraidedCategory C] in
/-- The transpose of `ev_L` is the coevaluation of `L∨`, up to the dual of the unit object. -/
private theorem unit_comp_mate_evaluation (L : C) :
    η_ (ᘁ(𝟙_ C) : C) (𝟙_ C) ≫ (ρ_ (ᘁ(𝟙_ C) : C)).hom ≫ (ᘁ(ε_ (ᘁL : C) L)) =
      η_ (ᘁ(ᘁL : C) : C) (ᘁL : C) ≫ (leftDualTensorIso L (ᘁL : C)).inv := by
  apply eq_of_whiskerLeft_comp_evaluation_eq (B := L ⊗ (ᘁL : C))
    (B' := (ᘁ(L ⊗ (ᘁL : C)) : C))
  have hd : (L ⊗ (ᘁL : C)) ◁ (leftDualTensorIso L (ᘁL : C)).inv ≫
      ε_ (ᘁ(L ⊗ (ᘁL : C)) : C) (L ⊗ (ᘁL : C)) =
      𝟙 _ ⊗≫ L ◁ (ε_ (ᘁ(ᘁL : C) : C) (ᘁL : C) ▷ (ᘁL : C)) ⊗≫ ε_ (ᘁL : C) L := by
    have := @leftAdjointMate_comp_evaluation C _ _ (L ⊗ (ᘁL : C)) (L ⊗ (ᘁL : C)) _
      ⟨(ᘁ(ᘁL : C) : C) ⊗ (ᘁL : C)⟩ (𝟙 _)
    simp only [id_whiskerRight, Category.id_comp] at this
    exact this
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [hd, leftAdjointMate_comp_evaluation]
  calc (L ⊗ (ᘁL : C)) ◁ η_ (ᘁ(𝟙_ C) : C) (𝟙_ C) ≫
        (L ⊗ (ᘁL : C)) ◁ (ρ_ (ᘁ(𝟙_ C) : C)).hom ≫
          ε_ (ᘁL : C) L ▷ (ᘁ(𝟙_ C) : C) ≫ ε_ (ᘁ(𝟙_ C) : C) (𝟙_ C)
      = 𝟙 _ ⊗≫ ((L ⊗ (ᘁL : C)) ◁ η_ (ᘁ(𝟙_ C) : C) (𝟙_ C) ≫
          ε_ (ᘁL : C) L ▷ ((ᘁ(𝟙_ C) : C) ⊗ 𝟙_ C)) ⊗≫
            ε_ (ᘁ(𝟙_ C) : C) (𝟙_ C) ▷ 𝟙_ C ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ ε_ (ᘁL : C) L ⊗≫ (𝟙_ C ◁ η_ (ᘁ(𝟙_ C) : C) (𝟙_ C) ≫ (α_ _ _ _).inv ≫
          ε_ (ᘁ(𝟙_ C) : C) (𝟙_ C) ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ L ◁ ((ᘁL : C) ◁ η_ (ᘁ(ᘁL : C) : C) (ᘁL : C) ⊗≫
          ε_ (ᘁ(ᘁL : C) : C) (ᘁL : C) ▷ (ᘁL : C)) ⊗≫ ε_ (ᘁL : C) L ⊗≫ 𝟙 _ := by
        rw [ExactPairing.coevaluation_evaluation'']
        rw [ExactPairing.coevaluation_evaluation]
        monoidal
    _ = _ := by monoidal

/-- The tangle of the antipode on the left of the coevaluation, after the crossing of the
product, is the coevaluation through the crossing next to the loop. -/
private theorem coevaluation_comp_tangle_whiskerRight_braid (L : C) :
    (ρ_ L).inv ≫ L ◁ η_ (ᘁL : C) L ≫ (α_ L (ᘁL : C) L).inv ≫ dualCoendAntipodeTangle L ▷ L ≫
      (β_ ((ᘁL : C) ⊗ (ᘁ(ᘁL : C) : C)) L).hom =
    (λ_ L).inv ≫ (η_ (ᘁL : C) L ≫ (β_ (ᘁL : C) L).hom) ▷ L ≫ (α_ L (ᘁL : C) L).hom ≫
      L ◁ (ᘁL : C) ◁ leftDualLoop L (β_ L (ᘁL : C)).inv := by
  have yb := BraidedCategory.yang_baxter L (ᘁL : C) L
  have nat : L ◁ η_ (ᘁL : C) L ≫ (β_ L ((ᘁL : C) ⊗ L)).hom =
      (β_ L (𝟙_ C)).hom ≫ η_ (ᘁL : C) L ▷ L :=
    BraidedCategory.braiding_naturality_right _ _
  have natl : dualCoendAntipodeTangle L ▷ L ≫ (β_ ((ᘁL : C) ⊗ (ᘁ(ᘁL : C) : C)) L).hom =
      (β_ (L ⊗ (ᘁL : C)) L).hom ≫ L ◁ dualCoendAntipodeTangle L :=
    BraidedCategory.braiding_naturality_left _ _
  rw [natl, dualCoendAntipodeTangle, BraidedCategory.braiding_tensor_left_hom]
  calc _ = (ρ_ L).inv ≫ L ◁ η_ (ᘁL : C) L ≫ (L ◁ (β_ (ᘁL : C) L).hom ≫
          (α_ L L (ᘁL : C)).inv ≫ (β_ L L).hom ▷ (ᘁL : C) ≫ (α_ L L (ᘁL : C)).hom ≫
          L ◁ (β_ L (ᘁL : C)).hom) ≫ L ◁ (ᘁL : C) ◁ leftDualLoop L (β_ L (ᘁL : C)).inv := by
        simp
    _ = (ρ_ L).inv ≫ L ◁ η_ (ᘁL : C) L ≫ (β_ L ((ᘁL : C) ⊗ L)).hom ≫
          (β_ (ᘁL : C) L).hom ▷ L ≫ (α_ L (ᘁL : C) L).hom ≫
          L ◁ (ᘁL : C) ◁ leftDualLoop L (β_ L (ᘁL : C)).inv := by
        rw [BraidedCategory.braiding_tensor_right_hom]
        simp only [Category.assoc]
        rw [reassoc_of% yb]
    _ = _ := by
        rw [reassoc_of% nat, braiding_tensorUnit_right]
        simp [comp_whiskerRight]

/-- The coevaluation through the crossing and the loop, composed with its transpose, is the
evaluation. -/
private theorem loop_comp_mate_coevaluation (L : C) :
    leftDualLoop L (β_ L (ᘁL : C)).inv ▷ (ᘁL : C) ≫ (leftDualTensorIso L (ᘁL : C)).inv ≫
      (ᘁ(η_ (ᘁL : C) L ≫ (β_ (ᘁL : C) L).hom)) =
    ε_ (ᘁL : C) L ≫ η_ (ᘁ(𝟙_ C) : C) (𝟙_ C) ≫ (ρ_ (ᘁ(𝟙_ C) : C)).hom := by
  let P := @BraidedCategory.exactPairing_swap C _ _ (reverseBraiding C) (ᘁL : C) L _
  have he : @ExactPairing.evaluation C _ _ L (ᘁL : C) P = (β_ L (ᘁL : C)).inv ≫ ε_ (ᘁL : C) L :=
    rfl
  have hc : @ExactPairing.coevaluation C _ _ L (ᘁL : C) P =
      η_ (ᘁL : C) L ≫ (β_ (ᘁL : C) L).hom := rfl
  have hs := @ExactPairing.evaluation_coevaluation C _ _ L (ᘁL : C) P
  rw [he, hc] at hs
  apply hom_ext_whiskerLeft_comp_evaluation
  obtain ⟨u, hu⟩ : ∃ u : L ⟶ (ᘁ(ᘁL : C) : C), u = leftDualLoop L (β_ L (ᘁL : C)).inv := ⟨_, rfl⟩
  have hue : (ᘁL : C) ◁ u ≫ ε_ (ᘁ(ᘁL : C) : C) (ᘁL : C) =
      (β_ L (ᘁL : C)).inv ≫ ε_ (ᘁL : C) L := by
    rw [hu, whiskerLeft_leftDualLoop_comp_evaluation]
  rw [← hu]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [leftAdjointMate_comp_evaluation, whisker_exchange_assoc, whisker_exchange_assoc,
    leftDualTensorIso_inv_comp_evaluation]
  calc _ = 𝟙 _ ⊗≫ ((η_ (ᘁL : C) L ≫ (β_ (ᘁL : C) L).hom) ▷ L ⊗≫
          L ◁ ((ᘁL : C) ◁ u ≫ ε_ (ᘁ(ᘁL : C) : C) (ᘁL : C))) ▷ (ᘁL : C) ⊗≫
          ε_ (ᘁL : C) L ⊗≫ 𝟙 _ := by
        monoidal
    _ = 𝟙 _ ⊗≫ ((η_ (ᘁL : C) L ≫ (β_ (ᘁL : C) L).hom) ▷ L ≫ (α_ L (ᘁL : C) L).hom ≫
          L ◁ ((β_ L (ᘁL : C)).inv ≫ ε_ (ᘁL : C) L)) ▷ (ᘁL : C) ⊗≫
          ε_ (ᘁL : C) L ⊗≫ 𝟙 _ := by
        rw [hue]; monoidal
    _ = 𝟙 _ ⊗≫ 𝟙_ C ◁ ε_ (ᘁL : C) L ⊗≫ (𝟙_ C ◁ η_ (ᘁ(𝟙_ C) : C) (𝟙_ C) ≫ (α_ _ _ _).inv ≫
          ε_ (ᘁ(𝟙_ C) : C) (𝟙_ C) ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
        rw [hs, ExactPairing.coevaluation_evaluation]; monoidal
    _ = _ := by monoidal

variable {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] {ι : C ⥤ D} [ι.Monoidal] {F : D}
  {i : ∀ L : C, ι.obj (L ⊗ (ᘁL : C)) ⟶ F}

/-- On a dinatural family with the product of the coend, the antipode given by its tangle satisfies
both laws of the Hopf algebra axiom. -/
theorem dualCoendAntipodeTangle_laws (hd : IsDinaturalDual ι i) {γ : F ⟶ F}
    (hγ : ∀ L : C, i L ≫ γ = ι.map (dualCoendAntipodeTangle L) ≫ i (ᘁL : C))
    {m : F ⊗ F ⟶ F}
    (hm : ∀ L M : C, (i L ⊗ₘ i M) ≫ m =
      Functor.LaxMonoidal.μ ι _ _ ≫ ι.map (dualCoendBraidLM L M) ≫ i (L ⊗ M))
    (hm' : ∀ L M : C, (i L ⊗ₘ i M) ≫ m =
      Functor.LaxMonoidal.μ ι _ _ ≫ ι.map (dualCoendBraidML L M) ≫ i (M ⊗ L)) (L : C) :
    ι.map (coendComulLeg L) ≫ Functor.OplaxMonoidal.δ ι _ _ ≫ ((i L ≫ γ) ⊗ₘ i L) ≫ m =
        ι.map (ε_ (ᘁL : C) L) ≫ Functor.OplaxMonoidal.η ι ≫ coendUnit ι i ∧
      ι.map (coendComulLeg L) ≫ Functor.OplaxMonoidal.δ ι _ _ ≫
          (i L ⊗ₘ (i L ≫ γ)) ≫ m =
        ι.map (ε_ (ᘁL : C) L) ≫ Functor.OplaxMonoidal.η ι ≫ coendUnit ι i := by
  have hu : ι.map (ε_ (ᘁL : C) L) ≫ Functor.OplaxMonoidal.η ι ≫ coendUnit ι i =
      ι.map (ε_ (ᘁL : C) L ≫ η_ (ᘁ(𝟙_ C) : C) (𝟙_ C) ≫ (ρ_ (ᘁ(𝟙_ C) : C)).hom ≫
        (λ_ (ᘁ(𝟙_ C) : C)).inv) ≫ i (𝟙_ C) := by
    rw [coendUnit, Functor.Monoidal.η_ε_assoc, ← ι.map_comp_assoc]
  rw [hu]
  constructor
  · have h1 : ((i L ≫ γ) ⊗ₘ i L) = ι.map (dualCoendAntipodeTangle L) ▷ ι.obj (L ⊗ (ᘁL : C)) ≫
        (i (ᘁL : C) ⊗ₘ i L) := by
      rw [hγ, whiskerRight_comp_tensorHom]
    have h2 : coendComulLeg L ≫ dualCoendAntipodeTangle L ▷ (L ⊗ (ᘁL : C)) ≫
        dualCoendBraidML (ᘁL : C) L =
      (λ_ (L ⊗ (ᘁL : C))).inv ≫
        𝟙_ C ◁ (leftDualLoop L (β_ L (ᘁL : C)).inv ▷ (ᘁL : C) ≫
          (leftDualTensorIso L (ᘁL : C)).inv) ≫
        (η_ (ᘁL : C) L ≫ (β_ (ᘁL : C) L).hom) ▷ (ᘁ(L ⊗ (ᘁL : C)) : C) := by
      rw [whisker_exchange]
      calc _ = ((ρ_ L).inv ≫ L ◁ η_ (ᘁL : C) L ≫ (α_ L (ᘁL : C) L).inv ≫
            dualCoendAntipodeTangle L ▷ L ≫
            (β_ ((ᘁL : C) ⊗ (ᘁ(ᘁL : C) : C)) L).hom) ▷ (ᘁL : C) ⊗≫
            (L ⊗ (ᘁL : C)) ◁ (leftDualTensorIso L (ᘁL : C)).inv := by
            simp only [coendComulLeg, dualCoendBraidML]; monoidal
        _ = _ := by
            rw [coevaluation_comp_tangle_whiskerRight_braid]; monoidal
    rw [h1, Category.assoc, hm', Functor.LaxMonoidal.μ_natural_left_assoc,
      Functor.Monoidal.δ_μ_assoc, ← ι.map_comp_assoc, ← ι.map_comp_assoc, Category.assoc, h2,
      ι.map_comp, ι.map_comp, Category.assoc, Category.assoc,
      hd (η_ (ᘁL : C) L ≫ (β_ (ᘁL : C) L).hom), ← ι.map_comp_assoc, ← ι.map_comp_assoc,
      Category.assoc, ← MonoidalCategory.whiskerLeft_comp, Category.assoc,
      loop_comp_mate_coevaluation]
    congr 2
    rw [← leftUnitor_inv_naturality]
    simp
  · have h1 : (i L ⊗ₘ (i L ≫ γ)) = ι.obj (L ⊗ (ᘁL : C)) ◁ ι.map (dualCoendAntipodeTangle L) ≫
        (i L ⊗ₘ i (ᘁL : C)) := by
      rw [hγ, whiskerLeft_comp_tensorHom]
    have h2 : coendComulLeg L ≫ (L ⊗ (ᘁL : C)) ◁ dualCoendAntipodeTangle L ≫
        dualCoendBraidLM L (ᘁL : C) =
        (ρ_ (L ⊗ (ᘁL : C))).inv ≫ (L ⊗ (ᘁL : C)) ◁
          (η_ (ᘁ(𝟙_ C) : C) (𝟙_ C) ≫ (ρ_ (ᘁ(𝟙_ C) : C)).hom) ≫
            (L ⊗ (ᘁL : C)) ◁ (ᘁ(ε_ (ᘁL : C) L)) := by
      rw [← MonoidalCategory.whiskerLeft_comp, Category.assoc, unit_comp_mate_evaluation]
      calc _ = L ◁ ((λ_ (ᘁL : C)).inv ≫ η_ (ᘁL : C) L ▷ (ᘁL : C) ≫
            (α_ (ᘁL : C) L (ᘁL : C)).hom ≫ (ᘁL : C) ◁ dualCoendAntipodeTangle L ≫
            (β_ (ᘁL : C) ((ᘁL : C) ⊗ (ᘁ(ᘁL : C) : C))).hom ≫
            (α_ (ᘁL : C) (ᘁ(ᘁL : C) : C) (ᘁL : C)).hom) ≫
            (α_ L (ᘁL : C) ((ᘁ(ᘁL : C) : C) ⊗ (ᘁL : C))).inv ≫
            (L ⊗ (ᘁL : C)) ◁ (leftDualTensorIso L (ᘁL : C)).inv := by
            dsimp only [coendComulLeg, dualCoendBraidLM]
            monoidal
        _ = _ := by
            rw [coevaluation_comp_antipode_braid]
            monoidal
    rw [h1, Category.assoc, hm, Functor.LaxMonoidal.μ_natural_right_assoc,
      Functor.Monoidal.δ_μ_assoc, ← ι.map_comp_assoc, ← ι.map_comp_assoc, Category.assoc, h2,
      ι.map_comp, ι.map_comp, Category.assoc, Category.assoc, ← hd (ε_ (ᘁL : C) L),
      ← ι.map_comp_assoc, ← ι.map_comp_assoc, Category.assoc, whisker_exchange]
    congr 2
    monoidal

/-- The antipode given by its tangle satisfies both laws of the Hopf algebra axiom. -/
theorem IsDualCoendAntipode.isCoendAntipode {γ : F ⟶ F} (hγ : IsDualCoendAntipode ι F i γ)
    {hF : IsDualCoend ι F i} {m : F ⊗ F ⟶ F} (hm : IsDualCoendMul ι hF m) :
    IsCoendAntipode ι hm γ :=
  dualCoendAntipodeTangle_laws hF.1 hγ.2 (fun L M => (hm L M).1) fun L M => (hm L M).2

end Convolution

end TensorCat
