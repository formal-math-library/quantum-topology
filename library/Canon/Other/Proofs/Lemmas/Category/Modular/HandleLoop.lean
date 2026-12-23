import Canon.Other.Proofs.Lemmas.Category.Modular.Encircling

/-!
# A loop round one strand below and above a morphism

Summed in the Kirby colour, a loop that goes one way round a strand below an endomorphism and the
other way round it above closes that strand of the endomorphism and cuts it, at the cost of the
dimension of the category over that of the colour. This is the step that evaluates a handle.

## Main results

* `Canon.rightPartialTrace_inv_monodromy_comp`: a loop round a strand backwards is one round its
  dual.
* `Canon.sum_qdim_smul_rightPartialTrace_conjMonodromy`: the cut.
-/

open CategoryTheory MonoidalCategory

namespace Canon

universe w v u

section Ribbon

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The double braiding of a loop with two strands, on the second strand conjugated. -/
theorem monodromy_tensor_left (U X a : C) :
    (β_ (U ⊗ X) a).hom ≫ (β_ a (U ⊗ X)).hom =
      (α_ U X a).hom ≫ U ◁ (β_ X a).hom ≫ (α_ U a X).inv ≫
        ((β_ U a).hom ≫ (β_ a U).hom) ▷ X ≫
        (α_ U a X).hom ≫ U ◁ (β_ a X).hom ≫ (α_ U X a).inv := by
  simp [BraidedCategory.braiding_tensor_right_hom, BraidedCategory.braiding_tensor_left_hom]

/-- Conjugated by the crossing with a further strand, a morphism on two strands lies beside it. -/
theorem conj_braiding_eq {U X a : C} (K : U ⊗ a ⟶ U ⊗ a) :
    (α_ U X a).hom ≫ U ◁ (β_ a X).inv ≫ (α_ U a X).inv ≫ K ▷ X ≫
        (α_ U a X).hom ≫ U ◁ (β_ a X).hom ≫ (α_ U X a).inv =
      (β_ U X).hom ▷ a ≫ ((α_ X U a).hom ≫ X ◁ K ≫ (α_ X U a).inv) ≫ (β_ U X).inv ▷ a := by
  have h : (α_ U a X).hom ≫ U ◁ (β_ a X).hom ≫ (α_ U X a).inv =
      (β_ (U ⊗ a) X).hom ≫ (α_ X U a).inv ≫ (β_ U X).inv ▷ a := by
    simp [BraidedCategory.braiding_tensor_left_hom]
  have h' : (α_ U X a).hom ≫ U ◁ (β_ a X).inv ≫ (α_ U a X).inv =
      (β_ U X).hom ▷ a ≫ (α_ X U a).hom ≫ (β_ (U ⊗ a) X).inv := by
    simp [BraidedCategory.braiding_tensor_left_inv]
  rw [h, reassoc_of% h', BraidedCategory.braiding_naturality_left_assoc, Iso.inv_hom_id_assoc]
  simp only [Category.assoc]

variable [RightRigidCategory C] [PivotalCategory C]

/-- A morphism conjugated by the crossing with a further strand closes up beside that strand. -/
theorem rightPartialTrace_conj_braiding {U X a : C} (K : U ⊗ a ⟶ U ⊗ a) :
    rightPartialTrace a ((α_ U X a).hom ≫ U ◁ (β_ a X).inv ≫ (α_ U a X).inv ≫ K ▷ X ≫
      (α_ U a X).hom ≫ U ◁ (β_ a X).hom ≫ (α_ U X a).inv) = rightPartialTrace a K ▷ X := by
  rw [conj_braiding_eq, rightPartialTrace_naturality, rightPartialTrace_whiskerLeft,
    ← BraidedCategory.braiding_naturality_left_assoc, Iso.hom_inv_id, Category.comp_id]

omit [BraidedCategory C] in
/-- A morphism after the open factor comes out of the partial trace. -/
theorem rightPartialTrace_comp_whiskerRight {X Y Y' W : C} (f : X ⊗ W ⟶ Y ⊗ W) (b : Y ⟶ Y') :
    rightPartialTrace W (f ≫ b ▷ W) = rightPartialTrace W f ≫ b := by
  simpa using rightPartialTrace_naturality (𝟙 X) f b

omit [RightRigidCategory C] [PivotalCategory C] in
/-- Under a functional on two strands, a loop round one of them backwards is a loop round the
other. -/
theorem whiskerLeft_inv_monodromy_comp {U X : C} (a : C) (e : U ⊗ X ⟶ 𝟙_ C) :
    (α_ U X a).hom ≫ U ◁ ((β_ a X).inv ≫ (β_ X a).inv) ≫ (α_ U X a).inv ≫ e ▷ a =
      ((α_ U X a).hom ≫ U ◁ (β_ a X).inv ≫ (α_ U a X).inv ≫
        ((β_ U a).hom ≫ (β_ a U).hom) ▷ X ≫
        (α_ U a X).hom ≫ U ◁ (β_ a X).hom ≫ (α_ U X a).inv) ≫ e ▷ a := by
  have h : ((β_ (U ⊗ X) a).hom ≫ (β_ a (U ⊗ X)).hom) ≫ e ▷ a = e ▷ a := by
    rw [Category.assoc, ← BraidedCategory.braiding_naturality_right,
      ← BraidedCategory.braiding_naturality_left_assoc, monodromy_unit_left, Category.comp_id]
  rw [monodromy_tensor_left] at h
  conv_lhs => rw [← h]
  simp

/-- Closed in a loop, a functional on two strands sees a loop round one of them backwards as a
loop round the other. -/
theorem rightPartialTrace_inv_monodromy_comp {U X : C} (a : C) (e : U ⊗ X ⟶ 𝟙_ C) :
    U ◁ rightPartialTrace a ((β_ a X).inv ≫ (β_ X a).inv) ≫ e =
      rightPartialTrace a ((β_ U a).hom ≫ (β_ a U).hom) ▷ X ≫ e := by
  have h := congrArg (rightPartialTrace a) (whiskerLeft_inv_monodromy_comp a e)
  rw [rightPartialTrace_comp_whiskerRight, rightPartialTrace_conj_braiding,
    ← Category.assoc (U ◁ _), ← Category.assoc (α_ U X a).hom,
    rightPartialTrace_comp_whiskerRight, rightPartialTrace_whiskerLeft] at h
  exact h

/-- A loop one way below and the other way above a morphism that ends in a functional of two
further strands closes up to a loop round those two. -/
theorem rightPartialTrace_conjMonodromy {W U X : C} (a : C) (g : W ⟶ W ⊗ U) (p : U ⊗ X ⟶ X) :
    rightPartialTrace a ((α_ W X a).hom ≫ W ◁ ((β_ a X).inv ≫ (β_ X a).inv) ≫ (α_ W X a).inv ≫
        (g ▷ X ≫ (α_ W U X).hom ≫ W ◁ p) ▷ a ≫
        (α_ W X a).hom ≫ W ◁ ((β_ X a).hom ≫ (β_ a X).hom) ≫ (α_ W X a).inv) =
      g ▷ X ≫ (α_ W U X).hom ≫
        W ◁ (rightPartialTrace a ((β_ U a).hom ≫ (β_ a U).hom) ▷ X ≫ p) := by
  set N := (β_ a X).inv ≫ (β_ X a).inv
  set K := (β_ U a).hom ≫ (β_ a U).hom
  set Z := (α_ U X a).hom ≫ U ◁ (β_ a X).inv ≫ (α_ U a X).inv ≫ K ▷ X ≫
    (α_ U a X).hom ≫ U ◁ (β_ a X).hom ≫ (α_ U X a).inv
  have hN : (α_ U X a).hom ≫ U ◁ N ≫ (α_ U X a).inv ≫
      p ▷ a ≫ (β_ X a).hom ≫ (β_ a X).hom = Z ≫ p ▷ a := by
    have : p ▷ a ≫ (β_ X a).hom ≫ (β_ a X).hom =
        ((β_ (U ⊗ X) a).hom ≫ (β_ a (U ⊗ X)).hom) ≫ p ▷ a := by
      rw [BraidedCategory.braiding_naturality_left_assoc,
        BraidedCategory.braiding_naturality_right, Category.assoc]
    rw [this, monodromy_tensor_left]
    simp [Z, K, N]
  have e : (α_ W X a).hom ≫ W ◁ N ≫ (α_ W X a).inv ≫
      (g ▷ X ≫ (α_ W U X).hom ≫ W ◁ p) ▷ a ≫
      (α_ W X a).hom ≫ W ◁ ((β_ X a).hom ≫ (β_ a X).hom) ≫ (α_ W X a).inv =
    (g ▷ X ≫ (α_ W U X).hom) ▷ a ≫ ((α_ W (U ⊗ X) a).hom ≫ W ◁ Z ≫ (α_ W (U ⊗ X) a).inv) ≫
      (W ◁ p) ▷ a := by
    calc _ = 𝟙 _ ⊗≫ (W ◁ N ≫ g ▷ (X ⊗ a)) ⊗≫
          W ◁ (p ▷ a ≫ (β_ X a).hom ≫ (β_ a X).hom) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ g ▷ (X ⊗ a) ⊗≫ W ◁ ((α_ U X a).hom ≫ U ◁ N ≫ (α_ U X a).inv ≫
          p ▷ a ≫ (β_ X a).hom ≫ (β_ a X).hom) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
      _ = _ := by rw [hN]; monoidal
  rw [e, rightPartialTrace_naturality, rightPartialTrace_whiskerLeft,
    rightPartialTrace_conj_braiding]
  simp

end Ribbon

section Modular

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [IsModularCategory k C]
  [∀ s : SimpleClass C, HasScalarEnd_o k s.rep] [Fintype (SimpleClass C)]
  [DecidableEq (SimpleClass C)]

/-- **The cut at a handle.** Summed in the Kirby colour, a loop one way round a simple strand
below an endomorphism and the other way round it above closes that strand of the endomorphism and
cuts it. -/
theorem sum_qdim_smul_rightPartialTrace_conjMonodromy (s : SimpleClass C) {W : C}
    (G : W ⊗ s.rep ⟶ W ⊗ s.rep) :
    ∑ t : SimpleClass C, qdim k t.rep • rightPartialTrace t.rep ((α_ W s.rep t.rep).hom ≫
        W ◁ ((β_ t.rep s.rep).inv ≫ (β_ s.rep t.rep).inv) ≫ (α_ W s.rep t.rep).inv ≫ G ▷ t.rep ≫
        (α_ W s.rep t.rep).hom ≫ W ◁ ((β_ s.rep t.rep).hom ≫ (β_ t.rep s.rep).hom) ≫
        (α_ W s.rep t.rep).inv) =
      (sphericalDim k C / qdim k s.rep) • rightPartialTrace s.rep G ▷ s.rep := by
  let X := s.rep
  let g : W ⟶ W ⊗ X ⊗ (Xᘁ : C) :=
    (ρ_ W).inv ≫ W ◁ η_ X (Xᘁ : C) ≫ (α_ W X (Xᘁ : C)).inv ≫ G ▷ (Xᘁ : C) ≫
      (α_ W X (Xᘁ : C)).hom
  let p : (X ⊗ (Xᘁ : C)) ⊗ X ⟶ X :=
    (α_ X (Xᘁ : C) X).hom ≫ X ◁ ε_ X (Xᘁ : C) ≫ (ρ_ X).hom
  have hz : η_ X (Xᘁ : C) ▷ X ≫ p = (λ_ X).hom := by
    simp [p]
  have hG : G = g ▷ X ≫ (α_ W (X ⊗ (Xᘁ : C)) X).hom ≫ W ◁ p := by
    symm
    calc _ = 𝟙 _ ⊗≫ W ◁ η_ X (Xᘁ : C) ▷ X ⊗≫ (G ▷ ((Xᘁ : C) ⊗ X) ≫
          (W ⊗ X) ◁ ε_ X (Xᘁ : C)) ⊗≫ 𝟙 _ := by
          simp only [g, p]; monoidal
      _ = 𝟙 _ ⊗≫ W ◁ (η_ X (Xᘁ : C) ▷ X ⊗≫ X ◁ ε_ X (Xᘁ : C)) ⊗≫ G := by
          rw [← whisker_exchange]; monoidal
      _ = G := by
          rw [ExactPairing.evaluation_coevaluation'']; monoidal
  conv_lhs => rw [hG]
  rw [Finset.sum_congr rfl fun t _ =>
    congrArg (qdim k t.rep • ·) (rightPartialTrace_conjMonodromy t.rep g p)]
  simp only [← Linear.comp_smul, ← MonoidalLinear.whiskerLeft_smul, ← Preadditive.comp_sum,
    ← whiskerLeft_sum]
  have hk : ∑ t : SimpleClass C, rightPartialTrace t.rep
      ((β_ (X ⊗ (Xᘁ : C)) t.rep).hom ≫ (β_ t.rep (X ⊗ (Xᘁ : C))).hom) ▷ X ≫ (qdim k t.rep • p) =
      kirbyLoop k (X ⊗ (Xᘁ : C)) ▷ X ≫ p := by
    simp only [kirbyLoop, sum_whiskerRight, Preadditive.sum_comp, MonoidalLinear.smul_whiskerRight,
      Linear.smul_comp, Linear.comp_smul]
  rw [hk, kirbyLoop_tensor_rightDual, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
    MonoidalLinear.whiskerLeft_smul, Linear.comp_smul, Linear.comp_smul]
  rw [show (pivotalEvaluation X ≫ η_ X (Xᘁ : C)) ▷ X ≫ p =
    pivotalEvaluation X ▷ X ≫ (λ_ X).hom by rw [comp_whiskerRight, Category.assoc, hz]]
  congr 1
  simp only [g, rightPartialTrace]
  monoidal

end Modular

end Canon
