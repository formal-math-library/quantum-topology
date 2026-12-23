import Canon.Other.Proofs.Lemmas.Category.PartialTrace
import Canon.Other.Proofs.Lemmas.Category.Pivotal
import Canon.Other.Proofs.Lemmas.Category.Pivotal.Trace
import Canon.Other.Proofs.Lemmas.Category.Split.Semisimple
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Strand operators on a splitting family

For an object `t`, a family of morphisms `s i ⊗ t ⟶ s i` on a splitting family extends uniquely
to a natural family on all objects. Closing a strand `W` on the left makes each object `W` act
linearly on these families.
-/

open CategoryTheory MonoidalCategory ExactPairing

namespace Canon

universe w v u

section Slide

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategory C]

/-- The pivotal coevaluation is dinatural. -/
@[reassoc]
lemma pivotalCoevaluation_naturality {W W' : C} (u : W' ⟶ W) :
    pivotalCoevaluation W' ≫ W'ᘁ ◁ u = pivotalCoevaluation W ≫ uᘁ ▷ W := by
  have h : (PivotalCategory.pivotalIso W').inv ≫ u =
      (uᘁ)ᘁ ≫ (PivotalCategory.pivotalIso W).inv := by
    rw [Iso.inv_comp_eq, ← PivotalCategory.pivotalIso_naturality_assoc, Iso.hom_inv_id,
      Category.comp_id]
  rw [pivotalCoevaluation, pivotalCoevaluation, Category.assoc, Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp, h, MonoidalCategory.whiskerLeft_comp,
    coevaluation_comp_rightAdjointMate_assoc, whisker_exchange]

/-- A morphism on the closed factor slides round the loop on the left. -/
lemma leftPartialTrace_slide {X Y W W' : C} (f : W ⊗ X ⟶ W' ⊗ Y) (u : W' ⟶ W) :
    leftPartialTrace W (f ≫ u ▷ Y) = leftPartialTrace W' (u ▷ X ≫ f) := by
  symm
  calc
    leftPartialTrace W' (u ▷ X ≫ f)
      = 𝟙 _ ⊗≫ (pivotalCoevaluation W' ≫ (W'ᘁ : C) ◁ u) ▷ X ⊗≫ (W'ᘁ : C) ◁ f ⊗≫
          ε_ W' (W'ᘁ : C) ▷ Y ⊗≫ 𝟙 _ := by
        rw [leftPartialTrace_eq]; monoidal
    _ = 𝟙 _ ⊗≫ pivotalCoevaluation W ▷ X ⊗≫ (uᘁ ▷ (W ⊗ X) ≫ W'ᘁ ◁ f) ⊗≫
          ε_ W' W'ᘁ ▷ Y ⊗≫ 𝟙 _ := by
        rw [pivotalCoevaluation_naturality]; monoidal
    _ = 𝟙 _ ⊗≫ pivotalCoevaluation W ▷ X ⊗≫ Wᘁ ◁ f ⊗≫
          (uᘁ ▷ W' ≫ ε_ W' W'ᘁ) ▷ Y ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
    _ = leftPartialTrace W (f ≫ u ▷ Y) := by
        rw [rightAdjointMate_comp_evaluation, leftPartialTrace_eq]; monoidal

variable [Preadditive C] [MonoidalPreadditive C]

lemma leftPartialTrace_sum {X Y W : C} {α : Type*} (t : Finset α) (g : α → (W ⊗ X ⟶ W ⊗ Y)) :
    leftPartialTrace W (∑ a ∈ t, g a) = ∑ a ∈ t, leftPartialTrace W (g a) := by
  simp [leftPartialTrace, Preadditive.comp_sum, Preadditive.sum_comp, whiskerLeft_sum]

lemma leftPartialTrace_add {X Y W : C} (f g : W ⊗ X ⟶ W ⊗ Y) :
    leftPartialTrace W (f + g) = leftPartialTrace W f + leftPartialTrace W g := by
  simp [leftPartialTrace, MonoidalPreadditive.whiskerLeft_add]

lemma leftPartialTrace_smul {k : Type w} [CommRing k] [Linear k C] [MonoidalLinear k C]
    {X Y W : C} (c : k) (f : W ⊗ X ⟶ W ⊗ Y) :
    leftPartialTrace W (c • f) = c • leftPartialTrace W f := by
  simp [leftPartialTrace]

end Slide

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  {ι : Type w} {s : ι → C}

namespace IsSplittingFamily

section Extend

variable [MonoidalCategory C] [MonoidalPreadditive C]

/-- The extension of a family `s i ⊗ t ⟶ s i` to an object, along a splitting of its identity. -/
noncomputable def extend (h : IsSplittingFamily k s) {t : C} (x : ∀ i, s i ⊗ t ⟶ s i) (X : C) :
    X ⊗ t ⟶ X :=
  ∑ a, (h.exists_sum_eq_id X).choose_spec.choose_spec.choose a ▷ t ≫
    x ((h.exists_sum_eq_id X).choose_spec.choose a) ≫
      (h.exists_sum_eq_id X).choose_spec.choose_spec.choose_spec.choose a

omit [MonoidalPreadditive C] in
lemma exists_extend_eq (h : IsSplittingFamily k s) (X : C) :
    ∃ (n : ℕ) (idx : Fin n → ι) (u : ∀ a, X ⟶ s (idx a)) (v : ∀ a, s (idx a) ⟶ X),
      ∑ a, u a ≫ v a = 𝟙 X ∧
        ∀ (t : C) (x : ∀ i, s i ⊗ t ⟶ s i), h.extend x X = ∑ a, u a ▷ t ≫ x (idx a) ≫ v a :=
  ⟨_, _, _, _, (h.exists_sum_eq_id X).choose_spec.choose_spec.choose_spec.choose_spec,
    fun _ _ => rfl⟩

variable [MonoidalLinear k C]

/-- Between members of the family every family of morphisms is natural. -/
lemma whiskerRight_comp_apply (h : IsSplittingFamily k s) {t : C} (x : ∀ i, s i ⊗ t ⟶ s i)
    {i j : ι} (m : s i ⟶ s j) : m ▷ t ≫ x j = x i ≫ m := by
  by_cases hij : i = j
  · subst hij
    obtain ⟨c, rfl⟩ := h.exists_smul i m
    simp
  · simp [h.eq_zero i j hij m]

/-- The extension is natural. -/
theorem extend_naturality (h : IsSplittingFamily k s) {t : C} (x : ∀ i, s i ⊗ t ⟶ s i)
    {X Y : C} (f : X ⟶ Y) : f ▷ t ≫ h.extend x Y = h.extend x X ≫ f := by
  obtain ⟨n, idx, u, v, huv, hX⟩ := h.exists_extend_eq X
  obtain ⟨m, idx', u', v', huv', hY⟩ := h.exists_extend_eq Y
  rw [hX, hY]
  calc f ▷ t ≫ ∑ b, u' b ▷ t ≫ x (idx' b) ≫ v' b
      = ∑ b, ((∑ a, u a ≫ v a) ≫ f ≫ u' b) ▷ t ≫ x (idx' b) ≫ v' b := by
        rw [huv]; simp [Preadditive.comp_sum]
    _ = ∑ b, ∑ a, u a ▷ t ≫ ((v a ≫ f ≫ u' b) ▷ t ≫ x (idx' b)) ≫ v' b := by
        simp [Preadditive.sum_comp, sum_whiskerRight]
    _ = ∑ a, ∑ b, u a ▷ t ≫ x (idx a) ≫ v a ≫ f ≫ u' b ≫ v' b := by
        rw [Finset.sum_comm]
        simp only [h.whiskerRight_comp_apply, Category.assoc]
    _ = _ := by
        simp only [← Preadditive.comp_sum, Preadditive.sum_comp, huv', Category.comp_id,
          Category.assoc]

/-- The extension restricts to the family. -/
theorem extend_apply (h : IsSplittingFamily k s) {t : C} (x : ∀ i, s i ⊗ t ⟶ s i) (i : ι) :
    h.extend x (s i) = x i := by
  obtain ⟨n, idx, u, v, huv, hi⟩ := h.exists_extend_eq (s i)
  rw [hi]
  calc ∑ a, u a ▷ t ≫ x (idx a) ≫ v a = ∑ a, x i ≫ u a ≫ v a := by
        simp only [← Category.assoc, h.whiskerRight_comp_apply]
    _ = x i := by rw [← Preadditive.comp_sum, huv, Category.comp_id]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- A natural family is the extension of its restriction. -/
theorem eq_extend (h : IsSplittingFamily k s) {t : C} (α : ∀ X : C, X ⊗ t ⟶ X)
    (hα : ∀ {X Y : C} (f : X ⟶ Y), f ▷ t ≫ α Y = α X ≫ f) (X : C) :
    α X = h.extend (fun i => α (s i)) X := by
  obtain ⟨n, idx, u, v, huv, hX⟩ := h.exists_extend_eq X
  calc α X = α X ≫ ∑ a, u a ≫ v a := by rw [huv, Category.comp_id]
    _ = ∑ a, u a ▷ t ≫ α (s (idx a)) ≫ v a := by
        rw [Preadditive.comp_sum]
        exact Finset.sum_congr rfl fun a _ => by rw [← Category.assoc, ← hα, Category.assoc]
    _ = _ := (hX t fun i => α (s i)).symm

variable [RightRigidCategory C] [PivotalCategory C]

/-- Closing a strand `W` on the left of a family `s i ⊗ t ⟶ s i`. -/
noncomputable def strand (h : IsSplittingFamily k s) (t W : C) :
    Module.End k (∀ i, s i ⊗ t ⟶ s i) where
  toFun x i := leftPartialTrace W ((α_ W (s i) t).inv ≫ h.extend x (W ⊗ s i))
  map_add' x y := funext fun i => by
    obtain ⟨n, idx, u, v, -, hW⟩ := h.exists_extend_eq (W ⊗ s i)
    simp [hW, Finset.sum_add_distrib, leftPartialTrace_add]
  map_smul' c x := funext fun i => by
    obtain ⟨n, idx, u, v, -, hW⟩ := h.exists_extend_eq (W ⊗ s i)
    simp [hW, ← Finset.smul_sum, leftPartialTrace_smul]

lemma strand_apply (h : IsSplittingFamily k s) (t W : C) (x : ∀ i, s i ⊗ t ⟶ s i) (i : ι) :
    h.strand t W x i = leftPartialTrace W ((α_ W (s i) t).inv ≫ h.extend x (W ⊗ s i)) := rfl

/-- The extension of a closed strand is the closed strand of the extension. -/
theorem extend_strand (h : IsSplittingFamily k s) (t W : C) (x : ∀ i, s i ⊗ t ⟶ s i) (X : C) :
    h.extend (h.strand t W x) X =
      leftPartialTrace W ((α_ W X t).inv ≫ h.extend x (W ⊗ X)) := by
  refine
    (h.eq_extend (fun Y => leftPartialTrace W ((α_ W Y t).inv ≫ h.extend x (W ⊗ Y))) ?_ X).symm
  intro X Y f
  have h1 := leftPartialTrace_naturality (W := W) (f ▷ t)
    ((α_ W Y t).inv ≫ h.extend x (W ⊗ Y)) (𝟙 Y)
  have h2 := leftPartialTrace_naturality (W := W) (𝟙 (X ⊗ t))
    ((α_ W X t).inv ≫ h.extend x (W ⊗ X)) f
  rw [Category.comp_id] at h1
  rw [Category.id_comp] at h2
  rw [← h1, ← h2, MonoidalCategory.whiskerLeft_id, MonoidalCategory.whiskerLeft_id,
    Category.comp_id, Category.id_comp, associator_inv_naturality_middle_assoc,
    h.extend_naturality, Category.assoc]

/-- Closing two strands is closing their tensor product. -/
theorem strand_mul (h : IsSplittingFamily k s) (t V W : C) :
    h.strand t W * h.strand t V = h.strand t (V ⊗ W) := by
  refine LinearMap.ext fun x => funext fun i => ?_
  change leftPartialTrace W ((α_ W (s i) t).inv ≫ h.extend (h.strand t V x) (W ⊗ s i)) =
    leftPartialTrace (V ⊗ W) ((α_ (V ⊗ W) (s i) t).inv ≫ h.extend x ((V ⊗ W) ⊗ s i))
  rw [h.extend_strand, leftPartialTrace_tensor]
  congr 1
  have h1 := leftPartialTrace_naturality (W := V) (α_ W (s i) t).inv
    ((α_ V (W ⊗ s i) t).inv ≫ h.extend x (V ⊗ W ⊗ s i)) (𝟙 _)
  rw [Category.comp_id, MonoidalCategory.whiskerLeft_id, Category.comp_id] at h1
  rw [← h1]
  congr 1
  rw [Category.assoc, ← h.extend_naturality x (α_ V W (s i)).hom, ← Category.assoc,
    ← Category.assoc, ← Category.assoc]
  congr 1
  monoidal

/-- Isomorphic strands act alike. -/
theorem strand_congr (h : IsSplittingFamily k s) (t : C) {W W' : C} (e : W ≅ W') :
    h.strand t W = h.strand t W' := by
  refine LinearMap.ext fun x => funext fun i => ?_
  rw [strand_apply, strand_apply]
  have hx : h.extend x (W ⊗ s i) =
      ((e.hom ▷ s i) ▷ t ≫ h.extend x (W' ⊗ s i)) ≫ e.inv ▷ s i := by
    rw [h.extend_naturality, Category.assoc, ← comp_whiskerRight, e.hom_inv_id,
      id_whiskerRight, Category.comp_id]
  rw [hx, ← Category.assoc, leftPartialTrace_slide,
    associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, ← comp_whiskerRight,
    e.inv_hom_id, id_whiskerRight, id_whiskerRight, Category.id_comp]

/-- Closing a sum of strands. -/
theorem strand_eq_sum (h : IsSplittingFamily k s) (t W : C) {J : Type*} [Fintype J] (Z : J → C)
    (p : ∀ j, W ⟶ Z j) (q : ∀ j, Z j ⟶ W) (hqp : ∀ j, q j ≫ p j = 𝟙 (Z j))
    (htot : ∑ j, p j ≫ q j = 𝟙 W) :
    h.strand t W = ∑ j, h.strand t (Z j) := by
  refine LinearMap.ext fun x => funext fun i => ?_
  rw [LinearMap.sum_apply, Finset.sum_apply]
  simp only [strand_apply]
  have hx : h.extend x (W ⊗ s i) =
      ∑ j, ((p j ▷ s i) ▷ t ≫ h.extend x (Z j ⊗ s i)) ≫ q j ▷ s i := by
    simp only [h.extend_naturality, Category.assoc, ← comp_whiskerRight]
    rw [← Preadditive.comp_sum, ← sum_whiskerRight, htot, id_whiskerRight, Category.comp_id]
  rw [hx, Preadditive.comp_sum, leftPartialTrace_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Category.assoc, leftPartialTrace_slide,
    associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, ← comp_whiskerRight, hqp,
    id_whiskerRight, id_whiskerRight, Category.id_comp]

/-- The unit strand acts trivially. -/
theorem strand_unit [IsSpherical C] (h : IsSplittingFamily k s) (t : C) :
    h.strand t (𝟙_ C) = LinearMap.id := by
  refine LinearMap.ext fun x => funext fun i => ?_
  rw [strand_apply, LinearMap.id_apply]
  have hx : (α_ (𝟙_ C) (s i) t).inv ≫ h.extend x (𝟙_ C ⊗ s i) =
      (λ_ (s i ⊗ t)).hom ≫ x i ≫ (λ_ (s i)).inv := by
    rw [← h.extend_apply x i, ← h.extend_naturality x (λ_ (s i)).inv]
    monoidal
  rw [hx]
  have h1 := leftPartialTrace_naturality (W := 𝟙_ C) (x i) (𝟙 (𝟙_ C ⊗ s i)) (𝟙 (s i))
  rw [Category.comp_id, MonoidalCategory.whiskerLeft_id, Category.comp_id, Category.comp_id] at h1
  have h2 : leftPartialTrace (𝟙_ C) (𝟙 (𝟙_ C ⊗ s i)) = 𝟙 (s i) := by
    have h3 := leftPartialTrace_whiskerRight (𝟙_ C) (s i) (𝟙 (𝟙_ C ⊗ 𝟙_ C))
    have h4 : leftPartialTrace (𝟙_ C) (𝟙 (𝟙_ C ⊗ 𝟙_ C)) = 𝟙 (𝟙_ C) := by
      have h5 := rightCatTrace_eq_leftPartialTrace (𝟙 (𝟙_ C))
      rw [Category.id_comp, Iso.hom_inv_id, ← IsSpherical.trace_eq, catTrace_id, catDim_unit] at h5
      exact h5.symm
    rw [id_whiskerRight, Category.id_comp, Iso.inv_hom_id, h4, id_whiskerRight] at h3
    have h6 := leftPartialTrace_naturality (W := 𝟙_ C) (λ_ (s i)).inv
      (𝟙 (𝟙_ C ⊗ 𝟙_ C ⊗ s i)) (λ_ (s i)).hom
    rw [Category.id_comp, h3, Category.id_comp, ← MonoidalCategory.whiskerLeft_comp,
      Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id] at h6
    exact h6
  rw [h2, Category.comp_id] at h1
  refine (congrArg (leftPartialTrace (𝟙_ C)) ?_).trans h1
  monoidal

end Extend

end IsSplittingFamily

end Canon
