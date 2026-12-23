import Canon.Lemmas.TensorCat.Measurement.Braiding
import Canon.Lemmas.TensorCat.Measurement.Loop
import Canon.Lemmas.TensorCat.Measurement.Local
import Canon.Lemmas.TensorCat.Measurement.Simulable

/-!
# The twists that one vacuum pair simulates

In a braided C*-fusion category forced measurement gives teleportation across a vacuum pair of
charges `a`, `b` and removes the double crossing of one of them with a further strand. Hence the
pair simulates the exchanges of two strands of charge `a` and the double crossings of a strand
`a` with any simple strand.

* `TensorCat.Measurement.IsChargeFamily`: what is used about the projectors of the charge
  measurements of two neighbouring strands.
* `TensorCat.Measurement.teleports_pair`, `TensorCat.Measurement.resets_pair`: forced
  measurement.
* `TensorCat.Measurement.simulable_halfTwist`, `TensorCat.Measurement.simulable_monodromy`.
-/

universe v u

namespace TensorCat.Measurement

open CategoryTheory MonoidalCategory DaggerCategory IsUnitaryFusion Anyon.ForcedMeasurement

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C]

omit [DaggerCategory C] in
/-- An action at the front turns combinations into combinations. -/
theorem atFirst_sum_smul {x y : C} {ι : Type*} [Fintype ι] (μ : ι → ℂ)
    (p : ι → (x ⊗ y ⟶ x ⊗ y)) (R : C) :
    atFirst (∑ i, μ i • p i) R = ∑ i, μ i • atFirst (p i) R := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  simp [atFirst, sum_whiskerRight, MonoidalLinear.smul_whiskerRight, Preadditive.sum_comp,
    Preadditive.comp_sum, Linear.smul_comp, Linear.comp_smul]

variable [IsCStarFusion C] [BraidedCategory C] [IsUnitaryBraidedFusion C] {Z : Type*} [Fintype Z]

/-- The properties of charge measurements of neighbouring strands: complete families of
orthogonal projections in which the outcome `z₀` is the projection onto a vacuum pair and of
which the monodromy of two simple objects is a linear combination. -/
structure IsChargeFamily (P : ∀ a b : C, Z → (a ⊗ b ⟶ a ⊗ b)) (z₀ : Z) : Prop where
  /-- The projectors of a pair form a measurement. -/
  isPairFamily : IsPairFamily P
  /-- The outcome `z₀` of a pair in duality is the projection onto its unit state. -/
  vacuum : ∀ (a b : C) [Simple a], ExactPairing a b → ∀ u : 𝟙_ C ⟶ a ⊗ b,
    u ≫ DaggerCategory.dagger u = 𝟙 (𝟙_ C) → P a b z₀ = DaggerCategory.dagger u ≫ u
  /-- The monodromy is a combination of the projectors. -/
  monodromy : ∀ (a b : C) [Simple a] [Simple b],
    ∃ μ : Z → ℂ, (β_ a b).hom ≫ (β_ b a).hom = ∑ z, μ z • P a b z

variable {P : ∀ a b : C, Z → (a ⊗ b ⟶ a ⊗ b)} {z₀ : Z}

omit [IsCStarFusion C] in
/-- The measurements of the first two and of the last two of three strands. -/
theorem isMeasurement_block (hP : IsPairFamily P) (a b c : C) :
    IsMeasurement ![fun z => a ◁ P b c z, fun z => atFirst (P a b z) c] ∧
      IsMeasurement ![fun z => atFirst (P a b z) c, fun z => a ◁ P b c z] := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have hd : ∀ z, dagger (a ◁ P b c z) = a ◁ P b c z ∧
      dagger (atFirst (P a b z) c) = atFirst (P a b z) c := fun z =>
    ⟨by rw [dagger_whiskerLeft, (hP b c).dagger_eq () z],
      by rw [dagger_atFirst, (hP a b).dagger_eq () z]⟩
  have hi : ∀ z, a ◁ P b c z ≫ a ◁ P b c z = a ◁ P b c z ∧
      atFirst (P a b z) c ≫ atFirst (P a b z) c = atFirst (P a b z) c := fun z =>
    ⟨by rw [← MonoidalCategory.whiskerLeft_comp, (hP b c).comp_self () z],
      by rw [atFirst_comp, (hP a b).comp_self () z]⟩
  have hs : ∑ z, a ◁ P b c z = 𝟙 _ ∧ ∑ z, atFirst (P a b z) c = 𝟙 _ := by
    refine ⟨by rw [← whiskerLeft_sum, (hP b c).sum_eq (), MonoidalCategory.whiskerLeft_id], ?_⟩
    have h := atFirst_sum_smul (fun _ => (1 : ℂ)) (P a b) c
    simp only [one_smul, (hP a b).sum_eq ()] at h
    rw [← h, atFirst_id]
  constructor <;>
    exact
      { dagger_eq := by intro i z; fin_cases i <;> simp [hd]
        comp_self := by intro i z; fin_cases i <;> simp [hi]
        sum_eq := by intro i; fin_cases i <;> simp [hs] }

omit [IsCStarFusion C] [IsUnitaryBraidedFusion C] [IsFusion ℂ C] [Fintype Z] in
/-- The pairwise measurement of the first two of three strands in front of a layout. -/
theorem pairwise_block (a b c : C) (l : List C) :
    Pairwise P (a :: b :: c :: l) (fun z => atFirst (P a b z) (c ⊗ strands l)) ∧
      Pairwise P (a :: b :: c :: l) (fun z => a ◁ atFirst (P b c z) (strands l)) :=
  ⟨Pairwise.head a b (c :: l), Pairwise.cons a (Pairwise.head b c l)⟩

omit [Preadditive C] [Linear ℂ C] [IsCStarFusion C] [IsUnitaryBraidedFusion C] [IsFusion ℂ C]
  [DaggerCategory C] [BraidedCategory C] [Fintype Z] in
/-- The measurements of three strands act on blocks in front of a tail. -/
theorem blockFirst_id_comp (a b c R : C) (z : Z) :
    blockFirst (𝟙 (a ⊗ (b ⊗ c))) R ≫ a ◁ atFirst (P b c z) R = blockFirst (a ◁ P b c z) R ∧
      blockFirst (𝟙 (a ⊗ (b ⊗ c))) R ≫ atFirst (P a b z) (c ⊗ R) =
        blockFirst (atFirst (P a b z) c) R :=
  ⟨by rw [blockFirst_whiskerLeft_atFirst, Category.id_comp],
    by rw [blockFirst_atFirst, Category.id_comp]⟩

attribute [local instance] homNormedAddCommGroup homInnerProductSpace

/-- Forced measurement teleports across a vacuum pair, in both directions. -/
theorem teleports_pair (hP : IsChargeFamily P z₀) {a b : C} [Simple a] (p : ExactPairing a b)
    {u : 𝟙_ C ⟶ a ⊗ b} (hu : u ≫ dagger u = 𝟙 (𝟙_ C)) {w : 𝟙_ C ⟶ b ⊗ a}
    (hw : w ≫ dagger w = 𝟙 (𝟙_ C)) : Teleports P u w := by
  classical
  have hb : Simple b := IsMultitensor.simple_of_exactPairing ℂ a b (h := inferInstance)
  let q : ExactPairing b a :=
    letI := p
    daggerExactPairing a b
  obtain ⟨k, hk, hsnake⟩ :=
    exists_snake_scalar p (ne_zero_of_isometry hu) (ne_zero_of_isometry hw)
  have hf := hP.vacuum a b p u hu
  have hb' := hP.vacuum b a q w hw
  obtain ⟨hm₁, hm₂⟩ := isMeasurement_block hP.isPairFamily a b a
  intro l
  let γf : {r : Z → (strands (a :: b :: a :: l) ⟶ strands (a :: b :: a :: l)) //
      Pairwise P (a :: b :: a :: l) r} := ⟨_, (pairwise_block a b a l).1⟩
  let γb : {r : Z → (strands (a :: b :: a :: l) ⟶ strands (a :: b :: a :: l)) //
      Pairwise P (a :: b :: a :: l) r} := ⟨_, (pairwise_block a b a l).2⟩
  rw [pairFirst_eq_blockFirst, whiskerLeft_pairFirst_eq_blockFirst]
  constructor
  · refine ⟨_, carries_alternate_block hm₂ (z₀ := z₀)
      (pairFirst_mem_reachSpace hw hf hb' hk hsnake) (fun x => ?_) (strands l) ![γf, γb]
      (meas' := fun q => q.1) fun g z => ?_⟩
    · refine ⟨daggerInner x ((ρ_ a).inv ≫ a ◁ w), ?_⟩
      simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [hb', ← dagger_pairBehind_comp, comp_dagger_comp_self]
    · fin_cases g
      · exact (blockFirst_id_comp a b a _ z).2
      · exact (blockFirst_id_comp a b a _ z).1
  · refine ⟨_, carries_alternate_block hm₁ (z₀ := z₀)
      (pairBehind_mem_reachSpace hu hf hb' hk hsnake) (fun x => ?_) (strands l) ![γb, γf]
      (meas' := fun q => q.1) fun g z => ?_⟩
    · refine ⟨daggerInner x (pairFirst u a), ?_⟩
      simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [hf, ← dagger_pairFirst_comp, comp_dagger_comp_self]
    · fin_cases g
      · exact (blockFirst_id_comp a b a _ z).1
      · exact (blockFirst_id_comp a b a _ z).2

/-- A combination of the projectors of `a ⊗ x`, such as the monodromy, is measured away next to
a vacuum pair. -/
theorem resets_pair (hP : IsChargeFamily P z₀) {a b x : C} [Simple a] [Simple x]
    (p : ExactPairing a b) {w : 𝟙_ C ⟶ b ⊗ a} (hw : w ≫ dagger w = 𝟙 (𝟙_ C))
    {M : a ⊗ x ⟶ a ⊗ x} {μ : Z → ℂ} (hM : M = ∑ z, μ z • P a x z) : Resets P w M := by
  classical
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  have hb : Simple b := IsMultitensor.simple_of_exactPairing ℂ a b (h := inferInstance)
  let q : ExactPairing b a :=
    letI := p
    daggerExactPairing a b
  have hb' := hP.vacuum b a q w hw
  intro l
  let γf : {r : Z → (strands (b :: a :: x :: l) ⟶ strands (b :: a :: x :: l)) //
      Pairwise P (b :: a :: x :: l) r} := ⟨_, (pairwise_block b a x l).1⟩
  let γb : {r : Z → (strands (b :: a :: x :: l) ⟶ strands (b :: a :: x :: l)) //
      Pairwise P (b :: a :: x :: l) r} := ⟨_, (pairwise_block b a x l).2⟩
  rw [pairFirst_eq_blockFirst, blockFirst_whiskerLeft_atFirst]
  refine ⟨_, carries_alternate_block (isMeasurement_block hP.isPairFamily b a x).1 (z₀ := z₀)
    (pairFirst_comp_mem_reachSpace hw hb' hM) (fun y => ?_) (strands l) ![γb, γf]
    (meas' := fun q => q.1) fun g z => ?_⟩
  · refine ⟨daggerInner y (pairFirst w x), ?_⟩
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [hb', ← dagger_pairFirst_comp, comp_dagger_comp_self]
  · fin_cases g
    · exact (blockFirst_id_comp b a x _ z).1
    · exact (blockFirst_id_comp b a x _ z).2

omit [IsCStarFusion C] [IsUnitaryBraidedFusion C] [IsFusion ℂ C] [DaggerCategory C]
  [Preadditive C] [Linear ℂ C] in
/-- Two crossings of the first two strands make a frame. -/
theorem frame_monodromy (a x : C) (m : List C) :
    Frame (a :: x :: m) (a :: x :: m)
        (atFirst ((β_ a x).hom ≫ (β_ x a).hom) (strands m)) ∧
      Frame (a :: x :: m) (a :: x :: m)
        (atFirst ((β_ x a).inv ≫ (β_ a x).inv) (strands m)) := by
  constructor <;> rw [← atFirst_comp]
  · exact Frame.comp (Frame.cross a x m) (Frame.cross x a m)
  · exact Frame.comp (Frame.crossInv a x m) (Frame.crossInv x a m)

/-- A vacuum pair simulates both exchanges of two strands of its charge `a`. -/
theorem simulable_halfTwist (hP : IsChargeFamily P z₀) {a b : C} [Simple a]
    (p : ExactPairing a b) {u : 𝟙_ C ⟶ a ⊗ b} (hu : u ≫ dagger u = 𝟙 (𝟙_ C))
    (l : List C) (hX : 𝟙 (a ⊗ (a ⊗ strands l)) ≠ 0) :
    Simulable P [⟨a, b, u⟩] (a :: a :: l) (atFirst (β_ a a).hom (strands l)) ∧
      Simulable P [⟨a, b, u⟩] (a :: a :: l) (atFirst (β_ a a).inv (strands l)) := by
  have hb : Simple b := IsMultitensor.simple_of_exactPairing ℂ a b (h := inferInstance)
  let q : ExactPairing b a :=
    letI := p
    daggerExactPairing a b
  obtain ⟨w, hw⟩ := exists_isometry_unit_hom q
  have hT := teleports_pair hP p hu hw
  obtain ⟨ω, hω, hd⟩ := exists_phase_braiding q hu hw
  obtain ⟨ω', hω', hd'⟩ := exists_phase_braiding_inv q hu hw
  have hne : ∀ {c : ℂ}, ‖c‖ = 1 → c ≠ 0 := fun h h0 => by simp [h0] at h
  constructor <;> simp only [Simulable, prep, Category.id_comp]
  · exact carried_halfTwist hP.isPairFamily hu hw hT (hne hω') hd' l hX
  · exact carried_halfTwist_inv hP.isPairFamily hu hw hT (hne hω) hd l hX

/-- A vacuum pair simulates both double crossings of a strand of its charge `a` with any simple
strand. -/
theorem simulable_monodromy (hP : IsChargeFamily P z₀) {a b x : C} [Simple a] [Simple x]
    (p : ExactPairing a b) {u : 𝟙_ C ⟶ a ⊗ b} (hu : u ≫ dagger u = 𝟙 (𝟙_ C))
    (l : List C) (hX : 𝟙 (a ⊗ (x ⊗ strands l)) ≠ 0) :
    Simulable P [⟨a, b, u⟩] (a :: x :: l)
        (atFirst ((β_ a x).hom ≫ (β_ x a).hom) (strands l)) ∧
      Simulable P [⟨a, b, u⟩] (a :: x :: l)
        (atFirst ((β_ x a).inv ≫ (β_ a x).inv) (strands l)) := by
  have hb : Simple b := IsMultitensor.simple_of_exactPairing ℂ a b (h := inferInstance)
  let q : ExactPairing b a :=
    letI := p
    daggerExactPairing a b
  obtain ⟨w, hw⟩ := exists_isometry_unit_hom q
  have hT := teleports_pair hP p hu hw
  obtain ⟨μ, hμ⟩ := hP.monodromy a x
  have hdag : dagger ((β_ a x).hom ≫ (β_ x a).hom) = (β_ x a).inv ≫ (β_ a x).inv := by
    rw [dagger_comp, IsUnitaryBraidedFusion.dagger_braiding,
      IsUnitaryBraidedFusion.dagger_braiding]
  have hμ' : (β_ x a).inv ≫ (β_ a x).inv = ∑ z, starRingEnd ℂ (μ z) • P a x z := by
    rw [← hdag, hμ, map_sum]
    exact Finset.sum_congr rfl fun z _ => by
      rw [dagger_smul, (hP.isPairFamily a x).dagger_eq () z]
  constructor <;> simp only [Simulable, prep, Category.id_comp]
  · refine carried_fullTwist hP.isPairFamily hu hw hT (resets_pair hP p hw hμ')
      (by simp) ?_ (fun m => (frame_monodromy a x m).2) l hX
    rw [hdag]; simp
  · refine carried_fullTwist hP.isPairFamily hu hw hT (resets_pair hP p hw hμ)
      (by simp) ?_ (fun m => (frame_monodromy a x m).1) l hX
    rw [← hdag, dagger_dagger]; simp [hdag]

end TensorCat.Measurement
