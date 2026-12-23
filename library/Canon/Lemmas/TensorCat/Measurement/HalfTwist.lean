import Canon.BraidRep.Basic
import Canon.Lemmas.TensorCat.Measurement.Block
import Canon.Lemmas.TensorCat.Measurement.Braiding
import Canon.Lemmas.TensorCat.Measurement.Layout

/-!
# The half twist from three vacuum projections

A vacuum pair `w` of charges `b`, `a` stands in front of two strands of charge `a`. Its three
placings on the segments from the first point to the second, third and fourth, `F₁`, `F₂`, `F₃`,
have the overlaps `τ`, `τ R`, `τ` and their adjoints, where `R` is the half twist of the two
strands and `τ` a nonzero scalar. Hence three vacuum projections onto these segments, in either
cyclic order, give a multiple of `R` or of `R⁻¹`.

## Main results

* `TensorCat.Measurement.exists_overlap_first`: the overlap of a pair in front and the same pair
  after the crossing of the strand behind it.
* `TensorCat.Measurement.overlap_whiskerRight`: this overlap is the same for pairs that differ
  by an isometry of the first charge.
* `TensorCat.Measurement.overlaps_of_first`: the six overlaps of the three placings.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace TensorCat.Measurement

open DaggerCategory IsUnitaryFusion

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C]

section Unitary

variable [IsUnitaryFusion C]

/-- The adjoint of a pair created in front. -/
theorem dagger_pairFirst {a b : C} (u : 𝟙_ C ⟶ a ⊗ b) (X : C) :
    dagger (pairFirst u X) = (α_ a b X).inv ≫ dagger u ▷ X ≫ (λ_ X).hom := by
  rw [pairFirst, dagger_comp, dagger_comp, dagger_associator, dagger_whiskerRight,
    dagger_leftUnitor_inv, Category.assoc]

/-- The overlap of a pair in front with itself after an operation behind it is not changed by an
isometry of its first charge. -/
theorem overlap_whiskerRight {a b b' X : C} {g : b ⟶ b'} (hg : g ≫ dagger g = 𝟙 b)
    (w : 𝟙_ C ⟶ b ⊗ a) (f : a ⊗ X ⟶ a ⊗ X) :
    pairFirst (w ≫ g ▷ a) X ≫ b' ◁ f ≫ dagger (pairFirst (w ≫ g ▷ a) X) =
      pairFirst w X ≫ b ◁ f ≫ dagger (pairFirst w X) := by
  have e : pairFirst (w ≫ g ▷ a) X = pairFirst w X ≫ g ▷ (a ⊗ X) := by
    simp [pairFirst, comp_whiskerRight, Category.assoc]
  rw [e, dagger_comp, dagger_whiskerRight, Category.assoc, ← whisker_exchange_assoc,
    ← comp_whiskerRight_assoc, hg, id_whiskerRight, Category.id_comp]

/-- The overlap of two blocks in front of one tail is that of the blocks. -/
theorem blockFirst_comp_dagger_blockFirst {s s' a b c : C} (v : s ⟶ a ⊗ (b ⊗ c))
    (v' : s' ⟶ a ⊗ (b ⊗ c)) (R : C) :
    blockFirst v R ≫ dagger (blockFirst v' R) = (v ≫ dagger v') ▷ R := by
  simp [blockFirst, dagger_comp, dagger_whiskerRight, dagger_whiskerLeft, dagger_associator,
    ← MonoidalCategory.whiskerLeft_comp_assoc]

/-- The snake with the pairs in the other order is the conjugate scalar. -/
theorem snake_dagger {a b : C} {u : 𝟙_ C ⟶ a ⊗ b} {w : 𝟙_ C ⟶ b ⊗ a} {k : ℂ}
    (hk : (λ_ a).inv ≫ u ▷ a ≫ (α_ a b a).hom ≫ a ◁ dagger w ≫ (ρ_ a).hom = k • 𝟙 a) :
    (ρ_ a).inv ≫ a ◁ w ≫ (α_ a b a).inv ≫ dagger u ▷ a ≫ (λ_ a).hom =
      starRingEnd ℂ k • 𝟙 a := by
  have h := congrArg dagger hk
  simpa [dagger_comp, dagger_whiskerLeft, dagger_whiskerRight, dagger_associator,
    dagger_leftUnitor_inv, dagger_rightUnitor, dagger_dagger, dagger_smul, dagger_id,
    Category.assoc] using h

end Unitary

variable [BraidedCategory C] [IsUnitaryBraidedFusion C] [IsCStarFusion C]

/-- **The overlap of neighbouring placings.** For a vacuum pair `w` of `b`, `a` in front of a
strand `a`, crossing the second and third strands and then returning onto `w` is a nonzero
scalar. -/
theorem exists_overlap_first {a b : C} [Simple a] (q : ExactPairing a b)
    {w : 𝟙_ C ⟶ b ⊗ a} (hw : w ≫ dagger w = 𝟙 (𝟙_ C)) :
    ∃ τ : ℂ, τ ≠ 0 ∧ ∀ R : C,
      pairFirst w (a ⊗ R) ≫ b ◁ atFirst (β_ a a).inv R ≫ dagger (pairFirst w (a ⊗ R)) =
        starRingEnd ℂ τ • 𝟙 (a ⊗ R) := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  obtain ⟨u, hu⟩ := exists_isometry_unit_hom q
  obtain ⟨k, hk, hsnake⟩ := exists_snake_scalar q (ne_zero_of_isometry hu) (ne_zero_of_isometry hw)
  obtain ⟨c, hc, hbraid⟩ := exists_phase_braiding_inv q hw hu
  have hc0 : c ≠ 0 := fun h => by simp [h] at hc
  refine ⟨c * k, mul_ne_zero hc0 hk, fun R => ?_⟩
  have hd : (β_ a b).hom ≫ dagger w = starRingEnd ℂ c • dagger u := by
    have h := congrArg dagger hbraid
    rwa [dagger_comp, IsUnitaryBraidedFusion.dagger_braiding_inv, dagger_smul] at h
  have hlocal : pairFirst w a ≫ b ◁ (β_ a a).inv ≫ dagger (pairFirst w a) =
      starRingEnd ℂ (c * k) • 𝟙 a := by
    have hs := slide_crossings a w
    have hfirst : pairFirst w a = (ρ_ a).inv ≫ a ◁ w ≫ (α_ a b a).inv ≫ (β_ a b).hom ▷ a ≫
        (α_ b a a).hom ≫ b ◁ (β_ a a).hom := by
      rw [pairFirst, ← Category.assoc, ← hs]
      simp
    rw [dagger_pairFirst]
    conv_lhs => arg 1; rw [hfirst]
    simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.hom_inv_id,
      MonoidalCategory.whiskerLeft_id, Category.id_comp, Iso.hom_inv_id_assoc]
    rw [← comp_whiskerRight_assoc, hd, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
      Linear.comp_smul, Linear.comp_smul, Linear.comp_smul, snake_dagger hsnake, smul_smul,
      map_mul]
  rw [pairFirst_eq_blockFirst, ← Category.assoc, blockFirst_whiskerLeft_atFirst,
    blockFirst_comp_dagger_blockFirst, Category.assoc, hlocal,
    MonoidalLinear.smul_whiskerRight, id_whiskerRight]

/-- **The overlaps of the three placings of a vacuum pair beside two equal charges.** With
`E` the pair in front of `a ⊗ (a ⊗ R)`, `S₁` and `S₂` the crossings of the places `1, 2` and
`2, 3` and `H` the half twist of the two strands, the placings `E`, `E ≫ S₁⁻¹` and
`E ≫ S₁⁻¹ ≫ S₂⁻¹` have the overlaps `τ`, `τ • H` and `τ`, and their adjoints in the other
order. -/
theorem overlaps_of_first {a b : C} {w : 𝟙_ C ⟶ b ⊗ a} {τ : ℂ}
    (hov : ∀ R : C, pairFirst w (a ⊗ R) ≫ b ◁ atFirst (β_ a a).inv R ≫
      dagger (pairFirst w (a ⊗ R)) = starRingEnd ℂ τ • 𝟙 (a ⊗ R)) (R : C) :
    let E := pairFirst w (a ⊗ (a ⊗ R))
    let F₂ := E ≫ b ◁ atFirst (β_ a a).inv (a ⊗ R)
    let F₃ := F₂ ≫ b ◁ a ◁ atFirst (β_ a a).inv R
    (E ≫ dagger F₂ = τ • 𝟙 _ ∧ E ≫ dagger F₃ = τ • atFirst (β_ a a).hom R ∧
        F₂ ≫ dagger F₃ = τ • 𝟙 _) ∧
      F₂ ≫ dagger E = starRingEnd ℂ τ • 𝟙 _ ∧
        F₃ ≫ dagger E = starRingEnd ℂ τ • atFirst (β_ a a).inv R ∧
          F₃ ≫ dagger F₂ = starRingEnd ℂ τ • 𝟙 _ := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  intro E F₂ F₃
  set S₁ := b ◁ atFirst (β_ a a).hom (a ⊗ R) with hS₁
  set S₁' := b ◁ atFirst (β_ a a).inv (a ⊗ R) with hS₁'
  set S₂ := b ◁ a ◁ atFirst (β_ a a).hom R with hS₂
  set S₂' := b ◁ a ◁ atFirst (β_ a a).inv R with hS₂'
  have d₁ : dagger S₁' = S₁ := by
    rw [hS₁', dagger_whiskerLeft, dagger_atFirst, IsUnitaryBraidedFusion.dagger_braiding_inv]
  have d₂ : dagger S₂' = S₂ := by
    rw [hS₂', dagger_whiskerLeft, dagger_whiskerLeft, dagger_atFirst,
      IsUnitaryBraidedFusion.dagger_braiding_inv]
  have i₁ : S₁' ≫ S₁ = 𝟙 _ := by
    rw [hS₁, hS₁', ← MonoidalCategory.whiskerLeft_comp, atFirst_comp, Iso.inv_hom_id, atFirst_id,
      MonoidalCategory.whiskerLeft_id]
  have i₂ : S₂ ≫ S₂' = 𝟙 _ := by
    rw [hS₂, hS₂', ← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp,
      atFirst_comp, Iso.hom_inv_id, atFirst_id, MonoidalCategory.whiskerLeft_id,
      MonoidalCategory.whiskerLeft_id]
  have hneg : E ≫ S₁' ≫ dagger E = starRingEnd ℂ τ • 𝟙 _ := hov (a ⊗ R)
  have hpos : E ≫ S₁ ≫ dagger E = τ • 𝟙 _ := by
    have h := congrArg dagger hneg
    simpa [dagger_comp, dagger_dagger, dagger_smul, dagger_id, d₁] using h
  have hthru : E ≫ S₂ = atFirst (β_ a a).hom R ≫ E := (pairFirst_naturality w _).symm
  have hyb : S₁ ≫ S₂ ≫ S₁ = S₂ ≫ S₁ ≫ S₂ := by
    have h := congrArg (fun f => b ◁ f) (BraidRep.braidFirst_yang_baxter a R)
    simp only [BraidRep.braidFirst_hom] at h
    simp only [S₁, S₂, atFirst, ← MonoidalCategory.whiskerLeft_comp]
    exact h
  have hconj : S₁' ≫ S₂ ≫ S₁ = S₂ ≫ S₁ ≫ S₂' := by
    calc S₁' ≫ S₂ ≫ S₁ = S₁' ≫ (S₂ ≫ S₁ ≫ S₂) ≫ S₂' := by
          simp only [Category.assoc, i₂, Category.comp_id]
      _ = S₁' ≫ (S₁ ≫ S₂ ≫ S₁) ≫ S₂' := by rw [hyb]
      _ = _ := by simp only [Category.assoc]; rw [reassoc_of% i₁]
  have h12 : E ≫ dagger F₂ = τ • 𝟙 _ := by rw [dagger_comp, d₁]; exact hpos
  have h13 : E ≫ dagger F₃ = τ • atFirst (β_ a a).hom R := by
    rw [dagger_comp, dagger_comp, d₁, d₂, ← Category.assoc, hthru, Category.assoc, hpos,
      Linear.comp_smul, Category.comp_id]
  have h23 : F₂ ≫ dagger F₃ = τ • 𝟙 _ := by
    rw [dagger_comp, dagger_comp, d₁, d₂]
    change (E ≫ S₁') ≫ S₂ ≫ S₁ ≫ dagger E = _
    rw [Category.assoc, reassoc_of% hconj, ← Category.assoc, hthru]
    have hE : S₂' ≫ dagger E = dagger E ≫ atFirst (β_ a a).inv R := by
      have h := congrArg dagger hthru
      rw [dagger_comp, dagger_comp, dagger_atFirst, IsUnitaryBraidedFusion.dagger_braiding] at h
      have h2 : dagger S₂ = S₂' := by rw [← d₂, dagger_dagger]
      rwa [h2] at h
    rw [hE, Category.assoc, reassoc_of% hpos, Linear.smul_comp, Category.id_comp,
      Linear.comp_smul, atFirst_comp, Iso.hom_inv_id, atFirst_id]
  refine ⟨⟨h12, h13, h23⟩, ?_, ?_, ?_⟩
  · simpa [dagger_comp, dagger_dagger, dagger_smul, dagger_id] using congrArg dagger h12
  · simpa [dagger_comp, dagger_dagger, dagger_smul, dagger_atFirst,
      IsUnitaryBraidedFusion.dagger_braiding] using congrArg dagger h13
  · simpa [dagger_comp, dagger_dagger, dagger_smul, dagger_id] using congrArg dagger h23

end TensorCat.Measurement
