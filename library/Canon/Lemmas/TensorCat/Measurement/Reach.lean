import Canon.Lemmas.Anyon.ForcedMeasurement.Halting
import Canon.Lemmas.TensorCat.CStar.Inner
import Canon.Lemmas.TensorCat.Measurement.Block
import Canon.Lemmas.TensorCat.Unitary

/-!
# States of forced measurements in a unitary category

The morphisms from a simple object `S` to an object `Y` of a C*-category form a finite-dimensional
inner product space, on which composition with a self-adjoint idempotent of `Y` is an orthogonal
projection. This file says when one state belongs to the subspace reachable by the alternating
measurement of two families of such idempotents: for teleportation, when the two wanted states
are not orthogonal, and for the reset of an arc, when the state differs from the wanted one by a
combination of the measured idempotents.

## Main definitions

* `TensorCat.homNormedAddCommGroup`, `TensorCat.homInnerProductSpace`: the inner product space
  of the morphisms out of a simple object, with `inner u v = daggerInner v u`. They are local
  instances where they are used.

## Main results

* `TensorCat.isSymmetricProjection_rightComp`: composition with a self-adjoint idempotent is an
  orthogonal projection.
* `TensorCat.mem_reachSpace_of_comp_dagger`: the criterion for teleportation.
* `TensorCat.comp_mem_reachSpace_of_eq_sum`: the criterion for the reset of an arc.
* `TensorCat.pairBehind_mem_reachSpace`, `TensorCat.pairFirst_mem_reachSpace`,
  `TensorCat.pairFirst_comp_mem_reachSpace`: the two criteria on blocks of three strands.
* `TensorCat.dagger_pairFirst_comp`: the projector of the vacuum channel of the first two of three
  factors is the projector on the line of the inserted pair.
-/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory DaggerCategory Anyon.ForcedMeasurement Measurement

section Hom

variable {D : Type u} [Category.{v} D] [Preadditive D] [Linear ℂ D] [IsLocallyFinite ℂ D]
  [DaggerCategory D] [IsCStarCat D]

/-- The norm on the morphisms out of a simple object given by the dagger. -/
@[reducible] noncomputable def homNormedAddCommGroup (S Y : D) [Simple S] :
    NormedAddCommGroup (S ⟶ Y) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℂ (S ⟶ Y) _ _ _ (homInnerCore S Y)

attribute [local instance] homNormedAddCommGroup

/-- The inner product on the morphisms out of a simple object given by the dagger. -/
@[reducible] noncomputable def homInnerProductSpace (S Y : D) [Simple S] :
    InnerProductSpace ℂ (S ⟶ Y) :=
  @InnerProductSpace.ofCore ℂ (S ⟶ Y) _ _ _ (homInnerCore S Y).toCore

attribute [local instance] homInnerProductSpace

variable {S Y : D} [Simple S]

/-- The inner product of two morphisms is the form of the dagger, with the variables
exchanged. -/
theorem inner_hom_eq (u v : S ⟶ Y) : inner ℂ u v = daggerInner v u :=
  rfl

/-- The square of the norm of a morphism is the scalar of its composite with its adjoint. -/
theorem comp_dagger_self_eq_norm_sq (u : S ⟶ Y) : u ≫ dagger u = ((‖u‖ ^ 2 : ℝ) : ℂ) • 𝟙 S := by
  rw [comp_dagger_eq_daggerInner_smul, ← inner_hom_eq, inner_self_eq_norm_sq_to_K,
    Complex.ofReal_pow]
  rfl

omit [DaggerCategory D] [IsCStarCat D] [Simple S] in
/-- The morphisms out of a simple object form a finite-dimensional space. -/
theorem finiteDimensional_hom : FiniteDimensional ℂ (S ⟶ Y) :=
  IsLocallyFinite.finite_hom (k := ℂ) S Y

/-- Composition with a self-adjoint idempotent of `Y` is an orthogonal projection of the
morphisms from `S` to `Y`. -/
theorem isSymmetricProjection_rightComp {q : Y ⟶ Y} (hd : dagger q = q) (hi : q ≫ q = q) :
    (Linear.rightComp ℂ S q).IsSymmetricProjection where
  isIdempotentElem := by
    refine LinearMap.ext fun u => ?_
    change (u ≫ q) ≫ q = u ≫ q
    rw [Category.assoc, hi]
  isSymmetric u w := by
    change inner ℂ (u ≫ q) w = inner ℂ u (w ≫ q)
    rw [inner_hom_eq, inner_hom_eq, daggerInner_comp_left, hd]

omit [IsLocallyFinite ℂ D] [DaggerCategory D] [IsCStarCat D] [Simple S] in
/-- A family of endomorphisms that sums to the identity gives a family of compositions that sums
to the identity. -/
theorem sum_rightComp_apply {ι : Type*} [Fintype ι] {q : ι → (Y ⟶ Y)} (h : ∑ i, q i = 𝟙 Y)
    (u : S ⟶ Y) : ∑ i, Linear.rightComp ℂ S (q i) u = u := by
  simp only [Linear.rightComp_apply]
  rw [← Preadditive.comp_sum, h, Category.comp_id]

omit [IsCStarCat D] in
/-- Composition with the projector on the line of `v` has only multiples of `v` as values. -/
theorem comp_dagger_comp_self (v u : S ⟶ Y) :
    u ≫ dagger v ≫ v = daggerInner u v • v := by
  rw [← Category.assoc, comp_dagger_eq_daggerInner_smul, Linear.smul_comp, Category.id_comp]

variable {r : ℕ} {Z : Type*} {P : Fin r → Z → (Y ⟶ Y)} {T : Y ⟶ Y}

/-- A state fixed by the wanted idempotent is reachable. -/
theorem mem_reachSpace_of_comp_eq {v : S ⟶ Y} (h : v ≫ T = v) :
    v ∈ reachSpace (fun j z => Linear.rightComp ℂ S (P j z)) (Linear.rightComp ℂ S T) :=
  range_le_reachSpace _ ⟨v, h⟩

/-- Teleportation: if the wanted idempotent fixes `w`, one of the measured idempotents is the
projector on the line of `v`, and `w` is not orthogonal to `v`, then `v` is reachable. -/
theorem mem_reachSpace_of_comp_dagger {v w : S ⟶ Y} (hw : w ≫ T = w) {j : Fin r} {z : Z}
    (hq : P j z = dagger v ≫ v) {k : ℂ} (hk : k ≠ 0) (h : w ≫ dagger v = k • 𝟙 S) :
    v ∈ reachSpace (fun j z => Linear.rightComp ℂ S (P j z)) (Linear.rightComp ℂ S T) := by
  have hmem : w ≫ P j z ∈ reachSpace (fun j z => Linear.rightComp ℂ S (P j z))
      (Linear.rightComp ℂ S T) :=
    map_mem_reachSpace (P := fun j z => Linear.rightComp ℂ S (P j z)) j z
      (mem_reachSpace_of_comp_eq hw)
  rw [hq, ← Category.assoc, h, Linear.smul_comp, Category.id_comp] at hmem
  have := Submodule.smul_mem _ k⁻¹ hmem
  rwa [smul_smul, inv_mul_cancel₀ hk, one_smul] at this

/-- Teleportation, with the scalar taken in the other order. -/
theorem mem_reachSpace_of_comp_dagger' {v w : S ⟶ Y} (hw : w ≫ T = w) {j : Fin r} {z : Z}
    (hq : P j z = dagger v ≫ v) {k : ℂ} (hk : k ≠ 0) (h : v ≫ dagger w = k • 𝟙 S) :
    v ∈ reachSpace (fun j z => Linear.rightComp ℂ S (P j z)) (Linear.rightComp ℂ S T) := by
  refine mem_reachSpace_of_comp_dagger hw hq (k := starRingEnd ℂ k) ?_ ?_
  · exact fun hc => hk ((map_eq_zero (starRingEnd ℂ)).1 hc)
  · have := congrArg dagger h
    rwa [dagger_comp, dagger_dagger, dagger_smul, dagger_id] at this

/-- Reset of an arc: the composite of a reachable state with a combination of the idempotents of
one measurement is reachable. -/
theorem comp_mem_reachSpace_of_eq_sum [Fintype Z] {v : S ⟶ Y} (hv : v ≫ T = v) (j : Fin r)
    {M : Y ⟶ Y} {μ : Z → ℂ} (hM : M = ∑ z, μ z • P j z) :
    v ≫ M ∈ reachSpace (fun j z => Linear.rightComp ℂ S (P j z))
      (Linear.rightComp ℂ S T) := by
  rw [hM, Preadditive.comp_sum]
  refine sum_mem fun z _ => ?_
  rw [Linear.comp_smul]
  exact Submodule.smul_mem _ _
    (map_mem_reachSpace (P := fun j z => Linear.rightComp ℂ S (P j z)) j z
      (mem_reachSpace_of_comp_eq hv))

end Hom

section Pair

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [IsUnitaryFusion C]

/-- A unit pair inserted in front of a strand is a unit state. -/
theorem pairFirst_isometry {x x' : C} {u : 𝟙_ C ⟶ x ⊗ x'} (hu : u ≫ dagger u = 𝟙 _) (a : C) :
    pairFirst u a ≫ dagger (pairFirst u a) = 𝟙 a := by
  rw [pairFirst, dagger_comp, dagger_comp, IsUnitaryFusion.dagger_associator,
    IsUnitaryFusion.dagger_whiskerRight, IsUnitaryFusion.dagger_leftUnitor_inv]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← MonoidalCategory.comp_whiskerRight_assoc, hu, MonoidalCategory.id_whiskerRight,
    Category.id_comp, Iso.inv_hom_id]

/-- The vacuum projector of the first two of three factors is the projector on the inserted
pair. -/
theorem dagger_pairFirst_comp {x x' : C} (u : 𝟙_ C ⟶ x ⊗ x') (a : C) :
    dagger (pairFirst u a) ≫ pairFirst u a = atFirst (dagger u ≫ u) a := by
  rw [pairFirst, atFirst, dagger_comp, dagger_comp, IsUnitaryFusion.dagger_associator,
    IsUnitaryFusion.dagger_whiskerRight, IsUnitaryFusion.dagger_leftUnitor_inv]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, MonoidalCategory.comp_whiskerRight]

/-- A unit pair inserted behind a strand is a unit state. -/
theorem pairBehind_isometry {x x' : C} {w : 𝟙_ C ⟶ x ⊗ x'} (hw : w ≫ dagger w = 𝟙 _) (a : C) :
    ((ρ_ a).inv ≫ a ◁ w) ≫ dagger ((ρ_ a).inv ≫ a ◁ w) = 𝟙 a := by
  rw [dagger_comp, IsUnitaryFusion.dagger_whiskerLeft, IsUnitaryFusion.dagger_rightUnitor_inv]
  simp only [Category.assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, hw, MonoidalCategory.whiskerLeft_id,
    Category.id_comp, Iso.inv_hom_id]

/-- The vacuum projector of the last two of three factors is the projector on the inserted
pair. -/
theorem dagger_pairBehind_comp {x x' : C} (w : 𝟙_ C ⟶ x ⊗ x') (a : C) :
    dagger ((ρ_ a).inv ≫ a ◁ w) ≫ (ρ_ a).inv ≫ a ◁ w = a ◁ (dagger w ≫ w) := by
  rw [dagger_comp, IsUnitaryFusion.dagger_whiskerLeft, IsUnitaryFusion.dagger_rightUnitor_inv]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, MonoidalCategory.whiskerLeft_comp]

/-- The overlap of a pair in front of a strand and a pair behind it is the snake of the two
pairs. -/
theorem pairFirst_comp_dagger_pairBehind {a a' : C} (u : 𝟙_ C ⟶ a ⊗ a') (w : 𝟙_ C ⟶ a' ⊗ a) :
    pairFirst u a ≫ dagger ((ρ_ a).inv ≫ a ◁ w) =
      (λ_ a).inv ≫ u ▷ a ≫ (α_ a a' a).hom ≫ a ◁ dagger w ≫ (ρ_ a).hom := by
  rw [pairFirst, dagger_comp, IsUnitaryFusion.dagger_whiskerLeft,
    IsUnitaryFusion.dagger_rightUnitor_inv]
  simp only [Category.assoc]

end Pair

section Blocks

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [IsUnitaryFusion C] [IsCStarCat C]

attribute [local instance] homNormedAddCommGroup homInnerProductSpace

variable {Z : Type*} {z₀ : Z}

/-- Teleportation forwards: on three strands `a`, `a'`, `a`, the pair behind is reachable by
rounds that measure first the last two and then the first two strands, until these are in the
vacuum, when the snake of the two pairs is not zero. Here `pBehind` measures the last two strands
and `pFront` the first two. -/
theorem pairBehind_mem_reachSpace {a a' : C} [Simple a] {u : 𝟙_ C ⟶ a ⊗ a'}
    {w : 𝟙_ C ⟶ a' ⊗ a} (hu : u ≫ dagger u = 𝟙 _)
    {pFront : Z → (a ⊗ a' ⟶ a ⊗ a')} {pBehind : Z → (a' ⊗ a ⟶ a' ⊗ a)}
    (hf : pFront z₀ = dagger u ≫ u) (hb : pBehind z₀ = dagger w ≫ w) {k : ℂ} (hk : k ≠ 0)
    (hsnake : (λ_ a).inv ≫ u ▷ a ≫ (α_ a a' a).hom ≫ a ◁ dagger w ≫ (ρ_ a).hom = k • 𝟙 a) :
    (ρ_ a).inv ≫ a ◁ w ∈ reachSpace
      (fun j z => Linear.rightComp ℂ a (![fun z => a ◁ pBehind z,
        fun z => atFirst (pFront z) a] j z))
      (Linear.rightComp ℂ a (atFirst (pFront z₀) a)) := by
  refine mem_reachSpace_of_comp_dagger
    (P := ![fun z => a ◁ pBehind z, fun z => atFirst (pFront z) a])
    (w := pairFirst u a) ?_ (j := 0) (z := z₀) ?_ hk ?_
  · rw [hf, ← dagger_pairFirst_comp, ← Category.assoc, pairFirst_isometry hu, Category.id_comp]
  · rw [dagger_pairBehind_comp, ← hb]; rfl
  · rw [pairFirst_comp_dagger_pairBehind, hsnake]

/-- Teleportation backwards: the pair in front is reachable by rounds that end in the measurement
of the last two strands, until these are in the vacuum, when the snake of the two pairs is not
zero. -/
theorem pairFirst_mem_reachSpace {a a' : C} [Simple a] {u : 𝟙_ C ⟶ a ⊗ a'}
    {w : 𝟙_ C ⟶ a' ⊗ a} (hw : w ≫ dagger w = 𝟙 _)
    {pFront : Z → (a ⊗ a' ⟶ a ⊗ a')} {pBehind : Z → (a' ⊗ a ⟶ a' ⊗ a)}
    (hf : pFront z₀ = dagger u ≫ u) (hb : pBehind z₀ = dagger w ≫ w) {k : ℂ} (hk : k ≠ 0)
    (hsnake : (λ_ a).inv ≫ u ▷ a ≫ (α_ a a' a).hom ≫ a ◁ dagger w ≫ (ρ_ a).hom = k • 𝟙 a) :
    pairFirst u a ∈ reachSpace
      (fun j z => Linear.rightComp ℂ a (![fun z => atFirst (pFront z) a,
        fun z => a ◁ pBehind z] j z))
      (Linear.rightComp ℂ a (a ◁ pBehind z₀)) := by
  refine mem_reachSpace_of_comp_dagger'
    (P := ![fun z => atFirst (pFront z) a, fun z => a ◁ pBehind z])
    (w := (ρ_ a).inv ≫ a ◁ w) ?_ (j := 0) (z := z₀) ?_ hk ?_
  · rw [hb, ← dagger_pairBehind_comp, ← Category.assoc, pairBehind_isometry hw, Category.id_comp]
  · rw [dagger_pairFirst_comp, ← hf]; rfl
  · rw [pairFirst_comp_dagger_pairBehind, hsnake]

/-- Reset of an arc: on three strands `a'`, `a`, `b` with `b` simple, a pair in front followed
by an endomorphism `M` of the last two strands that is a combination of their charge projectors,
such as the monodromy or its inverse, is reachable by rounds that end in the measurement of the
first two strands, until these are in the vacuum. -/
theorem pairFirst_comp_mem_reachSpace [MonoidalPreadditive C] [MonoidalLinear ℂ C] {a a' b : C}
    [Simple b] [Fintype Z] {w : 𝟙_ C ⟶ a' ⊗ a} (hw : w ≫ dagger w = 𝟙 _)
    {pFront : Z → (a' ⊗ a ⟶ a' ⊗ a)} {pBehind : Z → (a ⊗ b ⟶ a ⊗ b)}
    (hf : pFront z₀ = dagger w ≫ w) {M : a ⊗ b ⟶ a ⊗ b} {μ : Z → ℂ}
    (hM : M = ∑ z, μ z • pBehind z) :
    pairFirst w b ≫ a' ◁ M ∈ reachSpace
      (fun j z => Linear.rightComp ℂ b (![fun z => a' ◁ pBehind z,
        fun z => atFirst (pFront z) b] j z))
      (Linear.rightComp ℂ b (atFirst (pFront z₀) b)) := by
  refine comp_mem_reachSpace_of_eq_sum
    (P := ![fun z => a' ◁ pBehind z, fun z => atFirst (pFront z) b]) ?_ 0 (μ := μ) ?_
  · rw [hf, ← dagger_pairFirst_comp, ← Category.assoc, pairFirst_isometry hw, Category.id_comp]
  · rw [hM, whiskerLeft_sum]
    simp only [MonoidalLinear.whiskerLeft_smul]
    rfl

end Blocks

end TensorCat
