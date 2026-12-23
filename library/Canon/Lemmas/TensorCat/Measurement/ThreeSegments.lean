import Canon.Lemmas.TensorCat.Measurement.HalfTwist
import Canon.Lemmas.TensorCat.Measurement.PairOps

/-!
# The half twist by measurements of three pairs of four anyons

Four strands `a`, `b`, `a`, `a` stand in a row, the second and the third being a vacuum pair. The
charges of three pairs are measured: of the first two strands, of the middle two, and of the
second and the fourth strand, along a segment that passes behind the third. Forced measurements
of these pairs, one after the other, exchange the first and the last strand, in one order of the
pairs counterclockwise and in the reversed order clockwise, and bring the vacuum pair back.

## Main results

* `TensorCat.Measurement.carries_forced_block`: forced measurement between two unit states of
  three strands that are not orthogonal.
* `TensorCat.Measurement.threeSegments`: the measurements of the three pairs.
* `TensorCat.Measurement.exists_carries_exchange`: both exchanges.
-/

universe v u

namespace TensorCat.Measurement

open CategoryTheory MonoidalCategory DaggerCategory IsUnitaryFusion Anyon.ForcedMeasurement

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] {Z : Type*} [Fintype Z]

attribute [local instance] homNormedAddCommGroup homInnerProductSpace

omit [MonoidalCategory C] [IsFusion ℂ C] in
/-- Two measurements taken together. -/
theorem isMeasurement_pair {Y : C} {p q : Z → (Y ⟶ Y)} (hp : IsMeasurement fun _ : Unit => p)
    (hq : IsMeasurement fun _ : Unit => q) : IsMeasurement ![p, q] :=
  ⟨fun i z => by fin_cases i; exacts [hp.dagger_eq () z, hq.dagger_eq () z],
    fun i z => by fin_cases i; exacts [hp.comp_self () z, hq.comp_self () z],
    fun i => by fin_cases i; exacts [hp.sum_eq (), hq.sum_eq ()]⟩

omit [MonoidalCategory C] [IsFusion ℂ C] in
/-- A measurement seen through a unitary. -/
theorem IsMeasurement.conj {X Y : C} {p : Z → (Y ⟶ Y)} (hp : IsMeasurement fun _ : Unit => p)
    {f : X ⟶ Y} (hf : f ≫ dagger f = 𝟙 X) (hf' : dagger f ≫ f = 𝟙 Y) :
    IsMeasurement fun _ : Unit => fun z => f ≫ p z ≫ dagger f :=
  ⟨fun i z => by rw [dagger_comp, dagger_comp, dagger_dagger, hp.dagger_eq i z, Category.assoc],
    fun i z => by simp only [Category.assoc, reassoc_of% hf', reassoc_of% hp.comp_self i z],
    fun i => by rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, hp.sum_eq i, Category.id_comp,
      hf]⟩

/-- A measurement of the strands behind a strand. -/
theorem IsMeasurement.whiskerLeft [IsUnitaryFusion C] {Y : C} {p : Z → (Y ⟶ Y)}
    (hp : IsMeasurement fun _ : Unit => p) (a : C) :
    IsMeasurement fun _ : Unit => fun z => a ◁ p z :=
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  ⟨fun i z => by rw [dagger_whiskerLeft, hp.dagger_eq i z],
    fun i z => by rw [← MonoidalCategory.whiskerLeft_comp, hp.comp_self i z],
    fun i => by rw [← whiskerLeft_sum, hp.sum_eq i, MonoidalCategory.whiskerLeft_id]⟩

/-- A measurement of the first two strands in front of a tail. -/
theorem IsMeasurement.atFirst [IsUnitaryFusion C] {x y : C} {p : Z → (x ⊗ y ⟶ x ⊗ y)}
    (hp : IsMeasurement fun _ : Unit => p) (R : C) :
    IsMeasurement fun _ : Unit => fun z => Measurement.atFirst (p z) R :=
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  ⟨fun i z => by rw [dagger_atFirst, hp.dagger_eq i z],
    fun i z => by rw [atFirst_comp, hp.comp_self i z],
    fun i => by
      rw [show ∑ z, Measurement.atFirst (p z) R = Measurement.atFirst (∑ z, p z) R by
        simp [Measurement.atFirst, sum_whiskerRight, Preadditive.sum_comp, Preadditive.comp_sum],
        hp.sum_eq i, atFirst_id]⟩

/-- Forced measurement on three strands with a tail: if the outcomes `z₀` of two measurements are
the projections onto unit states `v₁` and `v₀` that are not orthogonal, then measuring the two
alternately until the second one gives `z₀` carries `v₁` to `v₀`. -/
theorem carries_forced_block [IsUnitaryFusion C] [IsCStarCat C] {s a b c : C} [Simple s]
    {p : Fin 2 → Z → (a ⊗ (b ⊗ c) ⟶ a ⊗ (b ⊗ c))} (hp : IsMeasurement p) {z₀ : Z}
    {v₁ v₀ : s ⟶ a ⊗ (b ⊗ c)} (h₀ : v₀ ≫ dagger v₀ = 𝟙 s) (hp₁ : p 0 z₀ = dagger v₁ ≫ v₁)
    (hp₀ : p 1 z₀ = dagger v₀ ≫ v₀) {k : ℂ} (hk : k ≠ 0) (h : v₁ ≫ dagger v₀ = k • 𝟙 s) (R : C)
    {Γ' : Type*} (φ : Fin 2 → Γ')
    {meas' : Γ' → Z → (a ⊗ (b ⊗ (c ⊗ R)) ⟶ a ⊗ (b ⊗ (c ⊗ R)))}
    (hmeas : ∀ g z,
      blockFirst (𝟙 (a ⊗ (b ⊗ c))) R ≫ meas' (φ g) z = blockFirst (p g z) R) :
    ∃ next : List Z → Option Γ', Carries meas' next (blockFirst v₁ R) (blockFirst v₀ R) := by
  classical
  refine ⟨_, carries_alternate_block hp (z₀ := z₀)
    (mem_reachSpace_of_comp_dagger' (P := p) (w := v₀) ?_ (j := 0) (z := z₀) hp₁ hk h)
    (fun x => ⟨daggerInner x v₀, ?_⟩) R φ hmeas⟩
  · rw [hp₀, ← Category.assoc, h₀, Category.id_comp]
  · rw [hp₀, comp_dagger_comp_self]

variable [IsCStarFusion C] [BraidedCategory C] [IsUnitaryBraidedFusion C]
  {P : ∀ a b : C, Z → (a ⊗ b ⟶ a ⊗ b)} {z₀ : Z}

/-- The measurements of the charges of three pairs of the strands `a`, `b`, `a`, `a` in front of a
tail: of the first two strands, of the middle two, and of the second and the fourth, along a
segment that passes behind the third. -/
def threeSegments (P : ∀ a b : C, Z → (a ⊗ b ⟶ a ⊗ b)) (a b R : C) :
    Fin 3 → Z → (a ⊗ (b ⊗ (a ⊗ (a ⊗ R))) ⟶ a ⊗ (b ⊗ (a ⊗ (a ⊗ R)))) :=
  ![fun z => atFirst (P a b z) (a ⊗ (a ⊗ R)), fun z => a ◁ atFirst (P b a z) (a ⊗ R),
    fun z => a ◁ b ◁ atFirst (β_ a a).hom R ≫ a ◁ atFirst (P b a z) (a ⊗ R) ≫
      a ◁ b ◁ atFirst (β_ a a).inv R]

omit [IsCStarFusion C] in
/-- The three measurements are complete families of orthogonal projections. -/
theorem isMeasurement_threeSegments (hP : IsPairFamily P) (a b R : C) :
    IsMeasurement (threeSegments P a b R) := by
  have h₀ := (hP a b).atFirst (a ⊗ (a ⊗ R))
  have h₁ := ((hP b a).atFirst (a ⊗ R)).whiskerLeft a
  have hd : dagger (a ◁ b ◁ atFirst (β_ a a).hom R) = a ◁ b ◁ atFirst (β_ a a).inv R := by
    rw [dagger_whiskerLeft, dagger_whiskerLeft, dagger_atFirst,
      IsUnitaryBraidedFusion.dagger_braiding]
  have h₂ := h₁.conj (f := a ◁ b ◁ atFirst (β_ a a).hom R)
    (by rw [hd]; simp [← MonoidalCategory.whiskerLeft_comp, atFirst_comp])
    (by rw [hd]; simp [← MonoidalCategory.whiskerLeft_comp, atFirst_comp])
  rw [hd] at h₂
  exact ⟨fun i z => by
      fin_cases i; exacts [h₀.dagger_eq () z, h₁.dagger_eq () z, h₂.dagger_eq () z],
    fun i z => by fin_cases i; exacts [h₀.comp_self () z, h₁.comp_self () z, h₂.comp_self () z],
    fun i => by fin_cases i; exacts [h₀.sum_eq (), h₁.sum_eq (), h₂.sum_eq ()]⟩

/-- Forced measurement of the first two and of the middle two strands moves a vacuum pair from one
of these places to the other. -/
theorem exists_carries_first (hP : IsChargeFamily P z₀) {a b : C} [Simple a] (p : ExactPairing a b)
    {u : 𝟙_ C ⟶ a ⊗ b} (hu : u ≫ dagger u = 𝟙 (𝟙_ C)) {w : 𝟙_ C ⟶ b ⊗ a}
    (hw : w ≫ dagger w = 𝟙 (𝟙_ C)) (R : C) :
    (∃ next : List Z → Option (Fin 2),
      Carries ![fun z => atFirst (P a b z) (a ⊗ R), fun z => a ◁ atFirst (P b a z) R] next
        (pairFirst u (a ⊗ R)) (a ◁ pairFirst w R)) ∧
    ∃ next : List Z → Option (Fin 2),
      Carries ![fun z => atFirst (P a b z) (a ⊗ R), fun z => a ◁ atFirst (P b a z) R] next
        (a ◁ pairFirst w R) (pairFirst u (a ⊗ R)) := by
  have hb : Simple b := IsMultitensor.simple_of_exactPairing ℂ a b (h := inferInstance)
  let q : ExactPairing b a :=
    letI := p
    daggerExactPairing a b
  obtain ⟨k, hk, hsnake⟩ :=
    exists_snake_scalar p (ne_zero_of_isometry hu) (ne_zero_of_isometry hw)
  have hf := hP.vacuum a b p u hu
  have hb' := hP.vacuum b a q w hw
  obtain ⟨hm₁, hm₂⟩ := isMeasurement_block hP.isPairFamily a b a
  have hov := pairFirst_comp_dagger_pairBehind u w
  rw [hsnake] at hov
  have hov' := congrArg dagger hov
  rw [dagger_comp, dagger_dagger, dagger_smul, dagger_id] at hov'
  rw [pairFirst_eq_blockFirst, whiskerLeft_pairFirst_eq_blockFirst]
  constructor
  · refine carries_forced_block hm₂ (pairBehind_isometry hw a) (z₀ := z₀) ?_ ?_ hk hov R id
      fun g z => ?_
    · rw [dagger_pairFirst_comp, ← hf]; rfl
    · rw [dagger_pairBehind_comp, ← hb']; rfl
    · fin_cases g
      · exact (blockFirst_id_comp a b a R z).2
      · exact (blockFirst_id_comp a b a R z).1
  · refine carries_forced_block hm₁ (pairFirst_isometry hu a) (z₀ := z₀) ?_ ?_
      (star_ne_zero.2 hk) hov' R ![1, 0] fun g z => ?_
    · rw [dagger_pairBehind_comp, ← hb']; rfl
    · rw [dagger_pairFirst_comp, ← hf]; rfl
    · fin_cases g
      · exact (blockFirst_id_comp a b a R z).1
      · exact (blockFirst_id_comp a b a R z).2

/-- A vacuum pair in front of a strand and the same pair with that strand brought between its two
strands, behind which the second one is moved, are not orthogonal. -/
theorem exists_overlap_behind {a b : C} [Simple a] (p : ExactPairing a b) {w : 𝟙_ C ⟶ b ⊗ a}
    (hw : w ≫ dagger w = 𝟙 (𝟙_ C)) :
    ∃ k : ℂ, k ≠ 0 ∧ (pairFirst w a ≫ b ◁ (β_ a a).inv) ≫ dagger (pairFirst w a) = k • 𝟙 a := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  obtain ⟨τ, hτ, h⟩ := exists_overlap_first p hw
  refine ⟨starRingEnd ℂ τ, star_ne_zero.2 hτ, ?_⟩
  have h' := h (𝟙_ C)
  rw [pairFirst_eq_blockFirst, ← Category.assoc, blockFirst_whiskerLeft_atFirst,
    blockFirst_comp_dagger_blockFirst] at h'
  rw [← cancel_epi (ρ_ a).hom, ← rightUnitor_naturality, h']
  simp [Linear.smul_comp, Linear.comp_smul]

/-- Forced measurement of the first two of three strands `b`, `a`, `a` and of the first and the
last one moves a vacuum pair from one of these places to the other. -/
theorem exists_carries_behind (hP : IsChargeFamily P z₀) {a b : C} [Simple a]
    (p : ExactPairing a b) {w : 𝟙_ C ⟶ b ⊗ a} (hw : w ≫ dagger w = 𝟙 (𝟙_ C)) (R : C) :
    (∃ next : List Z → Option (Fin 2),
      Carries ![fun z => atFirst (P b a z) (a ⊗ R), fun z => b ◁ atFirst (β_ a a).hom R ≫
          atFirst (P b a z) (a ⊗ R) ≫ b ◁ atFirst (β_ a a).inv R] next
        (pairFirst w (a ⊗ R)) (pairFirst w (a ⊗ R) ≫ b ◁ atFirst (β_ a a).inv R)) ∧
    ∃ next : List Z → Option (Fin 2),
      Carries ![fun z => atFirst (P b a z) (a ⊗ R), fun z => b ◁ atFirst (β_ a a).hom R ≫
          atFirst (P b a z) (a ⊗ R) ≫ b ◁ atFirst (β_ a a).inv R] next
        (pairFirst w (a ⊗ R) ≫ b ◁ atFirst (β_ a a).inv R) (pairFirst w (a ⊗ R)) := by
  have hb : Simple b := IsMultitensor.simple_of_exactPairing ℂ a b (h := inferInstance)
  let q : ExactPairing b a :=
    letI := p
    daggerExactPairing a b
  have hb' := hP.vacuum b a q w hw
  obtain ⟨k, hk, hov⟩ := exists_overlap_behind p hw
  have hov' := congrArg dagger hov
  rw [dagger_comp, dagger_dagger, dagger_smul, dagger_id] at hov'
  have hdβ : dagger (b ◁ (β_ a a).hom) = b ◁ (β_ a a).inv := by
    rw [dagger_whiskerLeft, IsUnitaryBraidedFusion.dagger_braiding]
  have hdβ' : dagger (b ◁ (β_ a a).inv) = b ◁ (β_ a a).hom := by
    rw [dagger_whiskerLeft, IsUnitaryBraidedFusion.dagger_braiding_inv]
  have hβ : b ◁ (β_ a a).hom ≫ b ◁ (β_ a a).inv = 𝟙 _ := by
    rw [← MonoidalCategory.whiskerLeft_comp, Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id]
  have hβ' : b ◁ (β_ a a).inv ≫ b ◁ (β_ a a).hom = 𝟙 _ := by
    rw [← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id]
  have h1 := (hP.isPairFamily b a).atFirst a
  have h2 := h1.conj (f := b ◁ (β_ a a).hom) (by rw [hdβ, hβ]) (by rw [hdβ, hβ'])
  rw [hdβ] at h2
  have hv := pairFirst_isometry hw a
  have hv' : (pairFirst w a ≫ b ◁ (β_ a a).inv) ≫ dagger (pairFirst w a ≫ b ◁ (β_ a a).inv) =
      𝟙 a := by
    rw [dagger_comp, hdβ', Category.assoc, reassoc_of% hβ', hv]
  have hz1 : atFirst (P b a z₀) a = dagger (pairFirst w a) ≫ pairFirst w a := by
    rw [dagger_pairFirst_comp, ← hb']
  have hz2 : b ◁ (β_ a a).hom ≫ atFirst (P b a z₀) a ≫ b ◁ (β_ a a).inv =
      dagger (pairFirst w a ≫ b ◁ (β_ a a).inv) ≫ pairFirst w a ≫ b ◁ (β_ a a).inv := by
    rw [dagger_comp, hdβ', hz1]
    simp only [Category.assoc]
  have hblock : ∀ z, blockFirst (𝟙 (b ⊗ (a ⊗ a))) R ≫ (b ◁ atFirst (β_ a a).hom R ≫
      atFirst (P b a z) (a ⊗ R) ≫ b ◁ atFirst (β_ a a).inv R) =
        blockFirst (b ◁ (β_ a a).hom ≫ atFirst (P b a z) a ≫ b ◁ (β_ a a).inv) R := fun z => by
    rw [blockFirst_whiskerLeft_atFirst_assoc, blockFirst_atFirst_assoc,
      blockFirst_whiskerLeft_atFirst, Category.id_comp, Category.assoc]
  rw [pairFirst_eq_blockFirst, blockFirst_whiskerLeft_atFirst]
  constructor
  · refine carries_forced_block (isMeasurement_pair h1 h2) hv' (z₀ := z₀) hz1 hz2
      (star_ne_zero.2 hk) hov' R id fun g z => ?_
    fin_cases g
    · exact (blockFirst_id_comp b a a R z).2
    · exact hblock z
  · refine carries_forced_block (isMeasurement_pair h2 h1) hv (z₀ := z₀) hz2 hz1 hk hov R ![1, 0]
      fun g z => ?_
    fin_cases g
    · exact hblock z
    · exact (blockFirst_id_comp b a a R z).2

/-- **Exchange by measurements of three pairs.** A vacuum pair stands between two strands of
charge `a`. Forced measurements of the pairs `12`, `24` and `23`, in this order, exchange the two
strands counterclockwise, in the order `24`, `12` and `23` clockwise, and leave the vacuum pair in
its place. -/
theorem exists_carries_exchange (hP : IsChargeFamily P z₀) {a b : C} [Simple a]
    (p : ExactPairing a b) {w : 𝟙_ C ⟶ b ⊗ a} (hw : w ≫ dagger w = 𝟙 (𝟙_ C)) (R : C)
    (hX : 𝟙 (a ⊗ (a ⊗ R)) ≠ 0) :
    (∃ next : List Z → Option (Fin 3), Carries (threeSegments P a b R) next
      (a ◁ pairFirst w (a ⊗ R)) (atFirst (β_ a a).hom R ≫ a ◁ pairFirst w (a ⊗ R))) ∧
    ∃ next : List Z → Option (Fin 3), Carries (threeSegments P a b R) next
      (a ◁ pairFirst w (a ⊗ R)) (atFirst (β_ a a).inv R ≫ a ◁ pairFirst w (a ⊗ R)) := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  obtain ⟨u, hu⟩ := exists_isometry_unit_hom p
  set S := a ◁ b ◁ atFirst (β_ a a).hom R with hS
  set S' := a ◁ b ◁ atFirst (β_ a a).inv R with hS'
  set W := a ◁ pairFirst w (a ⊗ R) with hW
  set U := pairFirst u (a ⊗ (a ⊗ R)) with hU
  have hSS : S' ≫ S = 𝟙 _ := by
    rw [hS, hS', ← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp,
      atFirst_comp, Iso.inv_hom_id, atFirst_id, MonoidalCategory.whiskerLeft_id,
      MonoidalCategory.whiskerLeft_id]
  have hdS : dagger S' = S := by
    rw [hS', dagger_whiskerLeft, dagger_whiskerLeft, dagger_atFirst,
      IsUnitaryBraidedFusion.dagger_braiding_inv]
  have hS'S' : S' ≫ dagger S' = 𝟙 _ := by rw [hdS, hSS]
  have hcomm : ∀ z, S' ≫ atFirst (P a b z) (a ⊗ (a ⊗ R)) =
      atFirst (P a b z) (a ⊗ (a ⊗ R)) ≫ S' := fun z => atFirst_naturality _ _
  have hUS : U ≫ S' = atFirst (β_ a a).inv R ≫ U := (pairFirst_naturality u _).symm
  have hβ : atFirst (β_ a a).hom R ≫ dagger (atFirst (β_ a a).hom R) = 𝟙 _ :=
    atFirst_comp_dagger (by rw [IsUnitaryBraidedFusion.dagger_braiding, Iso.hom_inv_id]) R
  have hβ' : atFirst (β_ a a).inv R ≫ dagger (atFirst (β_ a a).inv R) = 𝟙 _ :=
    atFirst_comp_dagger (by rw [IsUnitaryBraidedFusion.dagger_braiding_inv, Iso.inv_hom_id]) R
  have hββ : atFirst (β_ a a).hom R ≫ atFirst (β_ a a).inv R = 𝟙 _ := by
    rw [atFirst_comp, Iso.hom_inv_id, atFirst_id]
  -- teleportation by the pairs `12` and `23`, and behind the third strand by `12` and `24`
  obtain ⟨⟨n₁, h₁⟩, ⟨n₂, h₂⟩⟩ := exists_carries_first hP p hu hw (a ⊗ R)
  have map01 := fun {E F : a ⊗ (a ⊗ R) ⟶ a ⊗ (b ⊗ (a ⊗ (a ⊗ R)))} {n : List Z → Option (Fin 2)}
      (h : Carries ![fun z => atFirst (P a b z) (a ⊗ (a ⊗ R)),
        fun z => a ◁ atFirst (P b a z) (a ⊗ R)] n E F) =>
    h.map (meas' := threeSegments P a b R) ![0, 1] (𝟙 _) (by rw [dagger_id, Category.comp_id])
      fun g z => by fin_cases g <;> exact (Category.id_comp _).trans (Category.comp_id _).symm
  have map02 := fun {E F : a ⊗ (a ⊗ R) ⟶ a ⊗ (b ⊗ (a ⊗ (a ⊗ R)))} {n : List Z → Option (Fin 2)}
      (h : Carries ![fun z => atFirst (P a b z) (a ⊗ (a ⊗ R)),
        fun z => a ◁ atFirst (P b a z) (a ⊗ R)] n E F) =>
    h.map (meas' := threeSegments P a b R) ![0, 2] S' hS'S' fun g z => by
      fin_cases g
      · exact hcomm z
      · show S' ≫ S ≫ a ◁ atFirst (P b a z) (a ⊗ R) ≫ S' = _
        rw [reassoc_of% hSS]
        rfl
  -- the exchange of the places of the pair by `23` and `24`
  obtain ⟨⟨n₃, h₃⟩, ⟨n₄, h₄⟩⟩ := exists_carries_behind hP p hw R
  have map12 := fun {E F : a ⊗ R ⟶ b ⊗ (a ⊗ (a ⊗ R))} {n : List Z → Option (Fin 2)}
      (h : Carries ![fun z => atFirst (P b a z) (a ⊗ R), fun z => b ◁ atFirst (β_ a a).hom R ≫
        atFirst (P b a z) (a ⊗ R) ≫ b ◁ atFirst (β_ a a).inv R] n E F) =>
    (h.functor (tensorLeft a) fun f => (dagger_whiskerLeft a f).symm).map
      (meas' := threeSegments P a b R) ![1, 2] (𝟙 _)
      (by rw [dagger_id]; exact Category.comp_id _) fun g z => by
        fin_cases g
        · exact (Category.id_comp _).trans (Category.comp_id _).symm
        · refine (Category.id_comp _).trans (Eq.trans ?_ (Category.comp_id _).symm)
          show S ≫ a ◁ atFirst (P b a z) (a ⊗ R) ≫ S' = a ◁ (_ ≫ _ ≫ _)
          rw [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp]
  have hm := isMeasurement_threeSegments hP.isPairFamily a b R
  have hWi : W ≫ dagger W = 𝟙 _ := whiskerLeft_comp_dagger (pairFirst_comp_dagger hw _)
  have hUi : U ≫ dagger U = 𝟙 _ := pairFirst_comp_dagger hu _
  have hWS : (W ≫ S') ≫ dagger (W ≫ S') = 𝟙 _ := by
    rw [dagger_comp, Category.assoc, reassoc_of% hS'S', hWi]
  have e₁ : (tensorLeft a).map (pairFirst w (a ⊗ R)) ≫ 𝟙 _ = W := Category.comp_id _
  have e₂ : (tensorLeft a).map (pairFirst w (a ⊗ R) ≫ b ◁ atFirst (β_ a a).inv R) ≫ 𝟙 _ =
      W ≫ S' := (Category.comp_id _).trans (MonoidalCategory.whiskerLeft_comp _ _ _)
  have t₁ := map01 h₁
  have t₂ := map01 h₂
  have t₃ := (map02 h₁).precomp _ hβ
  have t₄ := map02 h₂
  have t₅ := map12 h₃
  have t₆ := (map12 h₄).precomp _ hβ
  rw [Category.comp_id, Category.comp_id] at t₁ t₂
  rw [hUS, reassoc_of% hββ] at t₃
  rw [hUS] at t₄
  rw [e₁, e₂] at t₅ t₆
  have hiso : ∀ {Y : C} {f : a ⊗ (a ⊗ R) ⟶ Y} {g : a ⊗ (a ⊗ R) ⟶ a ⊗ (a ⊗ R)},
      g ≫ dagger g = 𝟙 _ → f ≫ dagger f = 𝟙 _ → (g ≫ f) ≫ dagger (g ≫ f) = 𝟙 _ := by
    intro Y f g hg hf
    rw [dagger_comp, Category.assoc, reassoc_of% hf, hg]
  exact ⟨⟨_, (t₂.trans hm t₃ hWi hUi hX).trans hm t₆ hWi (hiso hβ hWS) hX⟩,
    ⟨_, (t₅.trans hm t₄ hWi hWS hX).trans hm (t₁.precomp _ hβ') hWi (hiso hβ' hUi) hX⟩⟩

end TensorCat.Measurement
