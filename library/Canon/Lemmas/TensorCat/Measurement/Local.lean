/-
Local lemmas on vacuum pairs in a C*-fusion category.
-/
import Canon.Lemmas.TensorCat.CStar.Conjugate.Mate
import Canon.Lemmas.TensorCat.CStar.Decomposition
import Canon.Lemmas.TensorCat.CStar.Dimension
import Canon.Lemmas.TensorCat.CStar.NormalizedPairing

/-!
# Vacuum pairs and their projectors

Let `a` be a simple object of a C*-fusion category and `b` a dual of it. The morphisms
`𝟙 ⟶ a ⊗ b` form a line, spanned by a unit vector `u`, which is the state of a pair in total
charge zero, and `u† ≫ u` is the orthogonal projection onto that charge. Projecting a
neighbouring pair onto charge zero moves a strand across the vacuum pair, up to a nonzero
scalar: this is the algebra behind teleportation by measurements.

## Main results

* `TensorCat.Measurement.exists_eq_smul_coevaluation`: the morphisms `𝟙 ⟶ a ⊗ b` form a line.
* `TensorCat.Measurement.exists_isometry_unit_hom`, `exists_phase_smul_of_isometry`: the unit
  vector of this line exists and is unique up to a phase.
* `TensorCat.Measurement.hom_ext_simple`: morphisms are determined on the morphisms from simple
  objects.
* `TensorCat.Measurement.exists_snake_scalar`: the snake of two vacuum states is a nonzero
  scalar.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace TensorCat.Measurement

open DaggerCategory IsUnitaryFusion

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C]

/-- For a simple `a` with a dual `b`, every morphism `𝟙 ⟶ a ⊗ b` is a multiple of the
coevaluation. -/
theorem exists_eq_smul_coevaluation {a b : C} [Simple a] (p : ExactPairing a b)
    (v : 𝟙_ C ⟶ a ⊗ b) : ∃ c : ℂ, v = c • p.coevaluation' := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  obtain ⟨f, hf⟩ := exists_coevaluation_comp_whiskerRight_eq p v
  obtain ⟨c, hc⟩ := IsLocallyFinite.exists_eq_smul_id_of_simple ℂ a inferInstance f
  exact ⟨c, by rw [← hf, hc, MonoidalLinear.smul_whiskerRight, id_whiskerRight, Linear.comp_smul,
    Category.comp_id]⟩

/-- Two morphisms `𝟙 ⟶ a ⊗ b`, the first of them nonzero, are proportional. -/
theorem exists_eq_smul_of_ne_zero {a b : C} [Simple a] (p : ExactPairing a b)
    {u : 𝟙_ C ⟶ a ⊗ b} (hu : u ≠ 0) (v : 𝟙_ C ⟶ a ⊗ b) : ∃ c : ℂ, v = c • u := by
  obtain ⟨s, rfl⟩ := exists_eq_smul_coevaluation p u
  obtain ⟨t, rfl⟩ := exists_eq_smul_coevaluation p v
  have hs : s ≠ 0 := by
    rintro rfl
    exact hu (zero_smul _ _)
  exact ⟨t * s⁻¹, by rw [smul_smul, inv_mul_cancel_right₀ hs]⟩

variable [DaggerCategory C]

section Unitary

variable [IsUnitaryFusion C]

/-- For a simple `a` with a dual `b`, every morphism `b ⊗ a ⟶ 𝟙` is a multiple of the
evaluation. -/
theorem exists_eq_smul_evaluation {a b : C} [Simple a] (p : ExactPairing a b)
    (r : b ⊗ a ⟶ 𝟙_ C) : ∃ c : ℂ, r = c • p.evaluation' := by
  have hb : Simple b := IsMultitensor.simple_of_exactPairing ℂ a b (h := inferInstance)
  let q : ExactPairing b a :=
    letI := p
    daggerExactPairing a b
  obtain ⟨c, hc⟩ := exists_eq_smul_coevaluation q (dagger r)
  refine ⟨starRingEnd ℂ c, ?_⟩
  have h := congrArg dagger hc
  rw [dagger_dagger, dagger_smul] at h
  exact h.trans (congrArg (_ • ·) (dagger_dagger p.evaluation'))

/-- The snake made of nonzero morphisms `u : 𝟙 ⟶ a ⊗ b` and `w : 𝟙 ⟶ b ⊗ a` is a nonzero
scalar. -/
theorem exists_snake_scalar {a b : C} [Simple a] (p : ExactPairing a b) {u : 𝟙_ C ⟶ a ⊗ b}
    (hu : u ≠ 0) {w : 𝟙_ C ⟶ b ⊗ a} (hw : w ≠ 0) :
    ∃ k : ℂ, k ≠ 0 ∧
      (λ_ a).inv ≫ u ▷ a ≫ (α_ a b a).hom ≫ a ◁ dagger w ≫ (ρ_ a).hom = k • 𝟙 a := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  obtain ⟨s, rfl⟩ := exists_eq_smul_coevaluation p u
  obtain ⟨t, ht⟩ := exists_eq_smul_evaluation p (dagger w)
  have hs : s ≠ 0 := by
    rintro rfl
    exact hu (zero_smul _ _)
  have ht0 : t ≠ 0 := by
    rintro rfl
    rw [zero_smul] at ht
    exact hw ((dagger_eq_zero_iff w).1 ht)
  refine ⟨s * t, mul_ne_zero hs ht0, ?_⟩
  have h := p.evaluation_coevaluation'
  rw [ht]
  simp only [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
    Linear.comp_smul, smul_smul]
  rw [reassoc_of% h]
  simp [mul_comm]

end Unitary

variable [IsCStarFusion C]

/-- The morphisms `𝟙 ⟶ a ⊗ b`, `a` simple with dual `b`, contain a vector of norm one. -/
theorem exists_isometry_unit_hom {a b : C} [Simple a] (p : ExactPairing a b) :
    ∃ u : 𝟙_ C ⟶ a ⊗ b, u ≫ dagger u = 𝟙 (𝟙_ C) := by
  have := IsFusion.simple_unit ℂ C
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have h : p.coevaluation' ≠ 0 :=
    letI := p
    CategoryTheory.Semisimple.coevaluation_ne_zero a b (id_nonzero a)
  obtain ⟨c, -, hc⟩ := exists_smul_isometry_of_ne_zero h
  exact ⟨_, hc⟩

omit [IsCStarFusion C] in
/-- An isometry out of the unit object is not zero. -/
theorem ne_zero_of_isometry {Y : C} {u : 𝟙_ C ⟶ Y} (hu : u ≫ dagger u = 𝟙 (𝟙_ C)) : u ≠ 0 := by
  rintro rfl
  rw [Limits.zero_comp] at hu
  have := IsFusion.simple_unit ℂ C
  exact id_nonzero _ hu.symm

omit [IsCStarFusion C] in
/-- The vector of norm one in `𝟙 ⟶ a ⊗ b` is unique up to a phase. -/
theorem exists_phase_smul_of_isometry {a b : C} [Simple a] (p : ExactPairing a b)
    {u v : 𝟙_ C ⟶ a ⊗ b} (hu : u ≫ dagger u = 𝟙 (𝟙_ C)) (hv : v ≫ dagger v = 𝟙 (𝟙_ C)) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ v = c • u := by
  have := IsFusion.simple_unit ℂ C
  obtain ⟨c, rfl⟩ := exists_eq_smul_of_ne_zero p (ne_zero_of_isometry hu) v
  refine ⟨c, ?_, rfl⟩
  rw [dagger_smul, Linear.smul_comp, Linear.comp_smul, smul_smul, hu] at hv
  have h1 : c * starRingEnd ℂ c = 1 :=
    smul_id_injective ℂ (id_nonzero (𝟙_ C)) (hv.trans (one_smul ℂ _).symm)
  rw [Complex.mul_conj] at h1
  have h2 : Complex.normSq c = 1 := by exact_mod_cast h1
  rw [← pow_left_inj₀ (norm_nonneg c) zero_le_one two_ne_zero, ← Complex.normSq_eq_norm_sq, h2,
    one_pow]

/-- Two morphisms out of an object agree when they agree after every morphism from a simple
object. -/
theorem hom_ext_simple {Y Z : C} {x y : Y ⟶ Z}
    (h : ∀ (z : C) [Simple z] (f : z ⟶ Y), f ≫ x = f ≫ y) : x = y := by
  obtain ⟨d⟩ := nonempty_isometricDecomposition Y
  exact d.hom_ext fun j => h _ (d.v j)

end TensorCat.Measurement
