import Canon.Lemmas.TensorCat.CStar.Trace
import Canon.Lemmas.TensorCat.FPdimValues
import Canon.Lemmas.TensorCat.RankBound
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The Frobenius–Perron trace of a unitary fusion category

On the endomorphisms of an object `Y` of a unitary fusion category `C` in the sense of
C*-categories, the Frobenius–Perron trace `TensorCat.fpTrace Y` is the weighted trace in which a
simple object has its Frobenius–Perron dimension as weight. This file proves its properties: it
is tracial across objects, positive and faithful, its value at the identity is the
Frobenius–Perron dimension, and it is multiplicative for the tensor product of morphisms, which
is the character property of the Frobenius–Perron dimension.

## Main results

* `TensorCat.fpTrace_id`: `fpTrace Y (𝟙 Y) = FPdim Y`.
* `TensorCat.fpTrace_comp_comm`, `TensorCat.fpTrace_conj`.
* `TensorCat.fpTrace_comp_dagger_nonneg`, `TensorCat.fpTrace_comp_dagger_eq_zero_iff`.
* `TensorCat.fpTrace_eq_sum`.
* `TensorCat.fpTrace_tensorHom`, `TensorCat.fpTrace_whiskerLeft`,
  `TensorCat.fpTrace_whiskerRight`.
* `TensorCat.FPdim_pos_of_not_isZero`, `TensorCat.FPdim_pos_of_retract_unit`.
-/

universe v u

open CategoryTheory MonoidalCategory
open scoped ComplexOrder

namespace TensorCat

open DaggerCategory

attribute [local instance] DaggerCategory.starRingEnd DaggerCategory.starModuleEnd

section FPTrace

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C]

omit [DaggerCategory C] [IsCStarFusion C] in
/-- A fusion category has finitely many classes of simple objects. -/
theorem finite_simpleClass_of_isFusion : Finite (SimpleClass C) :=
  SimpleClass.finite_of_isFiniteAbelian ℂ C

omit [DaggerCategory C] [IsCStarFusion C] in
/-- The Frobenius–Perron dimension of the chosen object of a class of simple objects is
positive. -/
theorem FPdim_out_pos (i : SimpleClass C) : 0 < FPdim i.out :=
  lt_of_lt_of_le one_pos
    (FrobeniusPerron.one_le_FPdim ℂ i.out (Simple.not_isZero i.out))

omit [DaggerCategory C] [IsCStarFusion C] in
/-- The trace of the identity is the Frobenius–Perron dimension. -/
theorem fpTrace_id (Y : C) : fpTrace Y (𝟙 Y) = (FPdim Y : ℂ) := by
  classical
  have := finite_simpleClass_of_isFusion (C := C)
  have := Fintype.ofFinite (SimpleClass C)
  rw [fpTrace, wTrace_id, finsum_eq_sum_of_fintype,
    FrobeniusPerron.FPdim_eq_sum_finrank_mul ℂ Y, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.ofReal_mul, Complex.ofReal_natCast, mul_comm]

omit [DaggerCategory C] [IsCStarFusion C] in
/-- The Frobenius–Perron trace is tracial across objects. -/
theorem fpTrace_comp_comm {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X) :
    fpTrace X (f ≫ g) = fpTrace Y (g ≫ f) :=
  have := finite_simpleClass_of_isFusion (C := C)
  wTrace_comp_comm _ f g

/-- The Frobenius–Perron trace is positive. -/
theorem fpTrace_comp_dagger_nonneg {Y Z : C} (f : Y ⟶ Z) : 0 ≤ fpTrace Y (f ≫ dagger f) :=
  have := finite_simpleClass_of_isFusion (C := C)
  wTrace_comp_dagger_nonneg _ (fun i => FrobeniusPerron.FPdim_nonneg i.out) f

/-- The Frobenius–Perron trace is faithful. -/
theorem fpTrace_comp_dagger_eq_zero_iff {Y Z : C} (f : Y ⟶ Z) :
    fpTrace Y (f ≫ dagger f) = 0 ↔ f = 0 :=
  have := finite_simpleClass_of_isFusion (C := C)
  wTrace_comp_dagger_eq_zero_iff _ (fun i => FrobeniusPerron.FPdim_nonneg i.out)
    (fun i _ => FPdim_out_pos i) f

omit [IsCStarFusion C] in
/-- The Frobenius–Perron trace in an isometric decomposition. -/
theorem fpTrace_eq_sum {Y : C} (d : IsometricDecomposition Y) (x : End Y) :
    fpTrace Y x = ∑ a, (FPdim (d.cls a).out : ℂ) * daggerInner (d.v a ≫ x) (d.v a) :=
  have := finite_simpleClass_of_isFusion (C := C)
  wTrace_eq_sum _ d x

omit [DaggerCategory C] [IsCStarFusion C] in
/-- The Frobenius–Perron trace is invariant under conjugation by an isomorphism. -/
theorem fpTrace_conj {X Y : C} (e : X ≅ Y) (x : End X) :
    fpTrace Y (e.inv ≫ x ≫ e.hom) = fpTrace X x :=
  have := finite_simpleClass_of_isFusion (C := C)
  wTrace_conj _ e x

omit [IsCStarFusion C] in
/-- One term of the Frobenius–Perron trace of a tensor product of endomorphisms, cut down by a
summand of an isometric decomposition of each factor. -/
theorem fpTrace_tensorHom_comp_summand {Y Z : C} (d : IsometricDecomposition Y)
    (d' : IsometricDecomposition Z) (x : End Y) (y : End Z) (a : d.J) (b : d'.J) :
    fpTrace (Y ⊗ Z) (((x : Y ⟶ Y) ⊗ₘ (y : Z ⟶ Z)) ≫
        ((dagger (d.v a) ≫ d.v a) ⊗ₘ (dagger (d'.v b) ≫ d'.v b))) =
      ((FPdim (d.cls a).out : ℂ) * daggerInner (d.v a ≫ x) (d.v a)) *
        ((FPdim (d'.cls b).out : ℂ) * daggerInner (d'.v b ≫ y) (d'.v b)) := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  have h1 : ((x : Y ⟶ Y) ⊗ₘ (y : Z ⟶ Z)) ≫
      ((dagger (d.v a) ≫ d.v a) ⊗ₘ (dagger (d'.v b) ≫ d'.v b)) =
      (((x : Y ⟶ Y) ≫ dagger (d.v a)) ⊗ₘ ((y : Z ⟶ Z) ≫ dagger (d'.v b))) ≫
        (d.v a ⊗ₘ d'.v b) := by
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.assoc, Category.assoc]
  have h2 : (d.v a ⊗ₘ d'.v b) ≫
      (((x : Y ⟶ Y) ≫ dagger (d.v a)) ⊗ₘ ((y : Z ⟶ Z) ≫ dagger (d'.v b))) =
      (daggerInner (d.v a ≫ x) (d.v a) * daggerInner (d'.v b ≫ y) (d'.v b)) •
        𝟙 ((d.cls a).out ⊗ (d'.cls b).out) := by
    rw [tensorHom_comp_tensorHom, d.comp_comp_dagger_self x a, d'.comp_comp_dagger_self y b,
      tensorHom_def, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
      id_whiskerRight, MonoidalCategory.whiskerLeft_id, Linear.smul_comp, Linear.comp_smul,
      Category.comp_id, smul_smul]
  rw [h1, fpTrace_comp_comm, h2]
  change fpTrace _ ((daggerInner (d.v a ≫ x) (d.v a) * daggerInner (d'.v b ≫ y) (d'.v b)) •
    (𝟙 ((d.cls a).out ⊗ (d'.cls b).out) : End ((d.cls a).out ⊗ (d'.cls b).out))) = _
  rw [map_smul, fpTrace_id, FrobeniusPerron.FPdim_tensor ℂ, Complex.ofReal_mul, smul_eq_mul]
  ring

/-- **The Frobenius–Perron trace is multiplicative.** The trace of a tensor product of
endomorphisms is the product of their traces; this is the character property of the
Frobenius–Perron dimension. -/
theorem fpTrace_tensorHom {Y Z : C} (x : End Y) (y : End Z) :
    fpTrace (Y ⊗ Z) (x ⊗ₘ y) = fpTrace Y x * fpTrace Z y := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  obtain ⟨d⟩ := nonempty_isometricDecomposition Y
  obtain ⟨d'⟩ := nonempty_isometricDecomposition Z
  have h1 : ((x : Y ⟶ Y) ⊗ₘ (y : Z ⟶ Z)) =
      ∑ a, ∑ b, ((x : Y ⟶ Y) ⊗ₘ (y : Z ⟶ Z)) ≫
        ((dagger (d.v a) ≫ d.v a) ⊗ₘ (dagger (d'.v b) ≫ d'.v b)) := by
    have h2 : ∀ a, ∑ b, ((x : Y ⟶ Y) ⊗ₘ (y : Z ⟶ Z)) ≫
        ((dagger (d.v a) ≫ d.v a) ⊗ₘ (dagger (d'.v b) ≫ d'.v b)) =
        ((x : Y ⟶ Y) ⊗ₘ (y : Z ⟶ Z)) ≫ ((dagger (d.v a) ≫ d.v a) ⊗ₘ 𝟙 Z) := by
      intro a
      rw [← Preadditive.comp_sum, ← tensor_sum, d'.sum_dagger_comp]
    rw [Finset.sum_congr rfl fun a _ => h2 a, ← Preadditive.comp_sum, ← sum_tensor,
      d.sum_dagger_comp, id_tensorHom_id, Category.comp_id]
  change fpTrace (Y ⊗ Z) (((x : Y ⟶ Y) ⊗ₘ (y : Z ⟶ Z) : Y ⊗ Z ⟶ Y ⊗ Z)) = _
  rw [h1]
  change fpTrace (Y ⊗ Z) (∑ a, ∑ b, ((((x : Y ⟶ Y) ⊗ₘ (y : Z ⟶ Z)) ≫
    ((dagger (d.v a) ≫ d.v a) ⊗ₘ (dagger (d'.v b) ≫ d'.v b)) : Y ⊗ Z ⟶ Y ⊗ Z) :
      End (Y ⊗ Z))) = _
  rw [map_sum]
  simp_rw [map_sum, fpTrace_tensorHom_comp_summand d d' x y]
  rw [fpTrace_eq_sum d x, fpTrace_eq_sum d' y, Finset.sum_mul_sum]

/-- The Frobenius–Perron trace of `𝟙 ⊗ y` is the Frobenius–Perron dimension of the left factor
times the trace of `y`. -/
theorem fpTrace_whiskerLeft (Y : C) {Z : C} (y : End Z) :
    fpTrace (Y ⊗ Z) (Y ◁ y) = (FPdim Y : ℂ) * fpTrace Z y := by
  rw [← fpTrace_id Y, ← fpTrace_tensorHom]
  exact congrArg (fpTrace (Y ⊗ Z)) (id_tensorHom Y (y : Z ⟶ Z)).symm

/-- The Frobenius–Perron trace of `x ⊗ 𝟙` is the trace of `x` times the Frobenius–Perron
dimension of the right factor. -/
theorem fpTrace_whiskerRight {Y : C} (x : End Y) (Z : C) :
    fpTrace (Y ⊗ Z) (x ▷ Z) = fpTrace Y x * (FPdim Z : ℂ) := by
  rw [← fpTrace_id Z, ← fpTrace_tensorHom]
  exact congrArg (fpTrace (Y ⊗ Z)) (tensorHom_id (x : Y ⟶ Y) Z).symm

omit [DaggerCategory C] [IsCStarFusion C] in
/-- A non-zero object of a fusion category has positive Frobenius–Perron dimension. -/
theorem FPdim_pos_of_not_isZero {A : C} (hA : ¬ Limits.IsZero A) : 0 < FPdim A :=
  lt_of_lt_of_le one_pos (FrobeniusPerron.one_le_FPdim ℂ A hA)

omit [DaggerCategory C] [IsCStarFusion C] in
/-- An object of a fusion category that has the unit object as a retract has positive
Frobenius–Perron dimension. -/
theorem FPdim_pos_of_retract_unit {A : C} (r : Retract (𝟙_ C) A) : 0 < FPdim A := by
  refine FPdim_pos_of_not_isZero fun hA => ?_
  have h1 : 𝟙 (𝟙_ C) = 0 := by
    rw [← r.retract, hA.eq_of_tgt r.i 0, Limits.zero_comp]
  have h2 : FPdim (𝟙_ C) = 0 :=
    FrobeniusPerron.FPdim_of_isZero ((Limits.IsZero.iff_id_eq_zero _).2 h1)
  rw [FrobeniusPerron.FPdim_unit ℂ] at h2
  exact one_ne_zero h2

end FPTrace

end TensorCat
