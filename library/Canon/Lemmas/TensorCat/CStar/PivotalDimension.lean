import Canon.Lemmas.StringNet.Fusion
import Canon.Lemmas.TensorCat.CStar.FPTrace
import Canon.Lemmas.TensorCat.CStar.StandardPairing
import Canon.Lemmas.TensorCat.GlobalDimSpherical
import Canon.Lemmas.TensorCat.PivotalDim
import Canon.Lemmas.TensorCat.RankBound

/-!
# The dimensions of a pivotal C*-fusion category

The squared norm of a simple object of a C*-fusion category is the square of its Frobenius–Perron
dimension, and for every pivotal structure its dimension has the Frobenius–Perron dimension as its
absolute value.
-/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory DaggerCategory
open PivotalCategoryB (scalarDim)

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C]

/-- In a C*-fusion category the squared norm of a simple object is the square of its
Frobenius–Perron dimension. -/
theorem squaredNorm_eq_FPdim_sq [RightRigidCategory C] [DaggerCategory C] [IsCStarFusion C] (X : C)
    [Simple X] : squaredNorm ℂ X = (FPdim X : ℂ) ^ 2 := by
  obtain ⟨Y, p, hr, hl⟩ := exists_exactPairing_fpTrace X
  let := p
  let q : ExactPairing Y X := daggerExactPairing X Y
  have h₁ : Pivotal.rightTrace X Y (𝟙 X) = (FPdim X : ℂ) • 𝟙 (𝟙_ C) := by
    rw [← fpTrace_id, ← hr]
    rfl
  have h₂ : Pivotal.leftTrace X Y (𝟙 X) = (FPdim X : ℂ) • 𝟙 (𝟙_ C) := by
    rw [← fpTrace_id, ← hl]
    rfl
  rw [squaredNorm_eq_mul_of_exactPairing ℂ X Y h₂ h₁, sq]

variable [RigidCategory C] [PivotalCategoryB C]

/-- In a pivotal fusion category the dimension of an object is at most its Frobenius–Perron
dimension. -/
theorem norm_scalarDim_le_FPdim (X : C) : ‖scalarDim ℂ X‖ ≤ FPdim X := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian ℂ C
  have := Fintype.ofFinite (SimpleClass C)
  have hunit : Function.Bijective (algebraMap ℂ (End (𝟙_ C))) := IsFusion.unit_end
  have hpos : ∀ x : SimpleClass C, 0 < FPdim x.out := fun x =>
    zero_lt_one.trans_le (FrobeniusPerron.one_le_FPdim ℂ x.out (Simple.not_isZero x.out))
  obtain ⟨x₀, -, hx₀⟩ := Finset.exists_max_image Finset.univ
    (fun x : SimpleClass C => ‖scalarDim ℂ x.out‖ / FPdim x.out)
    ⟨SimpleClass.unit ℂ C, Finset.mem_univ _⟩
  obtain ⟨t, ht⟩ : ∃ t, t = ‖scalarDim ℂ x₀.out‖ / FPdim x₀.out := ⟨_, rfl⟩
  have hle : ∀ Y : C, ‖scalarDim ℂ Y‖ ≤ t * FPdim Y := fun Y => by
    rw [StringNet.scalarDim_eq_sum_finrank_mul ℂ Y, FrobeniusPerron.FPdim_eq_sum_finrank_mul ℂ Y,
      Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ => ?_)
    rw [norm_mul, Complex.norm_natCast, mul_left_comm t]
    exact mul_le_mul_of_nonneg_left
      ((div_le_iff₀ (hpos w)).1 ((hx₀ w (Finset.mem_univ w)).trans_eq ht.symm)) (Nat.cast_nonneg _)
  have ht0 : 0 < t := by
    have h1 := hle (𝟙_ C)
    rw [PivotalCategoryB.scalarDim_unit ℂ hunit, norm_one, FrobeniusPerron.FPdim_unit ℂ,
      mul_one] at h1
    exact zero_lt_one.trans_le h1
  have h := hle (X ⊗ x₀.out)
  have e : ‖scalarDim ℂ x₀.out‖ = t * FPdim x₀.out := by
    rw [ht, div_mul_cancel₀ _ (hpos x₀).ne']
  rw [PivotalCategoryB.scalarDim_tensor ℂ hunit, norm_mul, FrobeniusPerron.FPdim_tensor ℂ, e,
    mul_left_comm t] at h
  exact le_of_mul_le_mul_right h (mul_pos ht0 (hpos x₀))

variable [DaggerCategory C] [IsCStarFusion C]

/-- In a pivotal C*-fusion category the dimension of a simple object has the Frobenius–Perron
dimension as its absolute value. -/
theorem norm_scalarDim_eq_FPdim (X : C) [Simple X] : ‖scalarDim ℂ X‖ = FPdim X := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  have hunit : Function.Bijective (algebraMap ℂ (End (𝟙_ C))) := IsFusion.unit_end
  have h1 := squaredNorm_eq_FPdim_sq X
  have h2 : squaredNorm ℂ X = scalarDim ℂ (Xᘁ : C) * scalarDim ℂ X := by
    rw [squaredNorm_eq_squaredNormOf ℂ X (PivotalCategoryB.pivotalIso X), squaredNormOf_eq,
      PivotalCategoryB.scalarDim_rightDual ℂ hunit]
    congr 2
    · unfold quantumTraceB PivotalCategoryB.rightTrace
      rw [Category.id_comp]
    · unfold quantumTraceB PivotalCategoryB.dim PivotalCategoryB.leftTrace
      rw [rightAdjointMate_comp_evaluation, Category.comp_id]
  have h3 := norm_scalarDim_le_FPdim X
  have h4 := norm_scalarDim_le_FPdim (Xᘁ : C)
  have h5 : FPdim (Xᘁ : C) = FPdim X :=
    GrothendieckRing.perronEigenvalue_mk_eq_of_exactPairing_of_isFusion ℂ X (Xᘁ)
  have h6 : 0 < FPdim X :=
    zero_lt_one.trans_le (FrobeniusPerron.one_le_FPdim ℂ X (Simple.not_isZero X))
  have h7 := congrArg norm (h1.symm.trans h2)
  rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg h6.le, norm_mul] at h7
  rw [h5] at h4
  refine le_antisymm h3 (le_of_mul_le_mul_left ?_ h6)
  rw [← sq, h7]
  exact mul_le_mul_of_nonneg_right h4 (norm_nonneg _)

end TensorCat
