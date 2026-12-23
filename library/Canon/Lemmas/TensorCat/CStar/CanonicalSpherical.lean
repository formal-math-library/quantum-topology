import Canon.Lemmas.Checks.Pseudounitary.CanonicalSpherical
import Canon.Lemmas.StringNet.Weights
import Canon.Lemmas.TensorCat.CStar.PivotalDimension

/-!
# The canonical spherical structure of a unitary fusion category

A unitary fusion category, in the sense of C*-categories, is pseudounitary, so it has exactly one
spherical structure for which the dimensions of the simple objects are positive; they are then the
Frobenius–Perron dimensions.

* `TensorCat.isPseudounitary_of_isCStarFusion`: a unitary fusion category is pseudounitary.
* `TensorCat.existsUnique_isSpherical_dim_pos`: it has exactly one spherical structure with positive
  dimensions.
-/

universe v u

namespace TensorCat

open CategoryTheory hiding SimpleClass
open MonoidalCategory
open PivotalCategoryB (dim scalarDim)

variable (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C]

/-- A unitary fusion category is pseudounitary: its global dimension is its Frobenius–Perron
dimension. -/
theorem isPseudounitary_of_isCStarFusion [RightRigidCategory C] : IsPseudounitary C := by
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian ℂ C
  have := Fintype.ofFinite (SimpleClass C)
  refine ⟨inferInstance, ?_⟩
  rw [globalDim_eq_finsum, finsum_eq_sum_of_fintype, FPdimCat, finsum_eq_sum_of_fintype,
    Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun c _ => by rw [squaredNorm_eq_FPdim_sq, Complex.ofReal_pow]

/-- **The canonical spherical structure of a unitary fusion category**: there is exactly one
spherical structure for which every simple object has a positive dimension. -/
theorem existsUnique_isSpherical_dim_pos [RigidCategory C] :
    ∃! _ : PivotalCategoryB C, IsSpherical C ∧
      ∀ X : C, Simple X → ∃ r : ℝ, 0 < r ∧ dim X = (r : ℂ) • 𝟙 (𝟙_ C) := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian ℂ C
  have := Fintype.ofFinite (SimpleClass C)
  have hunit : Function.Bijective (algebraMap ℂ (End (𝟙_ C))) := IsFusion.unit_end
  have hpos : ∀ X : C, Simple X → 0 < FPdim X := fun X _ =>
    zero_lt_one.trans_le (FrobeniusPerron.one_le_FPdim ℂ X (Simple.not_isZero X))
  obtain ⟨P, ⟨h1, h2⟩, hP⟩ :=
    Checks.Pseudounitary.isPseudounitary_iff_existsUnique.1 (isPseudounitary_of_isCStarFusion C)
  refine ⟨P, ⟨h1, fun X hX => ⟨FPdim X, hpos X hX, ?_⟩⟩, fun Q ⟨h3, h4⟩ => hP Q ⟨h3, fun X => ?_⟩⟩
  · rw [← h2 X, StringNet.scalarDim_smul_id ℂ X]
  · rw [StringNet.scalarDim_eq_sum_finrank_mul ℂ X, FrobeniusPerron.FPdim_eq_sum_finrank_mul ℂ X,
      Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    obtain ⟨r, hr, h⟩ := h4 c.out inferInstance
    have hc := StringNet.eq_scalarDim_of_smul_id_eq_dim ℂ h.symm
    rw [Complex.ofReal_mul, Complex.ofReal_natCast, ← hc, ← norm_scalarDim_eq_FPdim c.out, ← hc,
      Complex.norm_real, Real.norm_of_nonneg hr.le]

end TensorCat
