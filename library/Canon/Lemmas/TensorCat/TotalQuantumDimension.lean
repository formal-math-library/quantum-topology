import Canon.Lemmas.StandardForms.GlobalDimension.SquaredNorm
import Canon.Lemmas.TensorCat.GlobalDimRibbon
import Canon.TensorCat.TotalQuantumDimension

/-!
# The dimension of a pre-modular category over the complex numbers

The squares of the dimensions of the simple objects are positive real numbers, and the one of the
unit is `1`.  So their sum is a real number that is at least `1`, and the total quantum dimension is
its square root.

* `TensorCat.IsPremodular.exists_ribbonScalarDim_sq_eq`: the squares of the dimensions.
* `TensorCat.IsPremodular.totalQuantumDimension_sq`: the square of the total quantum dimension.
* `TensorCat.IsPremodular.one_le_totalQuantumDimension`: the bound.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace TensorCat.IsPremodular

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- The square of the dimension of a simple object is a positive real number. -/
theorem exists_ribbonScalarDim_sq_eq (h : IsPremodular ℂ θ) (X : C) [Simple X] :
    ∃ r : ℝ, 0 < r ∧ ribbonScalarDim ℂ θ X ^ 2 = r := by
  have := h.1
  rw [← h.2.squaredNorm_eq ℂ X]
  refine StandardForms.GlobalDimension.isTotallyPositiveB_squaredNorm ℂ X _ ?_
  exact minpoly.aeval ℚ _

/-- The dimension of a pre-modular category is a real number that is at least `1`. -/
theorem exists_premodularDim_eq (h : IsPremodular ℂ θ) :
    ∃ r : ℝ, 1 ≤ r ∧ premodularDim ℂ θ = r := by
  have := h.1
  have := SimpleClass.finite_of_isFiniteAbelian ℂ C
  have := Fintype.ofFinite (SimpleClass C)
  choose r hr hd using fun a : SimpleClass C => h.exists_ribbonScalarDim_sq_eq a.out
  refine ⟨∑ a, r a, ?_, ?_⟩
  · have h1 : r (SimpleClass.unit ℂ C) = 1 := by
      have := hd (SimpleClass.unit ℂ C)
      rw [ribbonScalarDim_unit_out ℂ θ h.2.1, one_pow] at this
      exact_mod_cast this.symm
    rw [← h1]
    exact Finset.single_le_sum (fun a _ => (hr a).le) (Finset.mem_univ _)
  · rw [h.premodularDim_eq_sum ℂ, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun a _ => hd a

/-- **The square of the total quantum dimension** of a pre-modular category is the sum of the
squares of the dimensions of the simple objects. -/
theorem totalQuantumDimension_sq (h : IsPremodular ℂ θ) :
    (totalQuantumDimension θ : ℂ) ^ 2 = ∑ᶠ a : SimpleClass C, ribbonScalarDim ℂ θ a.out ^ 2 := by
  obtain ⟨r, hr, hd⟩ := h.exists_premodularDim_eq
  have h1 : premodularDim ℂ θ = ∑ᶠ a : SimpleClass C, ribbonScalarDim ℂ θ a.out ^ 2 := if_pos h
  rw [← h1, totalQuantumDimension, hd, Complex.ofReal_re, ← Complex.ofReal_pow,
    Real.sq_sqrt (zero_le_one.trans hr)]

/-- The total quantum dimension of a pre-modular category is at least `1`. -/
theorem one_le_totalQuantumDimension (h : IsPremodular ℂ θ) : 1 ≤ totalQuantumDimension θ := by
  obtain ⟨r, hr, hd⟩ := h.exists_premodularDim_eq
  rwa [totalQuantumDimension, hd, Complex.ofReal_re, Real.one_le_sqrt]

end TensorCat.IsPremodular
