/-
Dimensions in a unitary fusion category and its Drinfeld centre, for the entropy of string nets.
-/
import Canon.Lemmas.DrinfeldCenter.FusionPivotal
import Canon.Lemmas.StringNet.BoundaryCount
import Canon.Lemmas.StringNet.SplitEdgeHermitian
import Canon.Lemmas.StringNet.UnitaryTensor
import Canon.TensorCat.SphericalFusion

/-!
# The quantum dimensions behind the entanglement entropy of string nets

In a unitary fusion category with the spherical structure of its dagger every object has a real
dimension, so the dimensions in the Drinfeld centre are real as well and the square root of the
sum of their squares is the sum `D` of the squares in the category. The entropy of the boundary
labellings is written as `α n - log D` with `α = -∑ d² / D log (d / D)`.

## Main results

* `StringNet.exists_orthonormal_vertexBases`: orthonormal bases of the vertex spaces.
* `StringNet.exists_centerDim_sqrt_sum_sq`: the total dimension of the centre.
* `StringNet.sum_finrank_mul_negMulLog_eq_slope`: the entropy of the boundary labellings.
-/

universe v u

open CategoryTheory MonoidalCategory Autonomous TensorCat DaggerCategory
open scoped ComplexOrder

namespace StringNet

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [PivotalCategoryB C]
  [IsSpherical C] [DaggerCategory C] [IsFusion ℂ C] [IsCStarFusion C]

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [IsSpherical C]
  [PivotalCategoryB C] in
/-- The vertex spaces have orthonormal bases. -/
theorem exists_orthonormal_vertexBases :
    ∃ B : ∀ W : C, Fin (Module.finrank ℂ (𝟙_ C ⟶ W)) → (𝟙_ C ⟶ W),
      ∀ W i j, B W i ≫ dagger (B W j) = if i = j then 𝟙 (𝟙_ C) else 0 := by
  have := IsFusion.simple_unit ℂ C
  exact ⟨fun W => (exists_orthonormal_hom (𝟙_ C) W).choose,
    fun W i j => (exists_orthonormal_hom (𝟙_ C) W).choose_spec.1 i j⟩

variable (hU : ∀ X : C, dagger (η_ X (Xᘁ : C)) = pivotalEvaluation X)

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
include hU in
/-- The dimension of an object is real. -/
theorem ofReal_re_scalarDim (X : C) :
    (((PivotalCategoryB.scalarDim ℂ X).re : ℝ) : ℂ) = PivotalCategoryB.scalarDim ℂ X := by
  have := IsFusion.simple_unit ℂ C
  have h : 0 ≤ PivotalCategoryB.scalarDim ℂ X := by
    rw [scalarDim_eq_daggerInner hU]
    exact daggerInner_self_nonneg _
  exact Complex.ext rfl (Complex.nonneg_iff.1 h).2

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
include hU in
/-- The real dimensions of the simple objects are their dimensions. -/
theorem re_scalarDim_smul_id (a : SimpleClass C) :
    (((PivotalCategoryB.scalarDim ℂ a.out).re : ℝ) : ℂ) • 𝟙 (𝟙_ C) =
      PivotalCategoryB.dim a.out := by
  rw [ofReal_re_scalarDim hU, scalarDim_smul_id]

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
include hU in
/-- The sum of the squares of the dimensions is positive. -/
theorem sum_sq_re_scalarDim_pos [Fintype (SimpleClass C)] :
    0 < ∑ a : SimpleClass C, (PivotalCategoryB.scalarDim ℂ a.out).re ^ 2 := by
  have := IsFusion.simple_unit ℂ C
  exact Finset.sum_pos (fun a _ => pow_pos (scalarDim_re_pos hU a) 2)
    ⟨SimpleClass.mk (𝟙_ C), Finset.mem_univ _⟩

omit [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [DaggerCategory C] [IsFusion ℂ C]
  [IsCStarFusion C] in
/-- The Drinfeld centre has inherited additive and linear structures. -/
theorem exists_center_isInherited :
    ∃ (_ : Preadditive (DrinfeldCenter C)) (_ : Linear ℂ (DrinfeldCenter C)),
      DrinfeldCenter.IsInherited ℂ C :=
  ⟨DrinfeldCenter.instPreadditive, DrinfeldCenter.instLinear ℂ, DrinfeldCenter.isInherited ℂ C⟩

include hU in
/-- **The total dimension of the centre.** The simple objects of the Drinfeld centre have real
dimensions whose squares sum to the square of the sum of the squares of the dimensions of the
category. -/
theorem exists_centerDim_sqrt_sum_sq [Preadditive (DrinfeldCenter C)]
    [Linear ℂ (DrinfeldCenter C)] (h : DrinfeldCenter.IsInherited ℂ C) :
    ∃ dZ : SimpleClass (DrinfeldCenter C) → ℝ,
      (∀ a, (dZ a : ℂ) • 𝟙 (𝟙_ (DrinfeldCenter C)) = PivotalCategoryB.dim a.out) ∧
        Real.sqrt (∑ᶠ a, dZ a ^ 2) =
          ∑ᶠ k : SimpleClass C, (PivotalCategoryB.scalarDim ℂ k.out).re ^ 2 := by
  rename_i P L
  obtain rfl : P = DrinfeldCenter.instPreadditive := h.preadditive_eq
  obtain rfl : L = DrinfeldCenter.instLinear ℂ := h.linear_eq
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian ℂ C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have hcat : PivotalCategoryB.categoryDim ℂ (fun a : SimpleClass C => a.out) =
      ((∑ a : SimpleClass C, (PivotalCategoryB.scalarDim ℂ a.out).re ^ 2 : ℝ) : ℂ) := by
    rw [PivotalCategoryB.categoryDim, finsum_eq_sum_of_fintype, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [Complex.ofReal_pow, ofReal_re_scalarDim hU]
  have hpos := sum_sq_re_scalarDim_pos hU
  have hdim : PivotalCategoryB.categoryDim ℂ (fun a : SimpleClass C => a.out) ≠ 0 := by
    rw [hcat]
    exact Complex.ofReal_ne_zero.2 hpos.ne'
  have hZ : IsFusion ℂ (DrinfeldCenter C) := DrinfeldCenter.isFusion_of_isFusion ℂ inferInstance hdim
  have : Finite (SimpleClass (DrinfeldCenter C)) :=
    DrinfeldCenter.finite_simpleClass ℂ inferInstance hdim
  let _ : Fintype (SimpleClass (DrinfeldCenter C)) := Fintype.ofFinite _
  have hreal : ∀ a : SimpleClass (DrinfeldCenter C),
      (((PivotalCategoryB.scalarDim ℂ a.out).re : ℝ) : ℂ) =
        PivotalCategoryB.scalarDim ℂ a.out := fun a => by
    rw [DrinfeldCenter.scalarDim_eq_forget, ofReal_re_scalarDim hU]
  refine ⟨fun a => (PivotalCategoryB.scalarDim ℂ a.out).re, fun a => by
    rw [hreal, scalarDim_smul_id], ?_⟩
  have hsq := DrinfeldCenter.categoryDim_eq_sq ℂ (C := C) inferInstance hdim
  rw [hcat, PivotalCategoryB.categoryDim, finsum_eq_sum_of_fintype,
    ← Finset.sum_congr rfl fun a _ => congrArg (· ^ 2) (hreal a)] at hsq
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  rw [show (∑ a : SimpleClass (DrinfeldCenter C), (PivotalCategoryB.scalarDim ℂ a.out).re ^ 2) =
      (∑ a : SimpleClass C, (PivotalCategoryB.scalarDim ℂ a.out).re ^ 2) ^ 2 by exact_mod_cast hsq]
  exact Real.sqrt_sq hpos.le

open Real in
include hU in
/-- **The entropy of the boundary labellings**, as `α n - log D`. -/
theorem sum_finrank_mul_negMulLog_eq_slope [Fintype (SimpleClass C)] {n : ℕ} (hn : 2 ≤ n) :
    ∑ q : Fin n → SimpleClass C,
        (Module.finrank ℂ (𝟙_ C ⟶ listObj (fun j => (q j).out) (List.finRange n)) : ℝ) *
          negMulLog ((∏ j, (PivotalCategoryB.scalarDim ℂ (q j).out).re) /
            (∑ a : SimpleClass C, (PivotalCategoryB.scalarDim ℂ a.out).re ^ 2) ^ (n - 1)) =
      (-∑ᶠ k : SimpleClass C, (PivotalCategoryB.scalarDim ℂ k.out).re ^ 2 /
          (∑ᶠ j : SimpleClass C, (PivotalCategoryB.scalarDim ℂ j.out).re ^ 2) *
          log ((PivotalCategoryB.scalarDim ℂ k.out).re /
            ∑ᶠ j : SimpleClass C, (PivotalCategoryB.scalarDim ℂ j.out).re ^ 2)) * n -
        log (∑ᶠ k : SimpleClass C, (PivotalCategoryB.scalarDim ℂ k.out).re ^ 2) := by
  simp only [finsum_eq_sum_of_fintype]
  set r := fun a : SimpleClass C => (PivotalCategoryB.scalarDim ℂ a.out).re
  have hr : ∀ a, 0 < r a := scalarDim_re_pos hU
  have hD := sum_sq_re_scalarDim_pos hU
  have h := sum_finrank_unit_hom_mul_negMulLog r hr
    (fun a => (ofReal_re_scalarDim hU a.out).symm) hn fun _ => true
  refine h.trans ?_
  have h1 : ∑ k, r k ^ 2 / (∑ j, r j ^ 2) * log (r k / ∑ j, r j ^ 2) =
      ∑ k, r k ^ 2 / (∑ j, r j ^ 2) * log (r k) - log (∑ j, r j ^ 2) := by
    rw [Finset.sum_congr rfl fun k _ => show r k ^ 2 / (∑ j, r j ^ 2) * log (r k / ∑ j, r j ^ 2) =
        r k ^ 2 / (∑ j, r j ^ 2) * log (r k) -
          r k ^ 2 / (∑ j, r j ^ 2) * log (∑ j, r j ^ 2) by
      rw [log_div (hr k).ne' hD.ne', mul_sub], Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.sum_div, div_self hD.ne', one_mul]
  rw [h1]
  ring

end StringNet
