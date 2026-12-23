import Canon.Lemmas.SphericalCover.Fusion
import Canon.Lemmas.TensorCat.RankBound
import Canon.Lemmas.TensorCat.SemisimpleExact

/-!
# Frobenius–Perron dimensions are cyclotomic

In a fusion category over `ℂ` the Frobenius–Perron dimension of every object lies in the maximal
cyclotomic subfield (Etingof, Nikshych and Ostrik, Theorem 8.51). The dimension of an object of a
modular category is a character of the fusion rules, so a quotient of entries of the S-matrix; an
object of a spherical fusion category is a combination of the objects under those of the Drinfeld
centre; and every simple object of a fusion category lies under one of its spherical cover.

## Main results

* `SmallIndexSubfactors.exists_eq_div_of_character`: a character of fusion rules that are
  diagonalised by an invertible matrix is a row of quotients of that matrix.
* `SmallIndexSubfactors.FPdim_mem_maxCyclotomic`: the dimensions are cyclotomic.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

universe v u

namespace SmallIndexSubfactors

open TensorCat

/-- **Characters of diagonalised fusion rules.** If the rows of an invertible matrix `S` divided
by non-zero numbers `d` satisfy the fusion rules `N`, every non-zero solution `χ` of the fusion
rules is one of these rows. -/
theorem exists_eq_div_of_character {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
    {S : Matrix ι ι K} {d χ : ι → K} {N : ι → ι → ι → K} (hdet : IsUnit S.det)
    (hd : ∀ x, d x ≠ 0) (hS : ∀ x y z, S x y * S x z = d x * ∑ w, N y z w * S x w)
    (hχ : ∀ y z, χ y * χ z = ∑ w, N y z w * χ w) (hχ0 : χ ≠ 0) :
    ∃ x, ∀ a, χ a = S x a / d x := by
  set c : ι → K := Matrix.vecMul χ S⁻¹
  have hc : ∀ a, χ a = ∑ x, c x * S x a := fun a => by
    have h1 : Matrix.vecMul c S = χ := by
      rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hdet, Matrix.vecMul_one]
    exact (congrFun h1 a).symm
  have key : ∀ y x, (c x / d x) * S x y = χ y * c x := fun y => by
    refine congrFun (Matrix.vecMul_injective_of_isUnit ((S.isUnit_iff_isUnit_det).2 hdet) ?_)
    funext z
    change ∑ x, c x / d x * S x y * S x z = ∑ x, χ y * c x * S x z
    calc ∑ x, c x / d x * S x y * S x z = ∑ x, ∑ w, N y z w * (c x * S x w) :=
          Finset.sum_congr rfl fun x _ => by
            rw [mul_assoc, hS, ← mul_assoc, div_mul_cancel₀ _ (hd x), Finset.mul_sum]
            exact Finset.sum_congr rfl fun w _ => by ring
      _ = ∑ w, N y z w * χ w := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun w _ => by rw [hc w, Finset.mul_sum]
      _ = ∑ x, χ y * c x * S x z := by
          rw [← hχ, hc z, Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ => (mul_assoc _ _ _).symm
  obtain ⟨x, hx⟩ : ∃ x, c x ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hχ0 (funext fun a => by simp [hc a, hcon])
  refine ⟨x, fun a => mul_right_cancel₀ hx ?_⟩
  rw [← key a x]
  ring

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]

/-- In a modular category the Frobenius–Perron dimensions of the simple objects are
cyclotomic. -/
theorem FPdim_out_mem_maxCyclotomic_of_isModular [BraidedCategory C] [RightRigidCategory C]
    {θ : 𝟭 C ≅ 𝟭 C} (h : IsModular ℂ θ) (a : SimpleClass C) :
    (FPdim a.out : ℂ) ∈ maxCyclotomic ℂ := by
  classical
  have : IsFusion ℂ C := h.1.1
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian ℂ C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have hdet : IsUnit (sMatrix ℂ θ).det :=
    isUnit_iff_ne_zero.mpr (Matrix.nondegenerate_iff_det_ne_zero.mp h.2.2)
  have hmul : ∀ y z : SimpleClass C, (FPdim y.out : ℂ) * (FPdim z.out : ℂ) =
      ∑ w : SimpleClass C, (fusionCoeff ℂ y.out z.out w.out : ℂ) * (FPdim w.out : ℂ) :=
    fun y z => by
    rw [← Complex.ofReal_mul, FrobeniusPerron.FPdim_out_mul_out ℂ y z, Complex.ofReal_sum]
    simp
  obtain ⟨x, hx⟩ := exists_eq_div_of_character (χ := fun a : SimpleClass C => (FPdim a.out : ℂ))
    (N := fun y z w : SimpleClass C => (fusionCoeff ℂ y.out z.out w.out : ℂ)) hdet
    (fun x => ribbonScalarDim_ne_zero ℂ θ x.out) (sMatrix_mul_sMatrix ℂ θ h.1.2.1)
    hmul
    (fun h0 => by
      have h1 : (FPdim a.out : ℂ) = 0 := congrFun h0 a
      have h2 := FrobeniusPerron.one_le_FPdim ℂ a.out (Simple.not_isZero _)
      rw [Complex.ofReal_eq_zero.1 h1] at h2
      linarith)
  rw [hx a]
  exact div_mem (h.sMatrix_mem_maxCyclotomic ℂ x a) (h.ribbonScalarDim_mem_maxCyclotomic ℂ x)

section Spherical

variable [MonoidalPreadditive C] [MonoidalLinear ℂ C] [IsFusion ℂ C]

/-- The dimension of a class of the Drinfeld centre is that of the object under it. -/
theorem FPdim_out_eq_sum_forgetMult [IsFusion ℂ (DrinfeldCenter C)] [Fintype (SimpleClass C)]
    (z : SimpleClass (DrinfeldCenter C)) :
    FPdim z.out = ∑ x : SimpleClass C, (CenterInduction.forgetMult ℂ z x : ℝ) * FPdim x.out := by
  let _ := IsLocallyFinite.toAbelian ℂ C
  have := preservesFiniteLimits_of_isSemisimple ℂ (DrinfeldCenter.forget C)
  have := preservesFiniteColimits_of_isSemisimple ℂ (DrinfeldCenter.forget C)
  rw [← FrobeniusPerron.FPdim_map_obj ℂ ℂ (DrinfeldCenter.forget C) z.out,
    FrobeniusPerron.FPdim_eq_sum_finrank_mul ℂ]
  rfl

/-- The object under a class of the Drinfeld centre counts each class with its multiplicity:
`∑ z, [z : y] FPdim z = FPdim C * FPdim y`. -/
theorem sum_forgetMult_mul_FPdim [IsFusion ℂ (DrinfeldCenter C)]
    [Fintype (SimpleClass (DrinfeldCenter C))] [Fintype (SimpleClass C)] (y : SimpleClass C) :
    ∑ z, (CenterInduction.forgetMult ℂ z y : ℝ) * FPdim z.out =
      (∑ t : SimpleClass C, FPdim t.out ^ 2) * FPdim y.out := by
  classical
  have hG := fun z => FPdim_out_eq_sum_forgetMult (C := C) z
  have hmul := FrobeniusPerron.FPdim_out_mul_out ℂ (C := C)
  calc ∑ z, (CenterInduction.forgetMult ℂ z y : ℝ) * FPdim z.out
      = ∑ x,
          ((∑ z, CenterInduction.forgetMult ℂ z y * CenterInduction.forgetMult ℂ z x : ℕ) : ℝ) *
            FPdim x.out := by
        simp_rw [hG, Finset.mul_sum, Nat.cast_sum, Finset.sum_mul, Nat.cast_mul, mul_assoc]
        exact Finset.sum_comm
    _ = ∑ t : SimpleClass C, ∑ u : SimpleClass C,
          (fusionCoeff ℂ (SimpleClass.dual ℂ t).out y.out u.out : ℝ) *
            (FPdim u.out * FPdim t.out) := by
        simp_rw [CenterInduction.sum_forgetMult_mul_forgetMult' ℂ y, Nat.cast_sum,
          Finset.sum_mul, Nat.cast_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [hmul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => mul_assoc _ _ _
    _ = (∑ t : SimpleClass C, FPdim t.out ^ 2) * FPdim y.out := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun t _ => ?_
        simp_rw [← mul_assoc, ← Finset.sum_mul]
        rw [← hmul, FrobeniusPerron.FPdim_dual_out]
        ring

/-- If the dimensions of the classes of the Drinfeld centre are cyclotomic, so are those of the
classes of `C`: the dimension of `y` times that of `C` is a combination of the former. -/
theorem FPdim_out_mem_maxCyclotomic_of_center [IsFusion ℂ (DrinfeldCenter C)]
    (hZ : ∀ z : SimpleClass (DrinfeldCenter C), (FPdim z.out : ℂ) ∈ maxCyclotomic ℂ)
    (y : SimpleClass C) : (FPdim y.out : ℂ) ∈ maxCyclotomic ℂ := by
  classical
  have hfinC : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian ℂ _
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have hfinZ : Finite (SimpleClass (DrinfeldCenter C)) :=
    SimpleClass.finite_of_isFiniteAbelian ℂ _
  let _ : Fintype (SimpleClass (DrinfeldCenter C)) := Fintype.ofFinite _
  have hsum : ∀ y : SimpleClass C,
      ((∑ t : SimpleClass C, FPdim t.out ^ 2 : ℝ) : ℂ) * (FPdim y.out : ℂ) ∈ maxCyclotomic ℂ := by
    intro y
    rw [← Complex.ofReal_mul, ← sum_forgetMult_mul_FPdim, Complex.ofReal_sum]
    refine sum_mem fun z _ => ?_
    rw [Complex.ofReal_mul, Complex.ofReal_natCast]
    exact mul_mem (natCast_mem _ _) (hZ z)
  obtain ⟨e⟩ := SimpleClass.nonempty_unit_out_iso ℂ (C := C)
  have hone : FPdim (SimpleClass.unit ℂ C).out = 1 := by
    rw [FrobeniusPerron.FPdim_eq_of_iso e, FrobeniusPerron.FPdim_unit ℂ]
  have hD := hsum (SimpleClass.unit ℂ C)
  rw [hone, Complex.ofReal_one, mul_one] at hD
  have hD0 : ((∑ t : SimpleClass C, FPdim t.out ^ 2 : ℝ) : ℂ) ≠ 0 := by
    refine Complex.ofReal_ne_zero.2 (ne_of_gt (Finset.sum_pos (fun t _ => ?_) ?_))
    · have := FrobeniusPerron.one_le_FPdim ℂ t.out (Simple.not_isZero _)
      positivity
    · exact ⟨SimpleClass.unit ℂ C, Finset.mem_univ _⟩
  have h := mul_mem (inv_mem hD) (hsum y)
  rwa [← mul_assoc, inv_mul_cancel₀ hD0, one_mul] at h

/-- In a spherical fusion category the Frobenius–Perron dimensions of the simple objects are
cyclotomic. -/
theorem FPdim_out_mem_maxCyclotomic_of_isSpherical [RigidCategory C] [PivotalCategoryB C]
    [IsSpherical C] (y : SimpleClass C) : (FPdim y.out : ℂ) ∈ maxCyclotomic ℂ := by
  have hC : IsFusion ℂ C := inferInstance
  have hdim : PivotalCategoryB.categoryDim ℂ (fun a : SimpleClass C => a.out) ≠ 0 :=
    PivotalCategoryB.categoryDim_out_ne_zero ℂ
  have := DrinfeldCenter.isFusion_of_isFusion ℂ hC hdim
  exact FPdim_out_mem_maxCyclotomic_of_center
    (fun z => FPdim_out_mem_maxCyclotomic_of_isModular
      (DrinfeldCenter.isModular_pivotalTwist ℂ hC hdim) z) y

end Spherical

/-- **Frobenius–Perron dimensions are cyclotomic.** In a fusion category over `ℂ` the dimension
of every object lies in the maximal cyclotomic subfield. -/
theorem FPdim_mem_maxCyclotomic [IsFusion ℂ C] (X : C) :
    (FPdim X : ℂ) ∈ maxCyclotomic ℂ := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  let _ := IsMultitensor.rigidCategory ℂ C
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian ℂ _
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
  have hP : IsFusion ℂ (SphericalCover C) := SphericalCover.isFusion ℂ h2
  have := preservesFiniteLimits_of_isSemisimple_of_isLocallyFinite ℂ (SphericalCover.forget C)
  have := preservesFiniteColimits_of_isSemisimple_of_isLocallyFinite ℂ (SphericalCover.forget C)
  obtain ⟨q, d, hN, hsimple, -⟩ := SphericalCover.exists_simple_signObj ℂ h2 (C := C)
  have hcls : ∀ a : SimpleClass C, (FPdim a.out : ℂ) ∈ maxCyclotomic ℂ := by
    intro a
    have := hsimple (a, true)
    obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso (SphericalCover.signObj hN (a, true))
    have h1 := FPdim_out_mem_maxCyclotomic_of_isSpherical
      (SimpleClass.mk (SphericalCover.signObj hN (a, true)))
    rw [FrobeniusPerron.FPdim_eq_of_iso e,
      ← FrobeniusPerron.FPdim_map_obj ℂ ℂ (SphericalCover.forget C)] at h1
    exact h1
  rw [FrobeniusPerron.FPdim_eq_sum_finrank_mul ℂ X, Complex.ofReal_sum]
  refine sum_mem fun a _ => ?_
  rw [Complex.ofReal_mul, Complex.ofReal_natCast]
  exact mul_mem (natCast_mem _ _) (hcls a)

end SmallIndexSubfactors
