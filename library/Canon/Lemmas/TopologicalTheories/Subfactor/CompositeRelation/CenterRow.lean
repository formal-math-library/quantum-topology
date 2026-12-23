/-
The class of the centre of a representation of the fusion rule of a pseudo-unitary category.
-/
import Canon.Lemmas.DrinfeldCenter.PivotalCategory
import Canon.Lemmas.TopologicalTheories.Subfactor.CompositeRelation.Codegree
import Canon.Lemmas.TopologicalTheories.Subfactor.CompositeRelation.Fusion
import Canon.Lemmas.SmallIndexSubfactors.NumberTheory.DNumber
import Canon.Lemmas.StringNet.Fusion
import Canon.Lemmas.TensorCat.CenterData
import Canon.Lemmas.TensorCat.GlobalDimCenter
import Canon.Lemmas.TensorCat.RankFiniteness.RankThreeFacts

/-!
# The dimension over the formal codegree of a pseudo-unitary spherical fusion category

Let `C` be a spherical fusion category over `ℂ` in which the squared norm of every simple object
is the square of its Frobenius–Perron dimension, and `ρ` a representation of its fusion rule with
scalar commutant and formal codegree `f`. Some simple object of the Drinfeld centre has
Frobenius–Perron dimension `FPdim C / f`, up to sign; so `FPdim C = ± f * ∑ v x * FPdim x` for a
family `v` of natural numbers that is central in the fusion ring (Ostrik).

## Main results

* `FarTopology.Subfactor.exists_central_mul_sq_eq`
-/

open CategoryTheory MonoidalCategory TensorCat
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

universe v u

namespace FarTopology.Subfactor

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [IsFusion ℂ C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] [Fintype (SimpleClass C)]

/-- **The central class of a representation.** In a spherical fusion category with
`squaredNorm a = FPdim a ^ 2` for simple `a`, a representation of the fusion rule with scalar
commutant and formal codegree `f` gives natural numbers `v`, central in the fusion ring, with
`f ^ 2 * (∑ v x * FPdim x) ^ 2 = (∑ FPdim x ^ 2) ^ 2`. -/
theorem exists_central_mul_sq_eq
    (hnorm : ∀ a : SimpleClass C, squaredNorm ℂ a.out = (FPdim a.out : ℂ) ^ 2)
    {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m] {ρ : SimpleClass C → Matrix m m ℂ}
    (hρ : ∀ x y, ρ x * ρ y = ∑ z, (fusionCoeff ℂ x.out y.out z.out : ℂ) • ρ z)
    (hρ1 : ρ (SimpleClass.unit ℂ C) = 1)
    (hirr : ∀ A : Matrix m m ℂ, (∀ a, ρ a * A = A * ρ a) → ∃ c : ℂ, A = c • 1)
    {f : ℂ} (hf : ∑ x, ρ x * ρ (SimpleClass.dual ℂ x) = ((Fintype.card m : ℂ) * f) • 1) :
    ∃ v : SimpleClass C → ℕ,
      (∀ y w : SimpleClass C, ∑ x : SimpleClass C, v x * fusionCoeff ℂ x.out y.out w.out =
        ∑ x : SimpleClass C, v x * fusionCoeff ℂ y.out x.out w.out) ∧
      f ^ 2 * (∑ x : SimpleClass C, (v x : ℂ) * (FPdim x.out : ℂ)) ^ 2 =
        (∑ x : SimpleClass C, (FPdim x.out : ℂ) ^ 2) ^ 2 := by
  classical
  have hC : IsFusion ℂ C := inferInstance
  have hdim : PivotalCategoryB.categoryDim ℂ (fun a : SimpleClass C => a.out) ≠ 0 :=
    PivotalCategoryB.categoryDim_out_ne_zero ℂ
  have hZ : IsFusion ℂ (DrinfeldCenter C) := DrinfeldCenter.isFusion_of_isFusion ℂ hC hdim
  have hmod := DrinfeldCenter.isModular_pivotalTwist ℂ hC hdim
  have hRZ : IsRibbon (pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality) :=
    hmod.1.2
  have hfinZ : Finite (SimpleClass (DrinfeldCenter C)) :=
    SimpleClass.finite_of_isFiniteAbelian ℂ _
  let _ : Fintype (SimpleClass (DrinfeldCenter C)) := Fintype.ofFinite _
  set θ := pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality
  set F := CenterInduction.forgetMult ℂ (C := C)
  -- categorical and Frobenius–Perron dimensions
  have hd : ∀ x : SimpleClass C,
      PivotalCategoryB.scalarDim ℂ x.out ^ 2 = (FPdim x.out : ℂ) ^ 2 := fun x => by
    rw [← squaredNorm_eq_scalarDim_sq, hnorm]
  have hdJ : ∀ z : SimpleClass (DrinfeldCenter C), ribbonScalarDim ℂ θ z.out =
      ∑ x : SimpleClass C, (F z x : ℂ) * PivotalCategoryB.scalarDim ℂ x.out := fun z => by
    rw [ribbonScalarDim_pivotalTwist, DrinfeldCenter.scalarDim_eq_forget,
      StringNet.scalarDim_eq_sum_finrank_mul]
    rfl
  let P : SimpleClass (DrinfeldCenter C) → ℝ := fun z => ∑ x, (F z x : ℝ) * FPdim x.out
  have htot : ∑ z : SimpleClass (DrinfeldCenter C), ribbonScalarDim ℂ θ z.out ^ 2 =
      ((∑ x : SimpleClass C, FPdim x.out ^ 2 : ℝ) : ℂ) ^ 2 := by
    have h := globalDim_drinfeldCenter_eq_sq ℂ C
    rw [globalDim_eq_finsum, globalDim_eq_finsum, finsum_eq_sum_of_fintype,
      finsum_eq_sum_of_fintype] at h
    rw [Complex.ofReal_sum]
    simp only [Complex.ofReal_pow, ← hnorm]
    rw [← h]
    exact Finset.sum_congr rfl fun z _ => by
      rw [squaredNorm_eq_scalarDim_sq, ribbonScalarDim_pivotalTwist]
  have hP : ∑ z, P z ^ 2 = (∑ x : SimpleClass C, FPdim x.out ^ 2) ^ 2 := by
    have h := SmallIndexSubfactors.FPdimCat_drinfeldCenter_eq_sq (C := C)
    simp only [FPdimCat, finsum_eq_sum_of_fintype] at h
    rw [← h]
    exact Finset.sum_congr rfl fun z _ => by
      rw [SmallIndexSubfactors.FPdim_out_eq_sum_forgetMult]
  -- the dimensions of the centre are the Frobenius–Perron dimensions up to sign
  have hsq : ∀ z, ribbonScalarDim ℂ θ z.out ^ 2 = ((P z ^ 2 : ℝ) : ℂ) := by
    have hreal : ∀ x : SimpleClass C, ∃ r : ℝ,
        PivotalCategoryB.scalarDim ℂ x.out = r ∧ |r| = FPdim x.out := fun x => by
      have h0 : 0 ≤ FPdim x.out := zero_le_one.trans
        (FrobeniusPerron.one_le_FPdim ℂ x.out (Simple.not_isZero _))
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 (hd x) with h | h
      · exact ⟨_, h, abs_of_nonneg h0⟩
      · exact ⟨-FPdim x.out, by rw [h, Complex.ofReal_neg], by rw [abs_neg, abs_of_nonneg h0]⟩
    choose r hr hr' using hreal
    let R : SimpleClass (DrinfeldCenter C) → ℝ := fun z => ∑ x, (F z x : ℝ) * r x
    have hR : ∀ z, ribbonScalarDim ℂ θ z.out = R z := fun z => by
      rw [hdJ, Complex.ofReal_sum]
      simp [hr]
    have hle : ∀ z ∈ Finset.univ, R z ^ 2 ≤ P z ^ 2 := fun z _ => by
      refine sq_le_sq' ?_ ?_
      · simp only [R, P, ← Finset.sum_neg_distrib, ← mul_neg]
        exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
          (by rw [← hr' x]; exact neg_abs_le (r x)) (Nat.cast_nonneg _)
      · exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
          (by rw [← hr' x]; exact le_abs_self (r x)) (Nat.cast_nonneg _)
    have heq : ∑ z, R z ^ 2 = ∑ z, P z ^ 2 := by
      apply Complex.ofReal_injective
      rw [hP, Complex.ofReal_pow, ← htot, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun z _ => by rw [hR, Complex.ofReal_pow]
    intro z
    rw [hR, ← Complex.ofReal_pow, (Finset.sum_eq_sum_iff_of_le hle).1 heq z (Finset.mem_univ z)]
  obtain ⟨j, hj⟩ := exists_sq_mul_sq_eq_sum_sq
    (N := fun x y z : SimpleClass C => fusionCoeff ℂ x.out y.out z.out)
    (M := fun x y z : SimpleClass (DrinfeldCenter C) => fusionCoeff ℂ x.out y.out z.out)
    (S := sMatrix ℂ θ) (dJ := fun z => ribbonScalarDim ℂ θ z.out) (Fm := F)
    (oneJ := SimpleClass.unit ℂ (DrinfeldCenter C)) (dualJ := SimpleClass.dual ℂ)
    (SimpleClass.dual_involutive ℂ) (fusionCoeff_frobenius_right ℂ)
    (fusionCoeff_frobenius_left ℂ) hρ hρ1 hirr hf (hmod.isUnit_det_sMatrix ℂ)
    (SimpleClass.dual_involutive ℂ) (SimpleClass.fusionCoeff_dual_unit ℂ)
    (SimpleClass.fusionCoeff_dual_frobenius ℂ)
    (fun x y z => fusionCoeff_comm ℂ x.out y.out z.out) (sMatrix_mul_sMatrix ℂ θ hRZ.1)
    (sMatrix_symm ℂ θ) (sMatrix_unit_right ℂ θ) (hRZ.sMatrix_dual_dual ℂ)
    (fun z => ribbonScalarDim_ne_zero ℂ θ z.out) (hRZ.ribbonScalarDim_dual_out ℂ)
    (ribbonScalarDim_unit_out ℂ θ hRZ.1)
    (by simp [F, CenterInduction.forgetMult_unit])
    (fun x hx => by simp [F, CenterInduction.forgetMult_unit, hx])
    (CenterInduction.forgetMult_dual ℂ) (CenterInduction.sum_fusionCoeff_mul_forgetMult ℂ)
    (CenterInduction.sum_forgetMult_mul_forgetMult' ℂ)
    (sum_forgetMult_mul_fusionCoeff_comm ℂ)
  refine ⟨F j, sum_forgetMult_mul_fusionCoeff_comm ℂ j, ?_⟩
  rw [hsq, htot] at hj
  simpa [P] using hj

end FarTopology.Subfactor
