/-
Half the dimension is an invariant of Witt equivalence over super vector spaces.
-/
import Canon.Lemmas.DrinfeldCenter.FPdimCatSq
import Canon.Lemmas.Grothendieck.BasedRing
import Canon.Lemmas.PerronFrobenius.FusionRing
import Canon.Lemmas.TensorCat.FPdimCatEquivalence
import Canon.Lemmas.TensorCat.FPdimCatLowerBound
import Canon.Lemmas.TensorCat.HaagerupMorita
import Canon.Lemmas.TensorCat.WittGroup.DeligneFPdim
import Canon.Lemmas.TensorCat.WittGroup.FermionHalf
import Canon.Lemmas.TensorCat.WittDimension
import Canon.Lemmas.TensorCat.WittGroup.SuperPairs
import Canon.Lemmas.TensorCat.WittGroup.SuperProduct
import Canon.NumberTheory.TotallyPositive
import Canon.TensorCat.SuperWitt

/-!
# Half the dimension and Witt equivalence over super vector spaces

* `TensorCat.isTotallyPositiveB_FPdimCat`: the Frobenius–Perron dimension of a fusion category is
  totally positive.
* `TensorCat.IsSuperWittEquivalent.IsRelativeCenter.exists_two_mul_FPdimCat_eq_sq`: twice the
  dimension of a relative centre is the square of a totally positive number.
* `TensorCat.mk_halfDimUnit_eq_of_isSuperWittEquivalent`: half the dimensions of categories that
  are Witt equivalent over `sVec` agree modulo squares of totally positive numbers.
-/

universe v u u₁

namespace TensorCat

open CategoryTheory MonoidalCategory

variable (k : Type v) [Field k] [IsAlgClosed k]

section TotallyPositive

variable (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [IsFusion k C]

open GrothendieckRing ZPlusRingB Polynomial in
/-- The Frobenius–Perron dimension of a fusion category is totally positive. -/
theorem isTotallyPositiveB_FPdimCat : IsTotallyPositiveB (FPdimCat k C) := by
  obtain ⟨b, hb', hb, -, -⟩ := exists_basis_isTransitiveZPlusRing k (C := C)
  have hF : IsFusionRing b := isFusionRing_of_range_eq k b hb
  rw [FPdimCat_eq_FPdimRing k b hb' hb]
  intro z hz
  set d : ℝ := ZPlusRingB.FPdimRing b with hd
  have hi : _root_.IsIntegral ℤ (d - 1) :=
    (FusionRing.isIntegral_FPdimRing hF).sub isIntegral_one
  have h1 : aeval (z - 1) (minpoly ℚ (d - 1)) = 0 := by
    rw [show d - 1 = d - algebraMap ℚ ℝ 1 by rw [map_one],
      minpoly.sub_algebraMap, aeval_comp]
    simpa using hz
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hi, aeval_map_algebraMap] at h1
  obtain ⟨r, hr, hrz⟩ := FusionRing.exists_nonneg_of_aeval_minpoly_FPdimRing_sub_one hF h1
  exact ⟨r + 1, by linarith, by push_cast; linear_combination hrz⟩

end TotallyPositive

section RelativeCenter

variable [CharZero k]

/-- Twice the dimension of a relative centre is the square of a totally positive number, the
dimension of the fusion category over `sVec`. -/
theorem IsSuperWittEquivalent.IsRelativeCenter.exists_two_mul_FPdimCat_eq_sq
    {Z : Type u} [Category.{v} Z] [Preadditive Z] [Linear k Z] [MonoidalCategory Z]
    [BraidedCategory Z] [IsFusion k Z] {f : (SuperVec k).1 ⥤ Z} [f.Braided]
    (h : IsSuperWittEquivalent.IsRelativeCenter k f) :
    ∃ a : ℝ, IsTotallyPositiveB a ∧ 2 * FPdimCat k Z = a ^ 2 := by
  obtain ⟨A, _, _, _, _, _, _, s, _, F, hFb, hA, hsa, _, -, -, ⟨hT, hF⟩, -, -⟩ := h
  refine ⟨FPdimCat k A, isTotallyPositiveB_FPdimCat k A, ?_⟩
  let _ : RigidCategory A := IsMultitensor.rigidCategory k A
  have hZA : IsFusion k (DrinfeldCenter A) := DrinfeldCenter.isFusion_of_isFusion_of_charZero k
  have hM := DrinfeldCenter.hasTrivialMugerCenter_of_isFusion (C := A) k inferInstance
  let _ : RigidCategory (DrinfeldCenter A) := IsMultitensor.rigidCategory k (DrinfeldCenter A)
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := DrinfeldCenter A)
  have h1 : 𝟙 (𝟙_ (DrinfeldCenter A)) ≠ 0 := by
    have := simple_unit_of_isSemisimple k (C := DrinfeldCenter A)
    exact id_nonzero _
  obtain ⟨⟨e⟩, -, hn⟩ := exists_fermion_of_braided (k := k) s h1
  have hK : IsFusion k (centralizer s.essImage).FullSubcategory :=
    IsThickMonoidal.isFusion_fullSubcategory k (centralizer s.essImage)
  have hd := FPdimCat_eq_two_mul_of_centralizes k hM e hn (centralizer s.essImage)
    fun X _ => centralizer_essImage_iff_centralize_fermionLine s X
  have hE : IsTensorEquivalent k Z (centralizer s.essImage).FullSubcategory :=
    ⟨F, hFb.toMonoidal, hT, hF⟩
  rw [FPdimCat_eq_of_isTensorEquivalent k hE, ← hd,
    DrinfeldCenter.FPdimCat_eq_sq]

end RelativeCenter

section Class

variable [CharZero k]
  {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D] [IsFusion k D]
  {D' : Type u₁} [Category.{v} D'] [Preadditive D'] [Linear k D'] [MonoidalCategory D']
  [BraidedCategory D'] [IsFusion k D']
  (e : (SuperVec k).1 ⥤ D) [e.Braided] [e.Additive] [e.Linear k] [e.Full] [e.Faithful]
  (e' : (SuperVec k).1 ⥤ D') [e'.Braided] [e'.Additive] [e'.Linear k] [e'.Full] [e'.Faithful]

variable (D) in
/-- Half the dimension of a fusion category, as a unit of the real numbers. -/
noncomputable def halfDimUnit : ℝˣ :=
  Units.mk0 (FPdimCat k D / 2) (div_ne_zero
    (zero_lt_one.trans_le (one_le_FPdimCat_of_isFusion k D)).ne' two_ne_zero)

/-- Half the dimensions of categories that are Witt equivalent over `sVec` agree modulo squares of
quotients of totally positive numbers. -/
theorem mk_halfDimUnit_eq_of_isSuperWittEquivalent (h : IsSuperWittEquivalent k e e') :
    (QuotientGroup.mk (halfDimUnit k D) : ℝˣ ⧸ totallyPositiveSquareUnits ℝ) =
      QuotientGroup.mk (halfDimUnit k D') := by
  obtain ⟨-, -, Z₁, _, _, _, _, _, _, f₁, _, _, _, _, _, Z₂, _, _, _, _, _, _, f₂, _, _, _, _, _,
    P₁, _, _, _, _, _, P₂, _, _, _, _, _, hr₁, hr₂, hP₁, hP₂, hPP⟩ := h
  have hF₁ : IsFusion k P₁ := hP₁.isFusion k
  have hF₂ : IsFusion k P₂ := hPP.isTensorEquivalent.isFusion
  obtain ⟨a, ha, ea⟩ := hr₁.exists_two_mul_FPdimCat_eq_sq k
  obtain ⟨b, hb, eb⟩ := hr₂.exists_two_mul_FPdimCat_eq_sq k
  have h₁ := (hP₁.two_mul_FPdimCat k).symm
  have h₂ := (hP₂.two_mul_FPdimCat k).symm
  rw [FPdimCat_eq_of_isTensorEquivalent k hPP.isTensorEquivalent] at h₁
  have hD : FPdimCat k D ≠ 0 := (zero_lt_one.trans_le (one_le_FPdimCat_of_isFusion k D)).ne'
  rw [QuotientGroup.eq, mem_totallyPositiveSquareUnits]
  refine ⟨b, a, hb, ha, ?_⟩
  rw [halfDimUnit, halfDimUnit, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0,
    Units.val_mk0, ← ea, ← eb]
  field_simp
  linear_combination h₂ - h₁

end Class

end TensorCat
