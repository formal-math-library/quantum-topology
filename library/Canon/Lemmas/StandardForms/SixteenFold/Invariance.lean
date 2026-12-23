import Canon.Lemmas.ModularExtension.Sixteen.PositiveTwist
import Canon.Lemmas.ModularExtension.Sixteen.WittCharge
import Canon.Lemmas.TensorCat.GlobalDimRibbon
import Canon.Lemmas.TensorCat.PositiveTwistFPdim
import Canon.TensorCat.Pseudounitary

/-!
# The invariant of a minimal extension of super vector spaces belongs to the category

Two minimal extensions of super vector spaces with Witt equivalent, or braided equivalent,
targets have the same braiding invariant, and two with the same invariant are braided
equivalent by an equivalence that respects the fermions.  The targets are pseudounitary.
-/

universe v v' u u'

namespace StandardForms.SixteenFold

open CategoryTheory MonoidalCategory TensorCat TensorCat.Sixteen

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] {ι : SVec.1 ⥤ C} [ι.Braided]

/-- A minimal extension of super vector spaces with a positive ribbon structure is
pseudounitary: its global dimension is the sum of the squares of the Frobenius–Perron
dimensions. -/
theorem isPseudounitary_of_isMinimalExtension [RightRigidCategory C]
    (hι : IsMinimalExtension ι) : IsPseudounitary C := by
  obtain ⟨θ, hθ⟩ := hι.exists_isPositiveTwist
  have := hι.isFusion
  refine ⟨inferInstance, ?_⟩
  have : Finite (TensorCat.SimpleClass C) := TensorCat.SimpleClass.finite_of_isFiniteAbelian ℂ C
  have := Fintype.ofFinite (TensorCat.SimpleClass C)
  rw [hθ.1.2.globalDim_eq_sum ℂ, FPdimCat, finsum_eq_sum_of_fintype, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h := hθ.map_ribbonScalarDim_eq_FPdim a
  rw [RingHom.id_apply] at h
  rw [h, Complex.ofReal_pow]

section Witt

variable {D : Type u'} [Category.{v} D] [Preadditive D] [Linear ℂ D] [MonoidalCategory D]
  [BraidedCategory D] {κ : SVec.1 ⥤ D} [κ.Braided]

/-- Minimal extensions of super vector spaces with Witt equivalent targets have the same
braiding invariant. -/
theorem invariant_eq_of_isWittEquivalent (hι : IsMinimalExtension ι)
    (hκ : IsMinimalExtension κ) {ξ ξ' : ℂ} (h : IsInvariant ι ξ) (h' : IsInvariant κ ξ')
    (hW : IsWittEquivalent ℂ C D) : ξ = ξ' := by
  have := hι.isFusion
  have := hκ.isFusion
  let _ : RightRigidCategory C := (IsMultitensor.rigidCategory ℂ C).toRightRigidCategory
  let _ : RightRigidCategory D := (IsMultitensor.rigidCategory ℂ D).toRightRigidCategory
  obtain ⟨θ, hθ⟩ := hι.exists_isPositiveTwist
  obtain ⟨θ', hθ'⟩ := hκ.exists_isPositiveTwist
  rw [← hι.centralCharge_eq_of_isPositiveTwist hθ h,
    ← hκ.centralCharge_eq_of_isPositiveTwist hθ' h']
  exact centralCharge_eq_of_isWittEquivalent (hθ.isModular hι.hasTrivialMugerCenter)
    (hθ'.isModular hκ.hasTrivialMugerCenter) hθ hθ' hW

end Witt

section Braided

variable {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear ℂ D] [MonoidalCategory D]
  [BraidedCategory D] {κ : SVec.1 ⥤ D} [κ.Braided]

/-- Minimal extensions of super vector spaces with braided equivalent targets have the same
braiding invariant: it is the phase of the conjugate of the Frobenius–Perron Gauss sum. -/
theorem invariant_eq_of_isBraidedEquivalent (hι : IsMinimalExtension ι)
    (hκ : IsMinimalExtension κ) {ξ ξ' : ℂ} (h : IsInvariant ι ξ) (h' : IsInvariant κ ξ')
    (hE : IsBraidedEquivalent ℂ C D) : ξ = ξ' := by
  have := hι.isFusion
  have := hκ.isFusion
  obtain ⟨F, hB, hF, hFe⟩ := hE
  have := hF.1
  have := hF.2.1
  let _ : RightRigidCategory C := (IsMultitensor.rigidCategory ℂ C).toRightRigidCategory
  let _ : RightRigidCategory D := (IsMultitensor.rigidCategory ℂ D).toRightRigidCategory
  obtain ⟨θ, hθ⟩ := hι.exists_isPositiveTwist
  obtain ⟨θ', hθ'⟩ := hκ.exists_isPositiveTwist
  have hM := hθ.isModular hι.hasTrivialMugerCenter
  have hM' := hθ'.isModular hκ.hasTrivialMugerCenter
  rw [← hι.centralCharge_eq_of_isPositiveTwist hθ h,
    ← hκ.centralCharge_eq_of_isPositiveTwist hθ' h']
  obtain ⟨s, hs, es⟩ := hM.exists_centralCharge_mul_fpGaussSum_eq hθ
  obtain ⟨t, ht, et⟩ := hM'.exists_centralCharge_mul_fpGaussSum_eq hθ'
  rw [fpGaussSum_eq_of_equivalence F] at et
  have key : centralCharge (RingHom.id ℂ) θ' * (s : ℂ) =
      centralCharge (RingHom.id ℂ) θ * (t : ℂ) := by
    rw [← es, ← et]; ring
  have hn := congrArg norm key
  rw [norm_mul, norm_mul, (hM.isOfFinOrder_centralCharge hθ).norm_eq_one,
    (hM'.isOfFinOrder_centralCharge hθ').norm_eq_one, one_mul, one_mul, Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg hs.le, Real.norm_of_nonneg ht.le] at hn
  rw [hn] at key
  exact (mul_right_cancel₀ (Complex.ofReal_ne_zero.2 ht.ne') key).symm

/-- Two minimal extensions of super vector spaces with the same invariant are related by a
braided equivalence of their targets that carries one fermion to the other. -/
theorem exists_equivalence_of_invariant_eq (hι : IsMinimalExtension ι)
    (hκ : IsMinimalExtension κ) {ξ : ℂ} (h : IsInvariant ι ξ) (h' : IsInvariant κ ξ) :
    ∃ (F : C ⥤ D) (_ : F.Braided), IsTensorFunctor ℂ F ∧ F.IsEquivalence ∧
      Nonempty (F.obj (ι.obj SVec.fermion) ≅ κ.obj SVec.fermion) := by
  have := hι.isFusion
  have := hκ.isFusion
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := D)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := D)
  have := IsLocallyFinite.hasFiniteBiproducts (k := ℂ) (C := C)
  have := IsLocallyFinite.hasFiniteBiproducts (k := ℂ) (C := D)
  obtain ⟨G, hB, hA, hL, hE, hG⟩ := (hι.hasType h).exists_braided_equivalence (hκ.hasType h')
  exact ⟨G, hB, ⟨hA, hL, inferInstance, inferInstance, inferInstance⟩, hE, hG⟩

end Braided

end StandardForms.SixteenFold
