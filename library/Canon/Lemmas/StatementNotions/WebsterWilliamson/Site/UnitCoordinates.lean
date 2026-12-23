import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.InvSubmonoid
import Mathlib.RingTheory.Smooth.Basic

/-!
# Affine spaces where some coordinates are invertible

## Main definitions

* `WebsterWilliamson.UnitCoordinates F U`: the functions on the open part of an affine space where
  the coordinates in `U` are invertible.
-/

noncomputable section

namespace WebsterWilliamson

variable (F : Type) [Field F] {ι : Type} (U : Finset ι)

/-- The functions on the open part of an affine space where the coordinates in `U` are invertible.
-/
abbrev UnitCoordinates : Type := Localization.Away (∏ i ∈ U, (MvPolynomial.X i : MvPolynomial ι F))

namespace UnitCoordinates

/-- A coordinate. -/
def coordinate (i : ι) : UnitCoordinates F U :=
  algebraMap (MvPolynomial ι F) _ (MvPolynomial.X i)

theorem isUnit_coordinate {i : ι} (hi : i ∈ U) : IsUnit (coordinate F U i) :=
  isUnit_of_dvd_unit (map_dvd _ (Finset.dvd_prod_of_mem _ hi))
    (IsLocalization.Away.algebraMap_isUnit (∏ i ∈ U, (MvPolynomial.X i : MvPolynomial ι F)))

instance : IsDomain (UnitCoordinates F U) :=
  IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors
    (Finset.prod_ne_zero_iff.2 fun i _ ↦ MvPolynomial.X_ne_zero i))

instance [Finite ι] : Algebra.FiniteType F (UnitCoordinates F U) :=
  have : Algebra.FiniteType (MvPolynomial ι F) (UnitCoordinates F U) :=
    IsLocalization.finiteType_of_monoid_fg
      (Submonoid.powers (∏ i ∈ U, (MvPolynomial.X i : MvPolynomial ι F))) _
  .trans (S := MvPolynomial ι F) inferInstance inferInstance

instance [Finite ι] : Algebra.Smooth F (UnitCoordinates F U) :=
  ⟨inferInstance, Algebra.FinitePresentation.of_finiteType.1 inferInstance⟩

variable {F U} {B : Type} [CommRing B]

theorem ringHom_ext {f g : UnitCoordinates F U →+* B}
    (h : ∀ c, f (algebraMap F _ c) = g (algebraMap F _ c))
    (h' : ∀ i, f (coordinate F U i) = g (coordinate F U i)) : f = g :=
  IsLocalization.ringHom_ext (Submonoid.powers (∏ i ∈ U, (MvPolynomial.X i : MvPolynomial ι F)))
    (MvPolynomial.ringHom_ext h h')

theorem exists_ringHom (e : F →+* B) {v : ι → B} (hv : ∀ i ∈ U, IsUnit (v i)) :
    ∃ f : UnitCoordinates F U →+* B, (∀ c, f (algebraMap F _ c) = e c) ∧
      ∀ i, f (coordinate F U i) = v i := by
  have h : IsUnit (MvPolynomial.eval₂Hom e v (∏ i ∈ U, MvPolynomial.X i)) := by
    rw [map_prod]
    simpa using hv
  exact ⟨IsLocalization.Away.lift _ h,
    fun c ↦ (IsLocalization.Away.lift_eq _ h _).trans (MvPolynomial.eval₂Hom_C _ _ c),
    fun i ↦ (IsLocalization.Away.lift_eq _ h _).trans (MvPolynomial.eval₂Hom_X' _ _ i)⟩

/-- The other coordinates generate prime ideals. -/
theorem isPrime_span_coordinate {κ : Type} (t : κ → ι) {T : Set κ} (hT : ∀ a ∈ T, t a ∉ U) :
    (Ideal.span ((fun a ↦ coordinate F U (t a)) '' T)).IsPrime := by
  classical
  set I := Ideal.span ((fun a ↦ coordinate F U (t a)) '' T)
  obtain ⟨f, h₁, h₂⟩ := exists_ringHom (U := U) (algebraMap F (UnitCoordinates F U))
    (v := fun i ↦ if i ∈ t '' T then 0 else coordinate F U i) fun i hi ↦ by
      rw [if_neg fun ⟨a, ha, h⟩ ↦ hT a ha (h ▸ hi)]
      exact isUnit_coordinate F U hi
  have h : (Ideal.Quotient.mk I).comp f = Ideal.Quotient.mk I :=
    ringHom_ext (fun c ↦ congrArg _ (h₁ c)) fun i ↦ by
      rw [RingHom.comp_apply, h₂]
      split_ifs with hi
      · obtain ⟨a, ha, rfl⟩ := hi
        rw [map_zero, eq_comm, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.subset_span ⟨a, ha, rfl⟩
      · rfl
  have hf : I = RingHom.ker f := by
    refine le_antisymm (Ideal.span_le.2 ?_) fun b hb ↦ ?_
    · rintro _ ⟨a, ha, rfl⟩
      exact (h₂ (t a)).trans (if_pos ⟨a, ha, rfl⟩)
    · rw [← Ideal.Quotient.eq_zero_iff_mem, ← h, RingHom.comp_apply, (hb : f b = 0), map_zero]
  exact hf ▸ RingHom.ker_isPrime f

end UnitCoordinates

end WebsterWilliamson
