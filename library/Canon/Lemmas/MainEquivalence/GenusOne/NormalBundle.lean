import Canon.Lemmas.MainEquivalence.GenusOne.FlatTwists
import Canon.Lemmas.FurtherProofs.BundleQuotient.SectionCount

/-!
# The normal bundle near a flat bundle on a curve of genus one

Let a family of torsors over a curve of genus one be submersive at a member with a connection, and
let a central tangent vector of the group be invertible on a representation, for instance on the
normal representation of a Levi subgroup.  The associated bundle of a general member of the family
has no first cohomology.

## Main results

* `ClassicalLanglands.BunG.TwoChartTorsor.exists_surjective_cech_of_connection`
-/

noncomputable section

open AlgebraicSet CurveField Module TensorProduct RightComodule
open ClassicalLanglands.Picard (TwoChartCurve)
open HopfAlgebra (AffineTorsor PointDerivation adjointCoact)
open SatakeTheory.CoarseFunctor

universe u

namespace ClassicalLanglands.BunG.TwoChartTorsor

section Localization

variable {k H R : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k}
  [CommRing R] [IsDomain R] [Algebra k R] {T : TwoChartTorsor H C R}

/-- What holds for the general members of a family over a localisation of the parameters, holds for
the general members of the family. -/
theorem Hom.exists_ne_zero_of_localization {t : R} (ht : t ≠ 0)
    {T' : TwoChartTorsor H C (Localization.Away t)}
    (f : Hom (IsScalarTower.toAlgHom k R (Localization.Away t)) T T')
    {P : TwoChartTorsor H C k → Prop} {x : Localization.Away t} (hx : x ≠ 0)
    (h : ∀ w : Localization.Away t →ₐ[k] k, w x ≠ 0 → ∀ U, Nonempty (Hom w T' U) → P U) :
    ∃ x : R, x ≠ 0 ∧ ∀ w : R →ₐ[k] k, w x ≠ 0 → ∀ U, Nonempty (Hom w T U) → P U := by
  obtain ⟨⟨y, s⟩, hy⟩ := IsLocalization.surj (.powers t) x
  refine ⟨y * t, mul_ne_zero (fun h0 ↦ hx ?_) ht, fun w hw U ⟨q⟩ ↦ ?_⟩
  · rw [h0, map_zero] at hy
    exact (IsLocalization.map_units _ s).mul_left_eq_zero.1 hy
  · rw [map_mul] at hw
    have hu : IsUnit (w t) := .mk0 _ (right_ne_zero_of_mul hw)
    let w' : Localization.Away t →ₐ[k] k := IsLocalization.Away.liftAlgHom t (f := w) hu
    have hw' : w = w'.comp (IsScalarTower.toAlgHom k R _) :=
      AlgHom.ext fun y ↦ (IsLocalization.Away.lift_eq t hu y).symm
    obtain ⟨q', -⟩ := f.exists_factor hw' q
    refine h w' (fun h0 ↦ left_ne_zero_of_mul hw ?_) U ⟨q'⟩
    rw [hw', AlgHom.comp_apply]
    exact (congrArg w' hy).symm.trans (by rw [map_mul, h0, zero_mul])

end Localization

attribute [local instance] AffineTorsor.rowsModule

variable {k H R K : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k}
  [CommRing R] [Algebra k R] [Field K] [Algebra k K] {n : ℕ} {d : Fin n → Fin n → H}
  {ζ : PointDerivation k H} {U₀ : TwoChartTorsor H C k} {Q : C.CoordinateFields} {y₀ : C.A₀}
  {y₁ : C.A₁} {μ : H →ₗ[k] k} {T : TwoChartTorsor H C R} {z : R →ₐ[k] k}

/-- The theorem for submersive families with free equations. -/
theorem FamilyConnection.exists_surjective_cech_of_basis [IsAlgClosed k] [CharZero k]
    [Algebra.Smooth k H] [Algebra.Smooth k R]
    [IsDedekindDomain (k ⊗[k] C.A₀)] [IsDedekindDomain (k ⊗[k] C.A₁)]
    {ψ : k ⊗[k] C.A →ₐ[k] K} (A : FamilyConnection Q U₀) (hψ : TwoChartCurve.IsFunctionField ψ)
    (hg : genus k K = 1) (hy₀ : Q.D₀ y₀ = 1) (hy₁ : Q.D₁ y₁ = 1)
    (hd : FDComod.IsComatrix (k := k) d) (hζ : adjointCoact k H ζ = ζ ⊗ₜ 1)
    (hζd : IsUnit (Matrix.of fun i j ↦ PointDerivation.toForm k H ζ (d i j)))
    (hμ : IsNormalizedIntegral μ) (hT : IsSubmersive T) (q : Hom z T U₀) {a p : ℕ}
    {φ : (Fin a → R) →ₗ[R] T.P.rows d} (hφ : Function.Surjective ((T.scaledCech d 1).coprod φ))
    (w : Basis (Fin p) R (LinearMap.ker ((T.scaledCech d 1).coprod φ))) :
    ∃ x : R, x ≠ 0 ∧ ∀ w : R →ₐ[k] k, w x ≠ 0 → ∀ U : TwoChartTorsor H C k,
      Nonempty (Hom w T U) → Function.Surjective (U.cech d 0) := by
  obtain ⟨φ₀, w₀, hφ₀, -⟩ := exists_basis_ker hd hφ w _ q
  obtain rfl : p = a := by
    have h1 := LinearMap.finrank_ker_add_completion hφ₀ w₀
    have h2 := A.finrank_ker_scaledCech hψ hd hy₀ hy₁ hg
    omega
  have hdet := A.det_ne_zero hψ hg hy₀ hy₁ hd hζ hζd hμ hT q hφ w
  refine ⟨_, hdet, fun y hy U ⟨r⟩ v ↦ ?_⟩
  obtain ⟨φ₁, w₁, hφ₁, hw₁⟩ := exists_basis_ker hd hφ w y r
  obtain ⟨s, rfl⟩ := LinearMap.surjective_of_isUnit_det_completion hφ₁ w₁ (by
    rw [hw₁, ← AlgHom.mapMatrix_apply, ← AlgHom.map_det]
    exact IsUnit.mk0 _ hy) v
  refine ⟨s, ?_⟩
  rw [scaledCech_apply, show overlapUnit C k 1 = 1 from map_one _]
  change U.ι₀.mapRows s.1 - (↑(C.coord k ^ (0 : ℤ)) : k ⊗[k] C.A) • U.ι₁.mapRows s.2 = _
  rw [zpow_zero, Units.val_one, one_smul, one_smul]

/-- The theorem for submersive families. -/
theorem FamilyConnection.exists_surjective_cech [IsAlgClosed k] [CharZero k]
    [Algebra.Smooth k H] [IsDomain R] [Algebra.Smooth k R]
    [IsDedekindDomain (k ⊗[k] C.A₀)] [IsDedekindDomain (k ⊗[k] C.A₁)]
    {ψ : k ⊗[k] C.A →ₐ[k] K} (A : FamilyConnection Q U₀) (hψ : TwoChartCurve.IsFunctionField ψ)
    (hg : genus k K = 1) (hy₀ : Q.D₀ y₀ = 1) (hy₁ : Q.D₁ y₁ = 1)
    (hd : FDComod.IsComatrix (k := k) d) (hζ : adjointCoact k H ζ = ζ ⊗ₜ 1)
    (hζd : IsUnit (Matrix.of fun i j ↦ PointDerivation.toForm k H ζ (d i j)))
    (hμ : IsNormalizedIntegral μ) (hT : IsSubmersive T) (q : Hom z T U₀) :
    ∃ x : R, x ≠ 0 ∧ ∀ w : R →ₐ[k] k, w x ≠ 0 → ∀ U : TwoChartTorsor H C k,
      Nonempty (Hom w T U) → Function.Surjective (U.cech d 0) := by
  obtain ⟨a, φ, hφ, hfin, hproj⟩ := T.exists_scaledCech_model 1 hd
  obtain ⟨t, ht₀, -, hfree⟩ := Module.exists_free_localization_pair (k := k)
    (LinearMap.ker ((T.scaledCech d 1).coprod φ)) z z
  have ht : t ≠ 0 := fun h ↦ ht₀ (by rw [h, map_zero])
  let R' := Localization.Away t
  have : IsDomain R' :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors ht)
  have ht' : Algebra.Smooth R R' := .of_isLocalization_Away t
  have : Algebra.Smooth k R' := .comp k R R'
  obtain ⟨T', ⟨h⟩⟩ := T.exists_hom (IsScalarTower.toAlgHom k R R')
  obtain ⟨i, -⟩ := h.exists_scaledKerEquiv hd hφ
  have : Module.Free R' (R' ⊗[R] LinearMap.ker ((T.scaledCech d 1).coprod φ)) :=
    .of_equiv (LocalizedModule.equivTensorProduct (.powers t) _)
  have hu : IsUnit (z t) := .mk0 _ ht₀
  obtain ⟨q', -⟩ := h.exists_factor (χ := IsLocalization.Away.liftAlgHom t (f := z) hu)
    (AlgHom.ext fun y ↦ (IsLocalization.Away.lift_eq t hu y).symm) q
  have hT' : IsSubmersive T' := isSubmersive_of_isUnit (RingHom.formallySmooth_algebraMap.2 ht'.1) h
    (isSubmersive_iff_one_mem.1 hT) (by rw [map_one]; exact isUnit_one)
  have hφ' := h.surjective_scaledCech_coprod hd hφ
  obtain ⟨x, hx, H⟩ := A.exists_surjective_cech_of_basis hψ hg hy₀ hy₁ hd hζ hζd hμ hT' q' hφ'
    ((Module.finBasis R' _).map i)
  exact h.exists_ne_zero_of_localization ht hx H

/-- **Near a bundle with connection on a curve of genus one**, the bundle associated with a
representation on which a central tangent vector is invertible has no first cohomology in
general. -/
theorem exists_surjective_cech_of_connection [IsAlgClosed k] [CharZero k] [Algebra.Smooth k H]
    [IsDomain R] [Algebra.Smooth k R] (hμ : IsNormalizedIntegral μ) [Algebra C.A K]
    [IsScalarTower k C.A K] [IsFractionRing C.A K] (hg : genus k K = 1) (hy₀ : Q.D₀ y₀ = 1)
    (hy₁ : Q.D₁ y₁ = 1) (conn : FamilyConnection Q U₀) {q : Hom z T U₀} (hq : IsSubmersiveAt q)
    (hd : FDComod.IsComatrix (k := k) d) (hζ : adjointCoact k H ζ = ζ ⊗ₜ 1)
    (hζd : IsUnit (Matrix.of fun i j ↦ PointDerivation.toForm k H ζ (d i j))) :
    ∃ x : R, x ≠ 0 ∧ ∀ w : R →ₐ[k] k, w x ≠ 0 → ∀ U : TwoChartTorsor H C k,
      Nonempty (Hom w T U) → Function.Surjective (U.cech d 0) := by
  have := isDedekindDomain_self_tensor k C.A₀
  have := isDedekindDomain_self_tensor k C.A₁
  let e := Algebra.TensorProduct.lid k C.A
  have hψ : TwoChartCurve.IsFunctionField ((IsScalarTower.toAlgHom k C.A K).comp e.toAlgHom) := by
    refine ⟨(IsFractionRing.injective C.A K).comp e.injective, fun x ↦ ?_⟩
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective C.A x
    exact ⟨e.symm a, e.symm b, by simp⟩
  obtain ⟨t, ht, ht₁⟩ := hq.exists_mem_smoothIdeal fun y ↦ ⟨algebraMap k R y, z.commutes y⟩
  have hu : IsUnit (z t) := ht₁ ▸ isUnit_one
  have ht₀ : t ≠ 0 := fun h ↦ hu.ne_zero (by rw [h, map_zero])
  let R' := Localization.Away t
  have : IsDomain R' :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors ht₀)
  have ht' : Algebra.Smooth R R' := .of_isLocalization_Away t
  have : Algebra.Smooth k R' := .comp k R R'
  obtain ⟨T', ⟨h⟩⟩ := T.exists_hom (IsScalarTower.toAlgHom k R R')
  obtain ⟨q', -⟩ := h.exists_factor (χ := IsLocalization.Away.liftAlgHom t (f := z) hu)
    (AlgHom.ext fun y ↦ (IsLocalization.Away.lift_eq t hu y).symm) q
  obtain ⟨x, hx, H⟩ := conn.exists_surjective_cech hψ hg hy₀ hy₁ hd hζ hζd hμ
    (isSubmersive_of_isUnit (RingHom.formallySmooth_algebraMap.2 ht'.1) h ht
      (IsLocalization.Away.algebraMap_isUnit t)) q'
  exact h.exists_ne_zero_of_localization ht₀ hx H

end ClassicalLanglands.BunG.TwoChartTorsor
