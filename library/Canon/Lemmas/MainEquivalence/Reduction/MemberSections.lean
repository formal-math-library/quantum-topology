import Canon.Lemmas.MainEquivalence.Connected.EquationDeterminant
import Canon.Lemmas.MainEquivalence.Connected.FreeNearPoints
import Canon.Lemmas.MainEquivalence.Reduction.NilpotentThickening

/-!
# Sections of the members of a family from one reduction

Let one member of a family of torsors over a domain have a reduction to a subgroup whose normal
bundle has no first cohomology. A vector fixed by the subgroup is a section of the associated bundle
on all thickenings of the member. So the determinant of the equations for sections is zero, and
every member has sections, if the Euler characteristic is zero.

## Main results

* `LanglandsSpectral.FamilyAlong.exists_section_of_fixed`: sections from fixed vectors.
* `LanglandsSpectral.FamilyAlong.exists_section_ne_zero`: sections of all members.
-/

noncomputable section

universe u

open RightComodule HopfAlgebra TensorProduct Module
open ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCurve)

namespace LanglandsSpectral

attribute [local instance] AffineTorsor.rowsModule

variable {k H H' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing H'] [HopfAlgebra k H']
  {C : TwoChartCurve k} {π : H →ₐc[k] H'} {l : ℕ} {e : Fin l → Fin l → H}

/-- A vector fixed by a group gives a constant row. -/
theorem const_mem_rows {d : Fin l → Fin l → H'} {v : Fin l → k}
    (hv : ∀ j, ∑ i, v i • d i j = algebraMap k H' (v j)) {A : Type u} [CommRing A] [Algebra k A]
    (U : AffineTorsor k H' A) : (fun i ↦ algebraMap k U.A (v i)) ∈ U.rows d := by
  refine (IsAlgebraCoaction.mem_equivariantRows _ _).2 fun j ↦ ?_
  have h : ∑ i, algebraMap k U.A (v i) ⊗ₜ[k] d i j = v j • ((1 : U.A) ⊗ₜ[k] (1 : H')) := by
    simp only [Algebra.algebraMap_eq_smul_one, smul_tmul]
    rw [← tmul_sum, hv, Algebra.algebraMap_eq_smul_one, tmul_smul]
  rw [h, Algebra.algebraMap_eq_smul_one, map_smul, U.isAlgebraCoaction.coact_one]
  rfl

/-- **Sections from fixed vectors**: a vector fixed by a subgroup gives a section over a family with
a reduction, which no parameter kills. -/
theorem FamilyAlong.exists_section_of_fixed (he : FDComod.IsComatrix (k := k) e) {B : Type u}
    [CommRing B] [Algebra k B] {T : TwoChartTorsor H C B} {U : TwoChartTorsor H' C B}
    (r : FamilyAlong π T U) {v : Fin l → k} (hv₀ : v ≠ 0)
    (hv : ∀ j, ∑ i, v i • π (e i j) = algebraMap k H' (v j)) :
    ∃ s, T.scaledCech e 1 s = 0 ∧ ∀ b : B, b • s = 0 → b = 0 := by
  let x : (U.P₀.rows fun i j ↦ π (e i j)) × U.P₁.rows fun i j ↦ π (e i j) :=
    (⟨_, const_mem_rows hv U.P₀⟩, ⟨_, const_mem_rows hv U.P₁⟩)
  obtain ⟨s, hs⟩ := (r.bijective_mapPair he).2 x
  refine ⟨s, ?_, fun b hb ↦ ?_⟩
  · refine (r.hom.bijective_mapRows he).1 ?_
    have h₁ : T.scaledCech e 1 s = T.cech e 0 s := by
      rw [TwoChartTorsor.scaledCech_apply]
      show _ = T.ι₀.mapRows s.1 - (↑(C.coord B ^ (0 : ℤ)) : B ⊗[k] C.A) • T.ι₁.mapRows s.2
      rw [show overlapUnit C B 1 = 1 from map_one _, Units.val_one, one_smul, zpow_zero,
        Units.val_one, one_smul]
    rw [h₁, ← r.cech_mapPair, hs, map_zero]
    refine Subtype.ext (funext fun j ↦ ?_)
    show U.ι₀.toAlgHom (algebraMap k _ (v j)) -
      ((↑(C.coord B ^ (0 : ℤ)) : B ⊗[k] C.A) • U.ι₁.toAlgHom (algebraMap k _ (v j))) = 0
    rw [zpow_zero, Units.val_one, one_smul, AlgHom.commutes, AlgHom.commutes, sub_self]
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hv₀
    have := U.P₀.isTorsor.faithfullyFlat
    have h₁ : b • s.1 = 0 := congrArg Prod.fst hb
    have h₂ : algebraMap B (B ⊗[k] C.A₀) b • r.hom₀.mapRows s.1 = 0 := by
      rw [← map_smul]
      exact (congrArg r.hom₀.mapRows h₁).trans (map_zero _)
    rw [show r.hom₀.mapRows s.1 = x.1 from congrArg Prod.fst hs] at h₂
    have h₃ : algebraMap B (B ⊗[k] C.A₀) b • algebraMap k U.P₀.A (v i) = 0 :=
      congrFun (congrArg Subtype.val h₂) i
    rw [Algebra.algebraMap_eq_smul_one (v i), smul_comm, smul_eq_zero_iff_right hi,
      ← Algebra.algebraMap_eq_smul_one, FaithfulSMul.algebraMap_eq_zero_iff] at h₃
    exact Algebra.TensorProduct.includeLeft_injective (S := B) (algebraMap k C.A₀).injective
      (h₃.trans (map_zero _).symm)

variable [IsAlgClosed k] [CharZero k] [Algebra.Smooth k H] [Algebra.Smooth k H'] {μ : H →ₗ[k] k}
  {n m a : ℕ} {b : Basis (Fin n) k (PointDerivation k H)} {c : Fin n → Fin n → H}
  {d : Fin m → Fin m → H'} {M : Matrix (Fin n) (Fin m) k}
  {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R] [Algebra k R]
  {T : TwoChartTorsor H C R} {φ : (Fin a → R) →ₗ[R] T.P.rows e}

/-- A fixed vector of a reduction of one member makes the determinant of the equations zero. -/
theorem FamilyAlong.det_eq_zero (hμ : IsNormalizedIntegral μ) (hπ : Function.Surjective π)
    (hM : IsNormalMatrix π b c d M) (he : FDComod.IsComatrix (k := k) e)
    (hφ : Function.Surjective ((T.scaledCech e 1).coprod φ))
    (w : Basis (Fin a) R (LinearMap.ker ((T.scaledCech e 1).coprod φ)))
    {z : R →ₐ[k] k} {T₀ : TwoChartTorsor H C k} (h : TwoChartTorsor.Hom z T T₀)
    {U₀ : TwoChartTorsor H' C k} (r : FamilyAlong π T₀ U₀)
    (hs : Function.Surjective (U₀.cech d 0)) {v : Fin l → k} (hv₀ : v ≠ 0)
    (hv : ∀ j, ∑ i, v i • π (e i j) = algebraMap k H' (v j)) :
    (Matrix.of fun i j ↦ (w j).1.2 i).det = 0 := by
  let I := RingHom.ker z.toRingHom
  have key (N : ℕ) : (Matrix.of fun i j ↦ (w j).1.2 i).det ∈ I ^ (N + 1) := by
    let g : R →ₐ[k] R ⧸ I ^ (N + 1) := Ideal.Quotient.mkₐ k _
    let p : R ⧸ I ^ (N + 1) →ₐ[k] k := Ideal.Quotient.liftₐ (I ^ (N + 1)) z fun a ha ↦
      RingHom.mem_ker.1 (Ideal.pow_le_self N.succ_ne_zero ha)
    have hp : z = p.comp g := AlgHom.ext fun _ ↦ rfl
    obtain ⟨E, ⟨q⟩⟩ := T.exists_hom g
    obtain ⟨q', -⟩ := q.exists_factor hp h
    obtain ⟨V, -, ⟨r'⟩⟩ := r.exists_nilpotent_thickening hμ hπ hM hs N p
      (fun x ↦ ⟨algebraMap k _ x, p.commutes x⟩) (ker_pow_eq_bot_of_quotient hp) E ⟨q'⟩
    obtain ⟨s, hs, hb⟩ := r'.exists_section_of_fixed he hv₀ hv
    exact Ideal.Quotient.eq_zero_iff_mem.1 (hb _ (TwoChartTorsor.det_smul_eq_zero he hφ w g q hs))
  rw [← Ideal.mem_bot, ← Ideal.iInf_pow_eq_bot_of_isDomain I (RingHom.ker_ne_top _),
    Ideal.mem_iInf]
  exact fun N ↦ Ideal.pow_le_pow_right N.le_succ (key N)

/-- **Sections from one reduction**: in a family of torsors over a domain, let one member have a
reduction to a subgroup whose normal bundle has no first cohomology. A vector fixed by the subgroup
in a representation with Euler characteristic zero gives sections of the bundle of every member. -/
theorem FamilyAlong.exists_section_ne_zero (hμ : IsNormalizedIntegral μ)
    (hπ : Function.Surjective π) (hM : IsNormalMatrix π b c d M)
    (he : FDComod.IsComatrix (k := k) e) {z₀ z₁ : R →ₐ[k] k} {T₀ T₁ : TwoChartTorsor H C k}
    (h₀ : TwoChartTorsor.Hom z₀ T T₀) (h₁ : TwoChartTorsor.Hom z₁ T T₁)
    {U₀ : TwoChartTorsor H' C k} (r : FamilyAlong π T₀ U₀)
    (hs : Function.Surjective (U₀.cech d 0)) {v : Fin l → k} (hv₀ : v ≠ 0)
    (hv : ∀ j, ∑ i, v i • π (e i j) = algebraMap k H' (v j))
    (hχ : finrank k (LinearMap.ker (T₀.scaledCech e 1)) =
      finrank k (T₀.P.rows e ⧸ LinearMap.range (T₀.scaledCech e 1))) :
    ∃ s, s ≠ 0 ∧ T₁.scaledCech e 1 s = 0 := by
  obtain ⟨a, φ, hφ, hfin, hproj⟩ := T.exists_scaledCech_model 1 he
  obtain ⟨t, ht₀, ht₁, hfree⟩ := Module.exists_free_localization_pair (k := k)
    (LinearMap.ker ((T.scaledCech e 1).coprod φ)) z₀ z₁
  have ht : t ≠ 0 := fun h ↦ ht₀ (by rw [h, map_zero])
  -- near the two points the equations are a square matrix
  let R' := Localization.Away t
  have : IsDomain R' :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors ht)
  have : IsNoetherianRing R' := IsLocalization.isNoetherianRing (.powers t) R' inferInstance
  let f := IsScalarTower.toAlgHom k R R'
  obtain ⟨T', ⟨h⟩⟩ := T.exists_hom f
  obtain ⟨i, -⟩ := h.exists_scaledKerEquiv he hφ
  have : Module.Free R' (R' ⊗[R] LinearMap.ker ((T.scaledCech e 1).coprod φ)) :=
    .of_equiv (LocalizedModule.equivTensorProduct (.powers t) _)
  obtain ⟨p, ⟨w⟩⟩ : ∃ p, Nonempty (Basis (Fin p) R'
      (LinearMap.ker ((T'.scaledCech e 1).coprod (h.mapFree φ)))) :=
    ⟨_, ⟨(Module.finBasis R' _).map i⟩⟩
  have hφ' := h.surjective_scaledCech_coprod he hφ
  have hz (z : R →ₐ[k] k) (hz : z t ≠ 0) : ∃ z' : R' →ₐ[k] k, z = z'.comp f := by
    refine ⟨IsLocalization.liftAlgHom (M := .powers t) (f := z) ?_, AlgHom.ext fun x ↦ ?_⟩
    · rintro ⟨_, j, rfl⟩
      rw [map_pow]
      exact (IsUnit.mk0 _ hz).pow j
    · exact (IsLocalization.lift_eq _ x).symm
  obtain ⟨z₀', hz₀⟩ := hz z₀ ht₀
  obtain ⟨z₁', hz₁⟩ := hz z₁ ht₁
  obtain ⟨h₀', -⟩ := h.exists_factor hz₀ h₀
  obtain ⟨h₁', -⟩ := h.exists_factor hz₁ h₁
  obtain ⟨φ₀, w₀, hφ₀, -⟩ := TwoChartTorsor.exists_basis_ker he hφ' w z₀' h₀'
  obtain rfl : p = a := by
    have := LinearMap.finrank_ker_add_completion hφ₀ w₀
    omega
  obtain ⟨φ₁, w₁, -, hw₁⟩ := TwoChartTorsor.exists_basis_ker he hφ' w z₁' h₁'
  refine LinearMap.exists_ne_zero_of_det_completion w₁ ?_
  rw [hw₁, ← AlgHom.mapMatrix_apply, ← AlgHom.map_det,
    r.det_eq_zero hμ hπ hM he hφ' w h₀' hs hv₀ hv, map_zero]

end LanglandsSpectral

end
