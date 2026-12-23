import Canon.Lemmas.MainEquivalence.Centre.TwistedDetLine
import Canon.MainEquivalence.IsogenyHom

/-!
# The kernel of an isogeny, as a group scheme

An isogeny of connected reductive groups in characteristic zero is an étale covering, its fibres are
the cosets of its kernel, and the kernel is central.

## Main results

* `SatakeTheory.MainEquivalence.isCentralPoint_kernelInclusion`
* `SatakeTheory.MainEquivalence.etale_isogenyHom`
* `SatakeTheory.MainEquivalence.isPullback_centralMul`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry HopfAlgebra
  LanglandsStatement WithConv
open DerivedGeometry (subgroupTranslate)
open _root_.MainEquivalence (IsIsogeny)
open _root_.MainEquivalence.IsIsogeny (kernelHom)
open scoped KaehlerDifferential TensorProduct

/-- **A finite diagonalisable group is étale** in characteristic zero. -/
theorem AddMonoidAlgebra.etale_of_finite (k A : Type*) [Field k] [CharZero k] [AddCommGroup A]
    [Finite A] : Algebra.Etale k (AddMonoidAlgebra k A) := by
  let D := KaehlerDifferential.D k (AddMonoidAlgebra k A)
  have h (a : A) : D (single a 1) = 0 := by
    obtain ⟨n, hn, ha⟩ := (isOfFinAddOrder_of_finite a).exists_nsmul_eq_zero
    have h₁ : (single a (1 : k)) ^ n = 1 := by
      rw [single_pow, ha, one_pow]
      rfl
    have h₂ := congrArg (single a (1 : k) • D ·) h₁
    rw [D.leibniz_pow, D.map_one_eq_zero, smul_zero, smul_comm, ← mul_smul,
      mul_pow_sub_one hn.ne', h₁, one_smul, ← Nat.cast_smul_eq_nsmul k] at h₂
    exact (smul_eq_zero.1 h₂).resolve_left (Nat.cast_ne_zero.2 hn.ne')
  have h' (x) : D x = 0 := by
    induction x using AddMonoidAlgebra.induction_linear with
    | zero => exact map_zero D
    | add x y hx hy => rw [map_add, hx, hy, add_zero]
    | single a r =>
      have := congrArg (r • ·) (h a)
      rwa [← D.map_smul, smul_zero, smul_single, smul_eq_mul, mul_one] at this
  have : Subsingleton Ω[AddMonoidAlgebra k A⁄k] := by
    refine subsingleton_of_forall_eq 0 fun w => ?_
    have hw : w ∈ Submodule.span (AddMonoidAlgebra k A) (Set.range D) :=
      KaehlerDifferential.span_range_derivation k (AddMonoidAlgebra k A) ▸ Submodule.mem_top
    exact (Submodule.mem_bot _).1 (Submodule.span_le.2 (by rintro _ ⟨x, rfl⟩; exact h' x) hw)
  have : Algebra.FormallyUnramified k (AddMonoidAlgebra k A) := ⟨this⟩
  exact ⟨.of_formallyUnramified_of_field _ _, .of_finiteType.1 inferInstance⟩

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H₁ H₂ : Type u} [CommRing H₁]
  [HopfAlgebra k H₁] [CommRing H₂] [HopfAlgebra k H₂] {Λ₁ Λ₂ : Type u} [AddCommGroup Λ₁]
  [Module.Free ℤ Λ₁] [Module.Finite ℤ Λ₁] [AddCommGroup Λ₂] [Module.Free ℤ Λ₂]
  [Module.Finite ℤ Λ₂] {P₁ : Pinning k H₁ Λ₁} {P₂ : Pinning k H₂ Λ₂} {φ : H₂ →ₐc[k] H₁}
  {f : Λ₂ →+ Λ₁} [ConnectedSpace (PrimeSpectrum H₁)]

/-- **The kernel of an isogeny is central**, for points with values in schemes. -/
theorem isCentralPoint_kernelInclusion (h₁ : IsReductive k H₁) (h : IsIsogeny P₁ P₂ φ f) :
    SchemeTorsor.IsCentralPoint (kernelInclusion P₁ f) := fun T t g => by
  let K := AddMonoidAlgebra k (Λ₁ ⧸ f.range)
  let t : T ⟶ (Spec (.of K)).asOver (Spec (.of k)) := t
  let g : T ⟶ (Spec (.of H₁)).asOver (Spec (.of k)) := g
  have e := congrArg (fun z => (lift t g ≫ (specTensorIso K H₁).inv) ≫ algHomEquivSpec z.ofConv)
    (h.mul_comm_kernelHom h₁ (Algebra.TensorProduct.includeLeft : K →ₐ[k] K ⊗[k] H₁)
      (toConv Algebra.TensorProduct.includeRight))
  simpa [algHomEquivSpec_mul, algHomEquivSpec_comp, MonObj.comp_mul] using e

variable [ConnectedSpace (PrimeSpectrum H₂)]

/-- The functions on pairs of points with the same image. -/
theorem isPushout_isogeny (h₁ : IsReductive k H₁) (h₂ : IsReductive k H₂)
    (h : IsIsogeny P₁ P₂ φ f) :
    IsPushout (CommRingCat.ofHom (φ : H₂ →ₐ[k] H₁).toRingHom)
      (CommRingCat.ofHom (φ : H₂ →ₐ[k] H₁).toRingHom)
      (CommRingCat.ofHom (subgroupTranslate (kernelHom P₁ f)).toRingHom)
      (CommRingCat.ofHom (Algebra.TensorProduct.includeLeft :
        H₁ →ₐ[k] H₁ ⊗[k] AddMonoidAlgebra k (Λ₁ ⧸ f.range)).toRingHom) := by
  let R := (φ : H₂ →ₐ[k] H₁).range
  have hT := h.isTorsor h₁ h₂
  let e : H₂ ≃ₐ[k] R := AlgEquiv.ofInjective (φ : H₂ →ₐ[k] H₁) (h.injective_hom h₁ h₂)
  have he (r : R) : φ (e.symm r) = r := congrArg Subtype.val (e.apply_symm_apply r)
  refine ((CommRingCat.isPushout_tensorProduct R H₁ H₁).of_iso e.symm.toRingEquiv.toCommRingCatIso
    (Iso.refl _) (Iso.refl _)
    (AlgEquiv.ofBijective _ hT.bijective_relShear).toRingEquiv.toCommRingCatIso ?_ ?_ ?_ ?_).flip
  · ext r
    exact (he r).symm
  · ext r
    exact (he r).symm
  · ext a
    exact (RightComodule.IsAlgebraCoaction.relShear_tmul _ hT.isInvariantOver a 1).trans
      ((congrArg _ (DerivedGeometry.isAlgebraCoaction_subgroupCoaction _).coact_one).trans
        (mul_one _))
  · ext a
    exact (RightComodule.IsAlgebraCoaction.relShear_tmul _ hT.isInvariantOver 1 a).trans
      (one_mul _)

/-- **Isogenies are étale coverings.** -/
theorem etale_isogenyHom (h₁ : IsReductive k H₁) (h₂ : IsReductive k H₂)
    (h : IsIsogeny P₁ P₂ φ f) : Etale (isogenyHom φ).left ∧ Surjective (isogenyHom φ).left := by
  let K := AddMonoidAlgebra k (Λ₁ ⧸ f.range)
  have := h.finite_quotient
  have : Algebra.Etale k K := AddMonoidAlgebra.etale_of_finite _ _
  have hφ : Flat (isogenyHom φ).left ∧ Surjective (isogenyHom φ).left := by
    refine (flat_and_surjective_SpecMap_iff _).2 ?_
    have := (h.isTorsor h₁ h₂).faithfullyFlat
    let e := AlgEquiv.ofInjective (φ : H₂ →ₐ[k] H₁) (h.injective_hom h₁ h₂)
    exact RingHom.FaithfullyFlat.stableUnderComposition _ _ (.of_bijective e.bijective)
      (RingHom.faithfullyFlat_algebraMap_iff.2 this)
  refine ⟨MorphismProperty.of_isPullback_of_descendsAlong (P := @Etale)
    (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
    (isPullback_SpecMap_of_isPushout _ _ _ _ (isPushout_isogeny h₁ h₂ h)).flip
    ⟨⟨hφ.2, hφ.1⟩, inferInstanceAs (QuasiCompact (Spec.map _))⟩ ?_, hφ.2⟩
  refine (HasRingHomProperty.Spec_iff (P := @Etale)).2 ?_
  exact RingHom.etale_algebraMap.2 (inferInstanceAs (Algebra.Etale H₁ (H₁ ⊗[k] K)))

/-- **The fibres of an isogeny** are the cosets of its kernel. -/
theorem isPullback_centralMul (h₁ : IsReductive k H₁) (h₂ : IsReductive k H₂)
    (h : IsIsogeny P₁ P₂ φ f) :
    IsPullback (centralMul (kernelInclusion P₁ f)) (fst _ _) (isogenyHom φ) (isogenyHom φ) ∧
      Flat (isogenyHom φ).left ∧ Surjective (isogenyHom φ).left ∧
        LocallyOfFinitePresentation (isogenyHom φ).left := by
  obtain ⟨_, hs⟩ := etale_isogenyHom h₁ h₂ h
  refine ⟨?_, inferInstance, hs, inferInstance⟩
  let K := AddMonoidAlgebra k (Λ₁ ⧸ f.range)
  have e : (specTensorIso H₁ K).hom ≫ centralMul (kernelInclusion P₁ f) =
      algHomEquivSpec (subgroupTranslate (kernelHom P₁ f)) := by
    refine (specTensorIso_hom_centralMul _).trans (congrArg algHomEquivSpec ?_)
    ext a
    refine (AlgHom.convMul_apply _ _ _).trans (congrFun (congrArg DFunLike.coe (?_ :
      Algebra.TensorProduct.lift _ _ _ = Algebra.TensorProduct.map (AlgHom.id k H₁)
        (kernelHom P₁ f : H₁ →ₐ[k] K))) (Coalgebra.comul (R := k) a))
    ext <;> simp
  have hp := isPullback_SpecMap_of_isPushout _ _ _ _ (isPushout_isogeny h₁ h₂ h)
  have hp' : IsPullback (algHomEquivSpec (subgroupTranslate (kernelHom P₁ f)))
      (algHomEquivSpec (Algebra.TensorProduct.includeLeft : H₁ →ₐ[k] H₁ ⊗[k] K))
      (isogenyHom φ) (isogenyHom φ) :=
    IsPullback.of_map (Over.forget _) (Over.OverMorphism.ext hp.w) hp
  exact hp'.of_iso (specTensorIso H₁ K) (Iso.refl _) (Iso.refl _) (Iso.refl _)
    ((Category.comp_id _).trans e.symm) ((Category.comp_id _).trans (specTensorIso_hom_fst
      (A := H₁) (B := K)).symm) (by simp) (by simp)

end SatakeTheory.MainEquivalence

end
