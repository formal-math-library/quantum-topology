import Canon.Lemmas.DerivedGeometry.DGModule.PerfectTransport
import Canon.Lemmas.DerivedGeometry.IndCoherent.Proofs.BoundedBelowFinite
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.RationalLineBundle

/-!
# Perfect modules that are connective near a prime

Over a dg algebra with Noetherian homology in degree zero and no other homology the homology of a
perfect module is finitely generated. So a perfect module that is connective at the residue field
of a prime is connective where a function outside the prime is invertible.

## Main result

* `SatakeTheory.MainEquivalence.exists_field_forall_connective`
-/

universe u

open CategoryTheory TensorProduct
open DerivedGeometry DerivedGeometry.DGModule CommDGAlgCat LanglandsTheory

noncomputable section

/-- A finite module whose base change to the local ring of a prime vanishes is killed by an element
outside the prime. -/
theorem LinearMap.IsSemilinearBaseChange.exists_mem_annihilator {R S M N : Type*} [CommRing R]
    [CommRing S] {φ : R →+* S} [AddCommGroup M] [Module R M] [Module.Finite R M] [AddCommGroup N]
    [Module S N] {g : M →ₛₗ[φ] N} (hg : g.IsSemilinearBaseChange) (p : Ideal R) [p.IsPrime]
    (hS : letI := φ.toAlgebra; IsLocalization.AtPrime S p) [Subsingleton N] :
    ∃ a ∈ Module.annihilator R M, a ∉ p := by
  let := φ.toAlgebra
  have : Subsingleton (S ⊗[R] M) := ((LinearMap.isSemilinearBaseChange_iff g).1 hg).1.subsingleton
  have := (isLocalizedModule_iff_isBaseChange p.primeCompl S (TensorProduct.mk R S M 1)).2
    (TensorProduct.isBaseChange R M S)
  by_contra! h
  refine Module.notMem_support_iff'.2 (fun m => ?_)
    (Module.mem_support_iff_of_finite (p := ⟨p, ‹_›⟩).2 h)
  obtain ⟨r, hr⟩ := (IsLocalizedModule.eq_zero_iff p.primeCompl (TensorProduct.mk R S M 1)).1
    (Subsingleton.elim (TensorProduct.mk R S M 1 m) 0)
  exact ⟨r, r.2, hr⟩

/-- The base change of a module is zero when an element that kills the module becomes a unit. -/
theorem LinearMap.IsSemilinearBaseChange.subsingleton_of_isUnit {R S M N : Type*} [CommRing R]
    [CommRing S] {φ : R →+* S} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
    {g : M →ₛₗ[φ] N} (hg : g.IsSemilinearBaseChange) {a : R} (ha : a ∈ Module.annihilator R M)
    (hu : IsUnit (φ a)) : Subsingleton N :=
  subsingleton_of_forall_eq 0 fun x => hg.induction (p := fun y => y = 0) x rfl
    (fun _ _ hx hy => by rw [hx, hy, add_zero]) fun s m => hu.smul_left_cancel.1 (by
      rw [smul_comm, ← g.map_smulₛₗ, Module.mem_annihilator.1 ha m, map_zero, smul_zero, smul_zero])

/-- A map that is flat on `H₀` is flat if both algebras have no other homology. -/
theorem CommDGAlgCat.isFlatMap_of_flat_zeroHomologyMap {k : Type u} [CommRing k]
    {A B : CommDGAlgCat.{u} k} (f : A ⟶ B) (hf : (zeroHomologyMap f).toRingHom.Flat)
    (hA : ∀ n ≠ 0, Subsingleton (A.homologyModule n))
    (hB : ∀ n ≠ 0, Subsingleton (B.homologyModule n)) : IsFlatMap f := by
  have h : homologyZeroMap f = ((zeroClassEquiv B).toRingHom.comp
      (zeroHomologyMap f).toRingHom).comp (zeroClassEquiv A).symm.toRingHom :=
    RingHom.ext fun r => by
      obtain ⟨a, rfl⟩ := (zeroClassEquiv A).surjective r
      exact (zeroClassEquiv_zeroHomologyMap f a).symm.trans
        (congrArg (fun a => zeroClassEquiv B (zeroHomologyMap f a))
          ((zeroClassEquiv A).symm_apply_apply a).symm)
  exact isFlatMap_of_subsingleton f (h ▸ RingHom.Flat.respectsIso.2 _ (zeroClassEquiv A).symm
    (RingHom.Flat.respectsIso.1 _ (zeroClassEquiv B) hf)) hA hB

/-- An algebra without homology outside degree zero is coherent over itself. -/
theorem DerivedGeometry.DGModule.isCoherent_self_of_subsingleton {k : Type u} [Field k]
    {A : CommDGAlgCat.{u} k} (hA : ∀ n ≠ 0, Subsingleton (A.homologyModule n)) :
    (self A.obj).IsCoherent := by
  have h {n : ℤ} (hn : n ≠ 0) : (self A.obj).HomologyVanishes n := fun x hx =>
    have := hA n hn
    (toHomologyModule_eq_zero_iff ⟨x, hx⟩).1 (Subsingleton.elim _ _)
  refine ⟨⟨0, 0, fun n hn => h (by omega)⟩, fun n => ?_⟩
  obtain rfl | hn := eq_or_ne n 0
  · let e : (self A.obj).carrier := (1 : A.obj.carrier)
    have he : e ∈ (self A.obj).cycles 0 := ⟨SetLike.one_mem_graded A.obj.deg, DGAlgCat.d_unit A.obj⟩
    exact ⟨{e}, fun x hx => Finset.mem_singleton.1 hx ▸ he, fun x hx => AddSubgroup.mem_sup_left
      (AddSubgroup.subset_closure ⟨x, hx.1, hx.2, e, Finset.mem_singleton_self _,
        mul_one (M := A.obj.carrier) x⟩)⟩
  · exact (h hn).hasFiniteHomology

namespace SatakeTheory.MainEquivalence

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}

variable (R) in
/-- **Perfect modules that are connective at the residue field of a prime are connective near it.**
-/
theorem exists_field_forall_connective [IsNoetherianRing R.1.zeroHomology]
    (hR : ∀ n ≠ 0, Subsingleton (R.1.homologyModule n)) (p : Ideal R.1.zeroHomology) [p.IsPrime] :
    ∃ (K : {R : CommDGAlgCat.{u} k // IsSemifree R}) (f : R.1 ⟶ K.1), IsFieldAlgebra K ∧
      ∀ M : SemifreeModule R.1.obj, M.IsRetractOfFinite →
        (∀ n < 0, (M.baseChange f.hom).toDGModule.HomologyVanishes n) → ∃ a ∉ p,
          ∀ (S : {R : CommDGAlgCat.{u} k // IsSemifree R}) (φ : R.1 ⟶ S.1), IsFlatMap φ →
            IsUnit (zeroHomologyMap φ a) →
              ∀ n < 0, (M.baseChange φ.hom).toDGModule.HomologyVanishes n := by
  let Λ := Localization.AtPrime p
  let L := IsLocalRing.ResidueField Λ
  obtain ⟨f, hf⟩ := exists_map_resolvedAlgebra R (IsScalarTower.toAlgHom k R.1.zeroHomology Λ)
  let T := resolvedAlgebra (ofAlgebra k Λ)
  let e : T.1.zeroHomology ≃ₐ[k] Λ := AlgEquiv.ofBijective _ (bijective_zeroHomologyProj Λ)
  have he (a) : e (zeroHomologyMap f a) = algebraMap _ Λ a := AlgHom.congr_fun hf a
  obtain ⟨g, hg⟩ := exists_map_resolvedAlgebra T
    ((IsScalarTower.toAlgHom k Λ L).comp (zeroHomologyProj Λ))
  have hg' (a) : zeroHomologyProj L (zeroHomologyMap g a) = IsLocalRing.residue Λ (e a) :=
    AlgHom.congr_fun hg a
  refine ⟨_, f ≫ g, isFieldAlgebra_resolvedAlgebra L, fun M hM hv => ?_⟩
  have h₁ : ∀ j < 0, (M.baseChange f.hom).toDGModule.HomologyVanishes j := by
    have hs : Function.Surjective (zeroHomologyMap g) := fun b => by
      obtain ⟨a, ha⟩ := IsLocalRing.residue_surjective (R := Λ) (zeroHomologyProj L b)
      exact ⟨e.symm a, (bijective_zeroHomologyProj L).1 (by rw [hg', e.apply_symm_apply, ha])⟩
    have : IsLocalRing T.1.zeroHomology := e.symm.toRingEquiv.isLocalRing
    refine Tori.connective_of_forall_residue (A := T.1) (IsSemifree.deg_eq_bot T.2)
      (hM.baseChange f.hom) fun m hm => ⟨_, g, IsSemifree.deg_eq_bot (resolvedAlgebra _).2, hs, ?_,
        fun j hj => ?_⟩
    · refine Ideal.ext fun a => ?_
      obtain rfl := IsLocalRing.eq_maximalIdeal hm
      refine (map_eq_zero_iff _ (bijective_zeroHomologyProj (k := k) L).1).symm.trans ?_
      rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hg', IsLocalRing.residue_eq_zero_iff,
        IsLocalRing.mem_maximalIdeal, IsLocalRing.mem_maximalIdeal]
      exact not_congr (MulEquiv.isUnit_map e)
    · rw [SemifreeModule.baseChange_baseChange]
      exact hv j hj
  have hloc : letI := (zeroHomologyMap f).toRingHom.toAlgebra
      IsLocalization.AtPrime T.1.zeroHomology p := by
    let := (zeroHomologyMap f).toRingHom.toAlgebra
    exact IsLocalization.isLocalization_of_algEquiv p.primeCompl
      (AlgEquiv.ofRingEquiv (f := e.symm.toRingEquiv) fun a => e.symm_apply_eq.2 (he a).symm)
  have hflat : IsFlatMap f := by
    refine isFlatMap_of_flat_zeroHomologyMap f ?_ hR ?_
    · let := (zeroHomologyMap f).toRingHom.toAlgebra
      exact IsLocalization.flat T.1.zeroHomology p.primeCompl
    · exact fun n hn => subsingleton_homologyModule_resolvedObj (CommAlgCat.of k Λ) hn
  obtain ⟨⟨⟨b, b', hb⟩, hfin⟩, -⟩ :=
    SemifreeModule.isCoherent_and_mapSupport_subset_of_isPerfect
      (isCoherent_self_of_subsingleton hR) (F := M) hM.isPerfect
  have key (n : ℤ) (hn : n < 0) :
      ∃ a ∈ Module.annihilator R.1.zeroHomology (M.toDGModule.homology n), a ∉ p := by
    have := (hasFiniteHomology_iff_finite n).1 (hfin n)
    have := (homologyVanishes_iff_subsingleton n).1 (h₁ n hn)
    have h := SemifreeModule.isSemilinearBaseChange_baseChangeHomology hflat M n
    exact h.exists_mem_annihilator p hloc
  choose! a ha hap using key
  refine ⟨∏ n ∈ Finset.Ico b 0, a n, fun h => ?_, fun S φ hφ hu n hn =>
    (homologyVanishes_iff_subsingleton n).2 ?_⟩
  · obtain ⟨n, hn, h⟩ := Ideal.IsPrime.prod_mem_iff.1 h
    exact hap n (Finset.mem_Ico.1 hn).2 h
  have h' := SemifreeModule.isSemilinearBaseChange_baseChangeHomology hφ M n
  refine h'.subsingleton_of_isUnit ?_ hu
  by_cases h : n < b
  · have := (homologyVanishes_iff_subsingleton n).1 (hb n (.inl h))
    exact Module.mem_annihilator.2 fun m => Subsingleton.elim _ _
  · exact Ideal.mem_of_dvd _ (Finset.dvd_prod_of_mem a (Finset.mem_Ico.2 ⟨not_lt.1 h, hn⟩))
      (ha n hn)

end SatakeTheory.MainEquivalence
