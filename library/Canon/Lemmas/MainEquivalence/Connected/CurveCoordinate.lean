/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MainEquivalence.SmoothLifts.Derivations
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.GroupTheory.CosetCover
import Mathlib.NumberTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.Etale.Locus
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Smooth.Fiber
import Mathlib.RingTheory.Unramified.LocalRing

/-!
# A coordinate near two points of an affine curve

Let `O` be a Dedekind domain of finite type over an algebraically closed field. A function which is
not constant to first order at two given points is an étale coordinate near both. So after
localisation there is a derivation along which its derivative is one.

## Main results

* `MainEquivalence.isEtaleAt_of_notMem_sq`: étale coordinates;
* `MainEquivalence.exists_derivation_of_isDedekindDomain`: the derivation near two points.
-/

universe u

open Polynomial

namespace MainEquivalence

/-- **A coordinate is étale** at the points at which it is not constant to first order. -/
theorem isEtaleAt_of_notMem_sq {k O : Type*} [Field k] [CommRing O] [IsDedekindDomain O]
    [Algebra k O] [Algebra.FiniteType k O] [Algebra k[X] O] [IsScalarTower k k[X] O] [FaithfulSMul k[X] O]
    (y : O →ₐ[k] k) [(RingHom.ker y).IsMaximal] (hy : RingHom.ker y ≠ ⊥)
    (ht : algebraMap k[X] O X - algebraMap k O (y (algebraMap k[X] O X)) ∉ RingHom.ker y ^ 2) :
    Algebra.IsEtaleAt k[X] (RingHom.ker y) := by
  have : Algebra.FiniteType k[X] O := .of_restrictScalars_finiteType k _ _
  have : Algebra.FinitePresentation k[X] O := Algebra.FinitePresentation.of_finiteType.1 ‹_›
  have hc (c : k) : y (algebraMap k O c) = c := y.commutes c
  have : Algebra.IsUnramifiedAt k[X] (RingHom.ker y) := by
    let p := (RingHom.ker y).under k[X]
    let := Localization.AtPrime.algebraOfLiesOver p (RingHom.ker y)
    refine (Algebra.isUnramifiedAt_iff_map_eq k[X] p (RingHom.ker y)).2 ⟨⟨fun x => ?_⟩, ?_⟩
    · obtain ⟨o, rfl⟩ := (RingHom.ker y).algebraMap_residueField_surjective x
      have ho : algebraMap O (RingHom.ker y).ResidueField (algebraMap k O (y o)) =
          algebraMap O (RingHom.ker y).ResidueField o := by
        rw [← sub_eq_zero, ← map_sub, Ideal.algebraMap_residueField_eq_zero, RingHom.mem_ker,
          map_sub, hc, sub_self]
      rw [← ho, IsScalarTower.algebraMap_apply k k[X] O, ← IsScalarTower.algebraMap_apply k[X] O,
        IsScalarTower.algebraMap_apply k[X] p.ResidueField]
      exact isSeparable_algebraMap _
    · rw [← Ideal.IsDedekindDomain.ramificationIdx'_eq_one_iff hy Ideal.map_comap_le, ← not_ne_iff,
        Ideal.ramificationIdx'_ne_one_iff Ideal.map_comap_le]
      intro h
      rw [IsScalarTower.algebraMap_apply k k[X] O, ← map_sub] at ht
      refine ht (h (Ideal.mem_map_of_mem _ (Ideal.mem_comap.2 ?_)))
      rw [RingHom.mem_ker, map_sub, ← IsScalarTower.algebraMap_apply, map_sub, hc, sub_self]
  exact .of_isUnramifiedAt_of_flat _

/-- A function that is not constant to first order at given points. -/
theorem exists_sub_notMem_sq {k O ι : Type*} [Field k] [Infinite k] [CommRing O]
    [IsDedekindDomain O] [Algebra k O] [Finite ι] {y : ι → O →ₐ[k] k} (hy : ∀ i, RingHom.ker (y i) ≠ ⊥) :
    ∃ t : O, ∀ i, t - algebraMap k O (y i t) ∉ RingHom.ker (y i) ^ 2 := by
  by_contra! h
  let V (i : ι) : Submodule k O := ((RingHom.ker (y i) ^ 2).restrictScalars k).comap
    (LinearMap.id - Algebra.linearMap k O ∘ₗ (y i).toLinearMap)
  obtain ⟨i, hi⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ (p := V)
    (Set.eq_univ_of_forall fun t => Set.mem_iUnion.2 (h t))
  obtain ⟨t, ht, ht'⟩ := Ideal.exists_mem_pow_notMem_pow_succ (RingHom.ker (y i)) (hy i)
    (RingHom.ker_ne_top _) 1
  have h₁ : t ∈ V i := hi ▸ Submodule.mem_top
  rw [pow_one, RingHom.mem_ker] at ht
  refine ht' ?_
  simpa [V, ht] using h₁

/-- **A coordinate near two points**, and its derivation. -/
theorem exists_derivation_of_isDedekindDomain {k O : Type u} [Field k] [IsAlgClosed k] [CommRing O]
    [IsDedekindDomain O] [Algebra k O] [Algebra.FiniteType k O] {I : Ideal O}
    {y : Fin 2 → O →ₐ[k] k} (hy : ∀ i, RingHom.ker (y i) ≠ ⊥) (hI : ∀ i, ¬ I ≤ RingHom.ker (y i)) :
    ∃ (S : Type u) (_ : CommRing S) (_ : IsDedekindDomain S) (_ : Algebra k S)
      (_ : Algebra.FiniteType k S) (t : S) (δ : Derivation k S S) (f : O →ₐ[k] S)
      (y' : Fin 2 → S →ₐ[k] k), δ t = 1 ∧ I.map f = ⊤ ∧ ∀ i, (y' i).comp f = y i := by
  obtain ⟨t, ht⟩ := exists_sub_notMem_sq hy
  let _ : Algebra k[X] O := (aeval (R := k) t).toRingHom.toAlgebra
  have hX : algebraMap k[X] O X = t := aeval_X t
  have : IsScalarTower k k[X] O := .of_algebraMap_eq fun c => (aeval_C t c).symm
  have : FaithfulSMul k[X] O := by
    refine (faithfulSMul_iff_algebraMap_injective _ _).2
      (transcendental_iff_injective.1 fun h => ?_)
    obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one k t
      (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible h.isIntegral))
    refine ht 0 ?_
    rw [← hc, AlgHom.commutes, Algebra.algebraMap_self_apply, sub_self]
    exact zero_mem _
  have : Algebra.FiniteType k[X] O := .of_restrictScalars_finiteType k _ _
  have : Algebra.FinitePresentation k[X] O := Algebra.FinitePresentation.of_finiteType.1 ‹_›
  have hm (i) : (RingHom.ker (y i)).IsMaximal := RingHom.ker_isMaximal_of_surjective _
    fun c => ⟨algebraMap k O c, (y i).commutes c⟩
  obtain ⟨J, hJ⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).1
    (Algebra.isOpen_etaleLocus (R := k[X]) (A := O)).isClosed_compl
  have hJ' (i) : ¬ I * J ≤ RingHom.ker (y i) := fun h => by
    refine ((hm i).isPrime.mul_le.1 h).elim (hI i) fun h => ?_
    have h₁ : (⟨RingHom.ker (y i), (hm i).isPrime⟩ : PrimeSpectrum O) ∈
        (Algebra.etaleLocus k[X] O)ᶜ := hJ ▸ h
    exact h₁ (isEtaleAt_of_notMem_sq (y i) (hy i) (hX ▸ ht i))
  obtain ⟨s, hs, hs'⟩ := Set.not_subset.1 (mt (Ideal.subset_union_prime (s := Finset.univ)
    (f := fun i => RingHom.ker (y i)) 0 0 fun i _ _ _ => (hm i).isPrime).1
    (not_exists.2 fun i h => hJ' i h.2))
  have hs₀ (i) : y i s ≠ 0 := fun h => hs' (Set.mem_iUnion₂.2 ⟨i, Finset.mem_univ i, h⟩)
  have hs₁ : Submonoid.powers s ≤ nonZeroDivisors O :=
    powers_le_nonZeroDivisors_of_noZeroDivisors fun h => hs₀ 0 (h ▸ map_zero _)
  have hs₂ (i) (x : Submonoid.powers s) : IsUnit (y i x) := by
    obtain ⟨-, n, rfl⟩ := x
    rw [map_pow]
    exact (hs₀ i).isUnit.pow n
  let S := Localization.Away s
  have : Algebra.Etale k[X] S := by
    refine Algebra.basicOpen_subset_etaleLocus_iff_etale.1 fun p hp => ?_
    by_contra h
    have h₁ : p ∈ PrimeSpectrum.zeroLocus (J : Set O) := hJ ▸ h
    exact hp (h₁ (Ideal.mul_le_right hs))
  have : IsScalarTower k k[X] S := .to₁₂₄ k k[X] O S
  obtain ⟨δ, hδ⟩ := (mkDerivation k (1 : S)).exists_extension (B := S)
  have : IsDomain S := IsLocalization.isDomain_of_le_nonZeroDivisors (M := .powers s) S hs₁
  refine ⟨S, inferInstance, IsLocalization.isDedekindDomain O hs₁ S, inferInstance, inferInstance,
    algebraMap k[X] S X, δ, IsScalarTower.toAlgHom k O S,
    fun i => IsLocalization.liftAlgHom (hs₂ i), by rw [hδ, mkDerivation_X], ?_,
    fun i => AlgHom.ext fun x => IsLocalization.lift_eq _ _⟩
  exact Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ (Ideal.mul_le_left hs))
    (IsLocalization.Away.algebraMap_isUnit s)

end MainEquivalence
