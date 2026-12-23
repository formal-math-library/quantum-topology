import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Smooth.StandardSmoothOfFree
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus

/-!
# Relative dimension from the tangent spaces at the rational points

A formally smooth algebra of finite type over an algebraically closed field all of whose spaces
of point derivations have dimension `g` is smooth of relative dimension `g`.

## Main results

* `Algebra.finrank_derivation_eq_rankAtStalk`: the point derivations at a rational point are
  counted by the rank of the differentials there.
* `Algebra.exists_isStandardSmoothOfRelativeDimension_of_tangent`: the standard smooth
  neighbourhoods.
* `AlgebraicGeometry.smoothOfRelativeDimension_of_tangent`: the spectrum is smooth of relative
  dimension `g`.
-/

universe u

open CategoryTheory
open scoped TensorProduct

namespace Algebra

variable {k : Type u} [Field k] {B : Type u} [CommRing B] [Algebra k B]

/-- The point derivations at a rational point are counted by the rank of the differentials at
that point. -/
theorem finrank_derivation_eq_rankAtStalk [Algebra.FiniteType k B] [Algebra.FormallySmooth k B]
    [Algebra B k] [IsScalarTower k B k] (p : PrimeSpectrum k) :
    Module.finrank k (Derivation k B k) =
      Module.rankAtStalk Ω[B⁄k] (p.comap (algebraMap B k)) := by
  rw [← Module.rankAtStalk_baseChange, Module.rankAtStalk_eq_finrank_of_free, Pi.natCast_apply,
    Nat.cast_id]
  have hsurj : Function.Surjective (algebraMap B k) := fun c ↦
    ⟨algebraMap k B c, (IsScalarTower.algebraMap_apply k B k c).symm⟩
  let e : (Ω[B⁄k] →ₗ[B] k) ≃ₗ[B] Derivation k B k := KaehlerDifferential.linearMapEquivDerivation k B
  let f : Derivation k B k ≃ₗ[k] (Ω[B⁄k] →ₗ[B] k) :=
    { e.symm with
      map_smul' := fun c D ↦ by
        obtain ⟨b, rfl⟩ := hsurj c
        change e.symm (algebraMap B k b • D) = algebraMap B k b • e.symm D
        rw [algebraMap_smul, algebraMap_smul, map_smul] }
  exact (f.trans (LinearMap.liftBaseChangeEquiv k)).finrank_eq.trans Subspace.dual_finrank_eq

variable [IsAlgClosed k]

/-- A formally smooth algebra of finite type over an algebraically closed field whose point
derivations have dimension `g` is standard smooth of relative dimension `g` near every prime. -/
theorem exists_isStandardSmoothOfRelativeDimension_of_tangent [Algebra.FiniteType k B]
    [Algebra.FormallySmooth k B] (g : ℕ)
    (h : ∀ [Algebra B k] [IsScalarTower k B k], Module.finrank k (Derivation k B k) = g)
    (p : Ideal B) [p.IsPrime] :
    ∃ f ∉ p, IsStandardSmoothOfRelativeDimension g k (Localization.Away f) := by
  have : FinitePresentation k B := FinitePresentation.of_finiteType.1 ‹_›
  have : Smooth k B := ⟨inferInstance, inferInstance⟩
  obtain ⟨f, hfp, hstd⟩ := IsSmoothAt.exists_notMem_isStandardSmooth k p
  refine ⟨f, hfp, ?_⟩
  have hconst : ∀ q : PrimeSpectrum B, Module.rankAtStalk Ω[B⁄k] q = g := fun q ↦ by
    obtain ⟨m, hm, hqm⟩ := q.asIdeal.exists_le_maximal q.2.ne_top
    rw [Module.rankAtStalk_eq_of_le_of_finite_of_flat Ω[B⁄k] (show q ≤ ⟨m, hm.isPrime⟩ from hqm)]
    let _ : Field (B ⧸ m) := Ideal.Quotient.field m
    have := finite_of_finite_type_of_isJacobsonRing k (B ⧸ m)
    let ε := AlgEquiv.ofBijective (Algebra.ofId k (B ⧸ m))
      (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := B ⧸ m))
    let χ : B →ₐ[k] k := ε.symm.toAlgHom.comp (Ideal.Quotient.mkₐ k m)
    let := χ.toRingHom.toAlgebra
    have : IsScalarTower k B k := .of_algebraMap_eq fun c ↦ (χ.commutes c).symm
    rw [← h, finrank_derivation_eq_rankAtStalk (default : PrimeSpectrum k)]
    congr 1
    refine PrimeSpectrum.ext (Ideal.ext fun b ↦ ?_)
    change b ∈ m ↔ χ b ∈ (default : PrimeSpectrum k).asIdeal
    rw [show (default : PrimeSpectrum k).asIdeal = ⊥ from
      (Ideal.eq_bot_or_top _).resolve_right (default : PrimeSpectrum k).2.ne_top, Ideal.mem_bot]
    change b ∈ m ↔ ε.symm (Ideal.Quotient.mk m b) = 0
    rw [map_eq_zero_iff _ ε.symm.injective, Ideal.Quotient.eq_zero_iff_mem]
  let q : PrimeSpectrum (Localization.Away f) :=
    ⟨p.map (algebraMap B (Localization.Away f)), IsLocalization.isPrime_of_isPrime_disjoint
      (.powers f) _ p ‹_› ((Ideal.disjoint_powers_iff_notMem_of_isPrime f).2 hfp)⟩
  have hnt : Nontrivial (Localization.Away f) :=
    ⟨⟨0, 1, fun e ↦ q.2.ne_top ((Ideal.eq_top_iff_one _).2 (e ▸ zero_mem _))⟩⟩
  rw [IsStandardSmoothOfRelativeDimension.iff_of_isStandardSmooth,
    ← Module.finrank_eq_rank, Nat.cast_inj]
  have hr : Module.rankAtStalk Ω[Localization.Away f⁄k] q =
      Module.finrank (Localization.Away f) Ω[Localization.Away f⁄k] := by
    rw [Module.rankAtStalk_eq_finrank_of_free]
    rfl
  rw [← hr, Module.rankAtStalk_isBaseChange (KaehlerDifferential.isBaseChange_of_formallyEtale
    k B (Localization.Away f)), hconst]

end Algebra

namespace AlgebraicGeometry

variable {k : Type u} [Field k] [IsAlgClosed k] {B : Type u} [CommRing B] [Algebra k B]

/-- The spectrum of a formally smooth algebra of finite type over an algebraically closed field
whose point derivations have dimension `g` is smooth of relative dimension `g`. -/
theorem smoothOfRelativeDimension_of_tangent [Algebra.FiniteType k B] [Algebra.FormallySmooth k B]
    (g : ℕ)
    (h : ∀ [Algebra B k] [IsScalarTower k B k], Module.finrank k (Derivation k B k) = g) :
    SmoothOfRelativeDimension g (Spec.map (CommRingCat.ofHom (algebraMap k B))) := by
  rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension g)]
  choose f hf hstd using fun p : PrimeSpectrum B ↦
    Algebra.exists_isStandardSmoothOfRelativeDimension_of_tangent g h p.asIdeal
  refine ⟨Set.range f, ?_, ?_⟩
  · rw [← PrimeSpectrum.iSup_basicOpen_eq_top_iff, TopologicalSpace.Opens.ext_iff]
    refine Set.eq_univ_of_forall fun p ↦ ?_
    simp only [TopologicalSpace.Opens.iSup_mk, TopologicalSpace.Opens.coe_mk, Set.mem_iUnion]
    exact ⟨p, hf p⟩
  · rintro _ ⟨p, rfl⟩
    change RingHom.IsStandardSmoothOfRelativeDimension g
      ((algebraMap B (Localization.Away (f p))).comp (algebraMap k B))
    rw [← IsScalarTower.algebraMap_eq, RingHom.isStandardSmoothOfRelativeDimension_algebraMap]
    exact hstd p

end AlgebraicGeometry
