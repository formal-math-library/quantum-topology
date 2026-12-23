import Canon.Lemmas.FurtherProofs.LoopAtlas.Discs
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.LaurentSeries

/-!
# Zeros of transcendental elements

Let `k` be an algebraically closed field of characteristic zero. A transcendental element of an
extension of `k` has a zero: a map of a subring to Laurent series that carries it to a power series
without constant term. Finitely many given elements lie in the subring.

## Main results

* `MainEquivalence.exists_laurentSeries_of_finite`: fields of functions of curves.
* `MainEquivalence.exists_zero_of_transcendental`: **the zero.**
-/

noncomputable section

universe u

open Polynomial IsDedekindDomain
open scoped PowerSeries LaurentSeries

namespace MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]

/-- A finite extension of a field of rational functions embeds into Laurent series, and the variable
goes to a power series without constant term. -/
theorem exists_laurentSeries_of_finite (K M : Type u) [Field K] [Algebra k[X] K]
    [IsFractionRing k[X] K] [Field M] [Algebra k M] [Algebra k[X] M] [IsScalarTower k k[X] M]
    [Algebra K M] [IsScalarTower k[X] K M] [Module.Finite K M] :
    ∃ (ψ : M →ₐ[k] k⸨X⸩) (b : k⟦X⟧),
      ψ (algebraMap k[X] M X) = b ∧ b ≠ 0 ∧ PowerSeries.X ∣ b := by
  let O := integralClosure k[X] M
  have : CharZero K := charZero_of_injective_algebraMap (IsFractionRing.injective k[X] K)
  have : IsDedekindDomain O := integralClosure.isDedekindDomain k[X] K M
  have : Module.Finite k[X] O := IsIntegralClosure.finite k[X] K M O
  have : Algebra.FiniteType k O := Algebra.FiniteType.trans (S := k[X]) inferInstance inferInstance
  have : IsFractionRing O M := integralClosure.isFractionRing_of_finite_extension K M
  have hinj : Function.Injective (algebraMap k[X] O) := fun x y h =>
    IsFractionRing.injective k[X] K ((algebraMap K M).injective (by
      rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
      exact congrArg (algebraMap O M) h))
  have hint : (algebraMap k[X] O).IsIntegral :=
    algebraMap_isIntegral_iff.2 (IsIntegralClosure.isIntegral_algebra k[X] M)
  have := hint.isLocalHom hinj
  obtain ⟨n, hn, hxn⟩ := exists_max_ideal_of_mem_nonunits
    (mt (isUnit_of_map_unit (algebraMap k[X] O) X) Polynomial.not_isUnit_X)
  let v : HeightOneSpectrum O := ⟨n, hn.isPrime, fun h => X_ne_zero (R := k) (hinj (by
    rw [map_zero]
    simpa [h] using hxn))⟩
  obtain ⟨φ, hφ⟩ := exists_expansion (k := k) v
  have hφi : Function.Injective φ := (injective_iff_map_eq_zero φ).2 fun x hx => by
    rw [← Ideal.mem_bot, ← Ideal.iInf_pow_eq_bot_of_isDomain n hn.ne_top, Submodule.mem_iInf]
    exact fun i => (hφ i _).1 (hx ▸ dvd_zero _)
  have hφ' : Function.Injective ((LaurentSeries.ofPowerSeriesAlgHom k k).comp φ) :=
    HahnSeries.ofPowerSeries_injective.comp hφi
  exact ⟨IsFractionRing.liftAlgHom hφ', φ (algebraMap k[X] O X),
    IsFractionRing.lift_algebraMap hφ' (algebraMap k[X] O X),
    (map_ne_zero_iff φ hφi).2 ((map_ne_zero_iff _ hinj).2 X_ne_zero),
    pow_one (PowerSeries.X : k⟦X⟧) ▸ (hφ 1 _).2 ((pow_one n).symm ▸ hxn)⟩

/-- **A transcendental element has a zero** in Laurent series, at which finitely many given elements
have values. -/
theorem exists_zero_of_transcendental {K : Type u} [Field K] [Algebra k K] {t : K}
    (ht : Transcendental k t) {s : Set K} (hs : s.Finite) :
    ∃ (R : Subalgebra k K) (χ : R →ₐ[k] k⸨X⸩) (b : k⟦X⟧) (h : t ∈ R), s ⊆ R ∧
      χ ⟨t, h⟩ = b ∧ b ≠ 0 ∧ PowerSeries.X ∣ b := by
  let _ : Algebra k[X] K := (aeval t).toAlgebra
  have : FaithfulSMul k[X] K :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (transcendental_iff_injective.1 ht)
  have : IsScalarTower k k[X] K := .of_algebraMap_eq' (aeval t).comp_algebraMap.symm
  let F := FractionRing k[X]
  let _ : Algebra F K := FractionRing.liftAlgebra k[X] K
  have : IsScalarTower k F K := .to₁₃₄ k k[X] F K
  let R := Algebra.adjoin F s
  have : Algebra.FiniteType F R := R.fg_iff_finiteType.1 (Subalgebra.fg_def.2 ⟨s, hs, rfl⟩)
  obtain ⟨m, hm⟩ := Ideal.exists_maximal R
  let _ := Ideal.Quotient.field m
  have : Module.Finite F (R ⧸ m) := finite_of_finite_type_of_isJacobsonRing F (R ⧸ m)
  obtain ⟨ψ, b, hψ, hb⟩ := exists_laurentSeries_of_finite (k := k) F (R ⧸ m)
  have hX : ((algebraMap k[X] R X : R) : K) = t := aeval_X t
  exact ⟨R.restrictScalars k, ψ.comp (Ideal.Quotient.mkₐ k m), b, hX ▸ (algebraMap k[X] R X).2,
    Algebra.subset_adjoin, (congrArg (fun x => ψ (Ideal.Quotient.mk m x))
      (Subtype.ext hX.symm)).trans hψ, hb⟩

end MainEquivalence
