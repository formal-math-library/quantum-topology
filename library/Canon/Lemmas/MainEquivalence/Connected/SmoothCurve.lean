import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Smooth.Fiber

/-!
# Smooth affine curves

A Dedekind domain of finite type over an algebraically closed field is smooth if one of its
functions has derivative one: it is étale over the line by this function.

## Main results

* `SatakeTheory.MainEquivalence.smooth_of_derivation_eq_one`
-/

open KaehlerDifferential Polynomial

namespace SatakeTheory.MainEquivalence

/-- A derivation carries the square of an ideal to multiples of its elements. -/
theorem derivation_apply_mem_smul_top {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup M] [Module R M] [Module A M] (d : Derivation R A M) {m : Ideal A} {a : A}
    (ha : a ∈ m ^ 2) : d a ∈ m • (⊤ : Submodule A M) := by
  rw [pow_two] at ha
  refine Submodule.mul_induction_on ha (fun a ha b hb => ?_) fun a b ha hb => ?_
  · rw [d.leibniz]
    exact add_mem (Submodule.smul_mem_smul ha trivial) (Submodule.smul_mem_smul hb trivial)
  · rw [map_add]
    exact add_mem ha hb

variable {k A : Type*} [Field k] [IsAlgClosed k] [CommRing A] [Algebra k A]
  [Algebra.FiniteType k A]

/-- Modulo a maximal ideal every function is a constant. -/
theorem exists_sub_algebraMap_mem_of_isMaximal (m : Ideal A) [m.IsMaximal] (a : A) :
    ∃ c : k, a - algebraMap k A c ∈ m := by
  let := Ideal.Quotient.field m
  have : Module.Finite k (A ⧸ m) := finite_of_finite_type_of_isJacobsonRing k (A ⧸ m)
  obtain ⟨c, hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := A ⧸ m)).2
    (Ideal.Quotient.mk m a)
  exact ⟨c, Ideal.Quotient.eq.1 hc.symm⟩

variable [IsDedekindDomain A] {t : A} {δ : Derivation k A A}

/-- A function of derivative one is a local coordinate at every closed point. -/
theorem exists_span_sup_sq_eq (h : δ t = 1) (m : Ideal A) [m.IsMaximal] :
    ∃ c : k, Ideal.span {t - algebraMap k A c} ⊔ m ^ 2 = m := by
  obtain ⟨c, hc⟩ := exists_sub_algebraMap_mem_of_isMaximal (k := k) m t
  have hn : t - algebraMap k A c ∉ m ^ 2 := fun hs =>
    (Ideal.ne_top_iff_one m).1 (Ideal.IsMaximal.ne_top ‹_›) (by
      simpa [h] using derivation_apply_mem_smul_top δ hs)
  refine ⟨c, (Ideal.eq_prime_pow_of_succ_lt_of_le (P := m) (i := 1) ?_ ?_ ?_).trans (pow_one m)⟩
  · rintro rfl
    exact hn ((Ideal.mem_bot.1 hc).symm ▸ zero_mem _)
  · exact lt_of_le_of_ne le_sup_right fun he =>
      hn (he ▸ Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
  · simpa using ⟨hc, Ideal.pow_le_self two_ne_zero⟩

/-- **A Dedekind domain of finite type with a function of derivative one is smooth.** -/
theorem smooth_of_derivation_eq_one (h : δ t = 1) : Algebra.Smooth k A := by
  let : Algebra k[X] A := (aeval t).toAlgebra
  have : IsScalarTower k k[X] A := .of_algHom (aeval t)
  have ht : Transcendental k t := fun ht => by
    obtain ⟨c, rfl⟩ := minpoly.mem_range_of_degree_eq_one k t
      (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible ht.isIntegral))
    simp at h
  have : FaithfulSMul k[X] A := (faithfulSMul_iff_algebraMap_injective _ _).2
    (transcendental_iff_injective.1 ht)
  have : Algebra.FiniteType k[X] A := .of_restrictScalars_finiteType k _ _
  have : Algebra.FinitePresentation k[X] A := Algebra.FinitePresentation.of_finiteType.1 this
  have h0 (P : k[X]) : D k[X] A (aeval t P) = 0 := (D k[X] A).map_algebraMap P
  have : Algebra.FormallyUnramified k[X] A := by
    refine ⟨?_⟩
    by_contra hΩ
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal (Module.annihilator A Ω[A⁄k[X]])
      (mt Module.annihilator_eq_top_iff.1 hΩ)
    obtain ⟨c, hc⟩ := exists_span_sup_sq_eq h m
    have hD (a : A) : D k[X] A a ∈ m • (⊤ : Submodule A Ω[A⁄k[X]]) := by
      obtain ⟨e, he⟩ := exists_sub_algebraMap_mem_of_isMaximal (k := k) m a
      obtain ⟨y, hy, z, hz, he⟩ := Submodule.mem_sup.1 (hc.symm ▸ he)
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 hy
      have h1 := h0 (X - C c)
      have h2 := h0 (C e)
      simp only [map_sub, aeval_X, aeval_C] at h1 h2
      rw [← sub_add_cancel a (algebraMap k A e), ← he, map_add, map_add, h2, add_zero,
        Derivation.leibniz, map_sub, h1, smul_zero, zero_add]
      exact add_mem (Submodule.smul_mem_smul (hc.le (Ideal.mem_sup_left
        (Ideal.mem_span_singleton_self _))) trivial) (derivation_apply_mem_smul_top _ hz)
    obtain ⟨r, hr, hr'⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul m
      (⊤ : Submodule A Ω[A⁄k[X]]) Module.Finite.fg_top (by
        conv_lhs => rw [← span_range_derivation]
        exact Submodule.span_le.2 (Set.range_subset_iff.2 hD))
    refine (Ideal.ne_top_iff_one m).1 hm.ne_top ?_
    simpa using m.sub_mem (hle (Module.mem_annihilator.2 fun x => hr' x trivial)) hr
  have : Algebra.Etale k[X] A := .of_formallyUnramified_of_flat
  have : Algebra.Smooth k k[X] := ⟨.of_equiv (MvPolynomial.uniqueAlgEquiv k Unit), inferInstance⟩
  exact .comp k k[X] A

end SatakeTheory.MainEquivalence
