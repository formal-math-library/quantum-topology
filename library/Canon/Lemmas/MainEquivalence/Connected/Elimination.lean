import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Spectrum.Prime.Module
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Elimination

Homogeneous equations with coefficients in a ring `R` have a solution other than zero, over some
algebraically closed extension of a residue field, on a closed subset of the spectrum of `R`.

## Main results

* `MvPolynomial.isOpen_setOf_forall_eq_zero`
-/

open TensorProduct

namespace MvPolynomial

variable {R : Type*} [CommRing R]

/-- A polynomial over a residue field is a polynomial over the ring, divided by an element. -/
theorem exists_C_mul_eq_map {σ : Type*} (p : Ideal R) [p.IsPrime]
    (a : MvPolynomial σ p.ResidueField) :
    ∃ s ∉ p, ∃ b : MvPolynomial σ R,
      C (algebraMap R p.ResidueField s) * a = map (algebraMap R p.ResidueField) b := by
  induction a using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective (A := R ⧸ p) a
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hy : y ∉ p := fun h ↦ nonZeroDivisors.ne_zero hy (Ideal.Quotient.eq_zero_iff_mem.mpr h)
    refine ⟨y, hy, C x, ?_⟩
    have h0 : algebraMap R p.ResidueField y ≠ 0 := by simpa using hy
    rw [map_C, ← C_mul]
    exact congrArg C (mul_div_cancel₀ _ h0)
  | add a b ha hb =>
    obtain ⟨s, hs, a', ha⟩ := ha
    obtain ⟨t, ht, b', hb⟩ := hb
    refine ⟨s * t, fun h ↦ (‹p.IsPrime›.mem_or_mem h).elim hs ht, C t * a' + C s * b', ?_⟩
    simp only [_root_.map_add, _root_.map_mul, ← ha, ← hb, map_C]
    ring
  | mul_X a i ha =>
    obtain ⟨s, hs, a', ha⟩ := ha
    exact ⟨s, hs, a' * X i, by rw [_root_.map_mul, ← ha, map_X, mul_assoc]⟩

/-- An element of the extension of an ideal to a residue field comes from the ideal, up to an
element of the ring. -/
theorem exists_C_mul_eq_map_of_mem {σ : Type*} (p : Ideal R) [p.IsPrime]
    {I : Ideal (MvPolynomial σ R)} {a : MvPolynomial σ p.ResidueField}
    (ha : a ∈ I.map (map (algebraMap R p.ResidueField))) :
    ∃ s ∉ p, ∃ b ∈ I,
      C (algebraMap R p.ResidueField s) * a = map (algebraMap R p.ResidueField) b := by
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨b, hb, rfl⟩ := ha
    exact ⟨1, p.one_notMem, b, hb, by simp⟩
  | zero => exact ⟨1, p.one_notMem, 0, I.zero_mem, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨s, hs, a', ha', ha⟩ := ha
    obtain ⟨t, ht, b', hb', hb⟩ := hb
    refine ⟨s * t, fun h ↦ (‹p.IsPrime›.mem_or_mem h).elim hs ht, C t * a' + C s * b',
      I.add_mem (I.mul_mem_left _ ha') (I.mul_mem_left _ hb'), ?_⟩
    simp only [_root_.map_add, _root_.map_mul, ← ha, ← hb, map_C]
    ring
  | smul c a _ ha =>
    obtain ⟨s, hs, a', ha', ha⟩ := ha
    obtain ⟨t, ht, c', hc⟩ := exists_C_mul_eq_map p c
    refine ⟨s * t, fun h ↦ (‹p.IsPrime›.mem_or_mem h).elim hs ht, c' * a',
      I.mul_mem_left _ ha', ?_⟩
    simp only [_root_.map_mul, ← ha, ← hc, smul_eq_mul]
    ring

variable {n : ℕ} {ι : Type*}

attribute [local instance] MvPolynomial.gradedAlgebra

/-- If homogeneous equations have only the solution zero at a prime, then a multiple of every
monomial of large degree is a combination of the equations. -/
theorem exists_mul_X_pow_mem (F : ι → MvPolynomial (Fin n) R) {d : ι → ℕ}
    (hF : ∀ i, (F i).IsHomogeneous (d i)) (p : PrimeSpectrum R)
    (hp : ∀ v : Fin n → AlgebraicClosure p.asIdeal.ResidueField,
      (∀ i, aeval v (F i) = 0) → v = 0) :
    ∃ s ∉ p.asIdeal, ∃ N : ℕ, ∀ j, C s * X j ^ N ∈ Ideal.span (Set.range F) := by
  set κ := p.asIdeal.ResidueField
  set φ : MvPolynomial (Fin n) R →+* MvPolynomial (Fin n) κ := map (algebraMap R κ) with hφ
  set I := Ideal.span (Set.range F) with hI
  have hIh : I.IsHomogeneous (homogeneousSubmodule (Fin n) R) :=
    Ideal.homogeneous_span _ _ (by rintro _ ⟨i, rfl⟩; exact ⟨d i, hF i⟩)
  have hJ : idealOfVars (Fin n) κ ≤ (I.map φ).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := AlgebraicClosure κ), Ideal.span_le]
    rintro _ ⟨j, rfl⟩ v hv
    have : v = 0 := hp v fun i ↦ by
      have := hv (φ (F i)) (Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨i, rfl⟩))
      rwa [hφ, aeval_map_algebraMap] at this
    simp [this]
  obtain ⟨N, hN⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hJ (idealOfVars_fg _ _)
  let S := homogeneousSubmodule (Fin n) R N
  let q := (I.restrictScalars R).mkQ.submoduleMap S
  have hq : Function.Surjective q := LinearMap.submoduleMap_surjective _ _
  have hq0 (f : S) : q f = 0 ↔ (f : MvPolynomial (Fin n) R) ∈ I := by
    rw [Subtype.ext_iff]
    exact Submodule.Quotient.mk_eq_zero _
  have hS : Module.Finite R S := Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg _ _ N)
  have : Module.Finite R (S.map (I.restrictScalars R).mkQ) := .of_surjective q hq
  have h0 (h : S) (hh : ∀ e, coeff e h.1 ∈ p.asIdeal) : (1 : κ) ⊗ₜ[R] q h = 0 := by
    have : h = ∑ e ∈ h.1.support.attach, coeff e.1 h.1 •
        (⟨monomial e.1 1, isHomogeneous_monomial _
          ((h.2.degree_eq_sum_deg_support e.2).symm ▸ rfl)⟩ : S) := by
      refine Subtype.ext ?_
      rw [AddSubmonoidClass.coe_finsetSum]
      conv_lhs => rw [← support_sum_monomial_coeff h.1, ← Finset.sum_attach]
      exact Finset.sum_congr rfl fun e _ ↦ by simp [smul_monomial]
    rw [this, map_sum, tmul_sum]
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    rw [_root_.map_smul, ← smul_tmul, Algebra.smul_def, mul_one,
      Ideal.algebraMap_residueField_eq_zero.mpr (hh e), zero_tmul]
  have hM : p ∉ Module.support R (S.map (I.restrictScalars R).mkQ) := by
    rw [Module.mem_support_iff_nontrivial_residueField_tensorProduct,
      not_nontrivial_iff_subsingleton]
    refine subsingleton_of_forall_eq 0 fun x ↦ ?_
    induction x with
    | zero => rfl
    | add x y hx hy => rw [hx, hy, add_zero]
    | tmul a m =>
      obtain ⟨f, rfl⟩ := hq m
      obtain ⟨s, hs, b, hb, h⟩ := exists_C_mul_eq_map_of_mem p.asIdeal
        (hN ((mem_pow_idealOfVars_iff' N (φ f)).mpr fun e he ↦ by
          rw [hφ, coeff_map, f.2.coeff_eq_zero he.ne, map_zero]))
      have hs0 : algebraMap R κ s ≠ 0 := by simpa [κ] using hs
      let b' : S := ⟨homogeneousComponent N b, homogeneousComponent_isHomogeneous _ _⟩
      have := h0 (s • f - b') fun e ↦ by
        change coeff e (s • f.1 - homogeneousComponent N b) ∈ p.asIdeal
        rw [coeff_sub, coeff_smul, coeff_homogeneousComponent, smul_eq_mul]
        split_ifs with he
        · rw [← Ideal.algebraMap_residueField_eq_zero, map_sub, _root_.map_mul, sub_eq_zero]
          have := congrArg (coeff e) h
          rwa [coeff_C_mul, hφ, coeff_map, coeff_map] at this
        · rw [f.2.coeff_eq_zero he, mul_zero, sub_zero]
          exact zero_mem _
      rw [map_sub, _root_.map_smul, (hq0 b').mpr (homogeneousComponent_mem_of_mem hIh hb N),
        sub_zero, ← smul_tmul, Algebra.smul_def, mul_one] at this
      rw [← inv_mul_cancel_right₀ hs0 a, ← smul_eq_mul, ← smul_tmul', this, smul_zero]
  rw [Module.mem_support_iff_of_finite, SetLike.not_le_iff_exists] at hM
  obtain ⟨s, hs, hsp⟩ := hM
  refine ⟨s, hsp, N, fun j ↦ ?_⟩
  have := Module.mem_annihilator.mp hs (q ⟨X j ^ N, isHomogeneous_X_pow j N⟩)
  rwa [← _root_.map_smul, hq0, Submodule.coe_smul, smul_eq_C_mul] at this

/-- **Elimination**: homogeneous equations with coefficients in a ring have only the solution zero
on an open subset of the spectrum. -/
theorem isOpen_setOf_forall_eq_zero (F : ι → MvPolynomial (Fin n) R) {d : ι → ℕ}
    (hF : ∀ i, (F i).IsHomogeneous (d i)) :
    IsOpen {p : PrimeSpectrum R | ∀ v : Fin n → AlgebraicClosure p.asIdeal.ResidueField,
      (∀ i, aeval v (F i) = 0) → v = 0} := by
  refine isOpen_iff_forall_mem_open.mpr fun p hp ↦ ?_
  obtain ⟨s, hs, N, h⟩ := exists_mul_X_pow_mem F hF p hp
  refine ⟨PrimeSpectrum.basicOpen s, fun q hq v hv ↦ funext fun j ↦ ?_,
    (PrimeSpectrum.basicOpen s).isOpen, hs⟩
  have : Ideal.span (Set.range F) ≤ RingHom.ker (aeval (R := R) v) := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact hv i
  have := this (h j)
  rw [RingHom.mem_ker, _root_.map_mul, map_pow, aeval_X, aeval_C, mul_eq_zero] at this
  refine eq_zero_of_pow_eq_zero (n := N) (this.resolve_left fun h0 ↦ hq ?_)
  rw [IsScalarTower.algebraMap_apply R q.asIdeal.ResidueField] at h0
  simpa using h0

end MvPolynomial
