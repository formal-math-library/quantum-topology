import Canon.Lemmas.RingTheory.RegularLocal.UniqueFactorization
import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Lines on affine spaces over smooth algebras

The local rings of a smooth algebra over a field are factorial, and so are the polynomials over
them. So an invertible module over the polynomials over a smooth algebra has a generator near each
point of this algebra.

## Main results

* `MvPolynomial.exists_smul_mem_span_singleton`
-/

open TensorProduct

universe u

namespace MvPolynomial

/-- **Invertible modules over polynomials over a smooth algebra** have a generator near each point
of this algebra. -/
theorem exists_smul_mem_span_singleton (k : Type*) {R : Type u} {σ : Type*} [Field k] [CommRing R]
    [IsDomain R] [Algebra k R] [Algebra.Smooth k R] (p : Ideal R) [p.IsPrime] (M : Type*)
    [AddCommGroup M] [Module (MvPolynomial σ R) M] [Module.Invertible (MvPolynomial σ R) M] :
    ∃ m : M, ∃ g ∉ p, ∀ y : M,
      (C g : MvPolynomial σ R) • y ∈ Submodule.span (MvPolynomial σ R) {m} := by
  let S := p.primeCompl.map (C (σ := σ))
  let := algebraMvPolynomial (R := R) (S := Localization.AtPrime p) (σ := σ)
  let B := MvPolynomial σ (Localization.AtPrime p)
  have : UniqueFactorizationMonoid (Localization.AtPrime p) :=
    Algebra.Smooth.uniqueFactorizationMonoid_atPrime k R p
  have : IsLocalization S B := isLocalization _ _
  obtain ⟨e⟩ := Module.Invertible.free_iff_linearEquiv.1
    (inferInstance : Module.Free B (B ⊗[MvPolynomial σ R] M))
  let f := TensorProduct.mk (MvPolynomial σ R) B M 1
  have : IsLocalizedModule S f :=
    (isLocalizedModule_iff_isBaseChange S B f).2 (TensorProduct.isBaseChange _ _ _)
  obtain ⟨⟨m, t⟩, hm⟩ := IsLocalizedModule.surj S f (e.symm 1)
  have hy (y : M) :
      ∃ g ∉ p, (C g : MvPolynomial σ R) • y ∈ Submodule.span (MvPolynomial σ R) {m} := by
    obtain ⟨⟨a, t'⟩, ha⟩ := IsLocalization.surj S (e (f y))
    have h₁ : (t' : MvPolynomial σ R) • f y = a • e.symm 1 := e.injective <| by
      rw [← algebraMap_smul B (t' : MvPolynomial σ R), ← algebraMap_smul B a, map_smul, map_smul,
        e.apply_symm_apply, smul_eq_mul, smul_eq_mul, mul_one, mul_comm, ha]
    have h : f ((t' * t : S) • y) = f (a • m) := by
      rw [Submonoid.smul_def, map_smul, map_smul, ← hm, Submonoid.coe_mul, mul_comm, mul_smul, h₁]
      exact smul_comm _ _ _
    obtain ⟨c, hc⟩ := (IsLocalizedModule.eq_iff_exists S f).1 h
    obtain ⟨g, hg, hgc⟩ := (c * (t' * t)).2
    refine ⟨g, hg, Submodule.mem_span_singleton.2 ⟨c * a, ?_⟩⟩
    rw [show (C g : MvPolynomial σ R) = _ from hgc, mul_smul]
    exact hc.symm.trans (smul_smul c _ y)
  obtain ⟨T, hT⟩ := Module.Finite.fg_top (R := MvPolynomial σ R) (M := M)
  choose g hg hgm using hy
  refine ⟨m, ∏ y ∈ T, g y, fun h ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨y, -, hy⟩ := (Ideal.IsPrime.prod_mem_iff).1 h
    exact hg y hy
  · have hy : y ∈ Submodule.span (MvPolynomial σ R) T := hT ▸ trivial
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem g hy
      rw [hc, mul_comm, map_mul, mul_smul]
      exact Submodule.smul_mem _ _ (hgm y)
    | zero => rw [smul_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [smul_add]; exact add_mem hx hy
    | smul a y _ hy => rw [smul_comm]; exact Submodule.smul_mem _ _ hy

end MvPolynomial
