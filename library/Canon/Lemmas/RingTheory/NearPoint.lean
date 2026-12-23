/-
Linear maps that are bijective at a point are bijective near this point.
-/
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Support

/-!
# Linear maps near a point

A map of a commutative ring to a field is a point of its spectrum.  A finite module whose fibre at a
point vanishes is killed by a function that does not vanish there, and a map of a finite module to a
finite projective one that is bijective at a point has an inverse up to such a function.

## Main results

* `Module.exists_smul_eq_zero_of_subsingleton_tensorProduct`
* `LinearMap.exists_comp_eq_smul_of_bijective_baseChange`
-/

open TensorProduct

/-- A finite module that vanishes at a point with values in a field vanishes near this point. -/
theorem Module.exists_smul_eq_zero_of_subsingleton_tensorProduct {R : Type*} (k C : Type*)
    [CommRing R] [Field k] [Algebra R k] [AddCommGroup C] [Module R C] [Module.Finite R C]
    [Subsingleton (k ⊗[R] C)] : ∃ d : R, algebraMap R k d ≠ 0 ∧ ∀ c : C, d • c = 0 := by
  obtain ⟨p, hp⟩ : ∃ p : PrimeSpectrum R, p.asIdeal = RingHom.ker (algebraMap R k) :=
    ⟨⟨_, RingHom.ker_isPrime _⟩, rfl⟩
  suffices h : ¬ annihilator R C ≤ p.asIdeal by
    obtain ⟨d, hd, hdp⟩ := SetLike.not_le_iff_exists.1 h
    exact ⟨d, fun h0 => hdp (hp.ge h0), Module.mem_annihilator.1 hd⟩
  intro h
  have h1 := (mem_support_iff_nontrivial_residueField_tensorProduct p).1
    (mem_support_iff_of_finite.2 h)
  let φ : p.asIdeal.ResidueField →ₐ[R] k := Ideal.ResidueField.liftₐ p.asIdeal (Algebra.ofId R k)
    hp.le fun x hx => IsUnit.mk0 _ fun h0 => hx (hp.ge h0)
  let := φ.toRingHom.toAlgebra
  have : IsScalarTower R p.asIdeal.ResidueField k := .of_algebraMap_eq' φ.comp_algebraMap.symm
  have h2 := Module.FaithfullyFlat.lTensor_nontrivial p.asIdeal.ResidueField k
    (p.asIdeal.ResidueField ⊗[R] C)
  exact not_subsingleton _ ((AlgebraTensorModule.cancelBaseChange R p.asIdeal.ResidueField k k
    C).symm.toEquiv.subsingleton_congr.1 inferInstance)

/-- **A map that is bijective at a point is bijective near this point.**  Let `f` be a linear map
from a finite module to a finite projective module over `R` whose base change along a map of `R` to
a field is bijective.  Then it has an inverse up to an element of `R` that does not vanish in this
field. -/
theorem LinearMap.exists_comp_eq_smul_of_bijective_baseChange {R M N : Type*} (k : Type*)
    [CommRing R] [Field k] [Algebra R k] [AddCommGroup M] [Module R M] [Module.Finite R M]
    [AddCommGroup N] [Module R N] [Module.Finite R N] [Module.Projective R N] (f : M →ₗ[R] N)
    (hf : Function.Bijective (f.baseChange k)) :
    ∃ (d : R) (g : N →ₗ[R] M), algebraMap R k d ≠ 0 ∧ (∀ x, f (g x) = d • x) ∧
      ∀ x, g (f x) = d • x := by
  -- the cokernel
  have : Subsingleton (k ⊗[R] (N ⧸ f.range)) := subsingleton_of_forall_eq 0 fun y => by
    obtain ⟨x, rfl⟩ := lTensor_surjective k f.range.mkQ_surjective y
    obtain ⟨z, rfl⟩ := hf.2 x
    change f.range.mkQ.lTensor k (f.lTensor k z) = 0
    rw [← lTensor_comp_apply, range_mkQ_comp, lTensor_zero, zero_apply]
  obtain ⟨d, hd, hdN⟩ :=
    Module.exists_smul_eq_zero_of_subsingleton_tensorProduct (R := R) k (N ⧸ f.range)
  obtain ⟨g, hg⟩ := Module.projective_lifting_property f.rangeRestrict
    ((d • (1 : N →ₗ[R] N)).codRestrict f.range fun x =>
      (Submodule.Quotient.mk_eq_zero _).1 (hdN (Submodule.Quotient.mk x)))
    f.surjective_rangeRestrict
  have hg (x : N) : f (g x) = d • x := congrArg Subtype.val (LinearMap.congr_fun hg x)
  -- the difference
  let h : M →ₗ[R] M := g ∘ₗ f - d • 1
  have hfh : f ∘ₗ h = 0 := LinearMap.ext fun x => by simp [h, hg]
  have : Subsingleton (k ⊗[R] h.range) := subsingleton_of_forall_eq 0 fun y => by
    obtain ⟨x, rfl⟩ := lTensor_surjective k h.surjective_rangeRestrict y
    have h1 : h.baseChange k x = 0 := hf.1 (by
      rw [map_zero, ← comp_apply, ← baseChange_comp, hfh, baseChange_zero, zero_apply])
    have h2 : h.rangeRestrict ∘ₗ h = -d • h.rangeRestrict := LinearMap.ext fun x => Subtype.ext (by
      have := LinearMap.congr_fun hfh x
      simp_all [h])
    have h3 := LinearMap.congr_fun (congrArg (lTensor k) h2) x
    rw [lTensor_comp_apply, lTensor_smul, smul_apply, ← baseChange_eq_ltensor (f := h), h1,
      map_zero, ← algebraMap_smul k, map_neg, neg_smul, zero_eq_neg] at h3
    exact (smul_eq_zero.1 h3).resolve_left hd
  obtain ⟨e, he, heh⟩ :=
    Module.exists_smul_eq_zero_of_subsingleton_tensorProduct (R := R) k h.range
  refine ⟨e * d, e • g, ?_, fun x => ?_, fun x => ?_⟩
  · rw [map_mul]
    exact mul_ne_zero he hd
  · rw [smul_apply, map_smul, hg, mul_smul]
  · have h1 : e • (g (f x) - d • x) = 0 := congrArg Subtype.val (heh ⟨h x, x, rfl⟩)
    rwa [smul_sub, sub_eq_zero, ← mul_smul] at h1
