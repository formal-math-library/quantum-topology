import Canon.Lemmas.MainEquivalence.Punctured.Proofs.CoverDevissage

/-!
# Complexes over differential operators on smooth covers

A complex of modules over the differential operators of a smooth scheme is zero if its inverse
images are, along smooth maps that together reach all points.

## Main results

* `SatakeTheory.MainEquivalence.eq_zero_of_forall_flat`: modules on flat covers.
* `SatakeTheory.MainEquivalence.isZero_of_forall_derivedPullback`
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry Limits
open SatakeTheory.CoarseFunctor
open scoped TensorProduct

namespace SatakeTheory.MainEquivalence

attribute [local instance] SmoothCrystals.functionsModule preservesFiniteLimits_inverseImage
  preservesFiniteColimits_inverseImage

/-- An element of a module is zero if it is so on flat algebras that together reach all points. -/
theorem eq_zero_of_forall_flat {A M : Type u} [CommRing A] [AddCommGroup M] [Module A M] {x : M}
    (h : ∀ p : PrimeSpectrum A, ∃ (B : Type u) (_ : CommRing B) (_ : Algebra A B),
      Module.Flat A B ∧ p ∈ Set.range (PrimeSpectrum.comap (algebraMap A B)) ∧
        (1 : B) ⊗ₜ[A] x = 0) : x = 0 := by
  by_contra hx
  obtain ⟨m, hm, hxm⟩ := Ideal.exists_le_maximal (Ideal.torsionOf A M x)
    (mt (Ideal.torsionOf_eq_top_iff ..).1 hx)
  obtain ⟨B, _, _, _, ⟨q, hq⟩, h⟩ := h ⟨m, hm.isPrime⟩
  obtain ⟨_, a, y, hy, ha⟩ :=
    TensorProduct.vanishesTrivially_of_sum_tmul_eq_zero_of_rTensor_injective A
      (m := fun _ : Unit => x) (n := fun _ => (1 : B))
      (Module.Flat.rTensor_preserves_injective_linearMap _ (Submodule.subtype_injective _))
      (by simpa using congrArg (TensorProduct.comm A B M) h)
  refine q.isPrime.ne_top (q.asIdeal.eq_top_iff_one.2 ?_)
  rw [show (1 : B) = _ from hy ()]
  refine sum_mem fun i _ => ?_
  rw [Algebra.smul_def]
  exact Ideal.mul_mem_right _ _ (hq.ge (hxm (by simpa using ha i)))

variable {k : Type u} [Field k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

/-- **Smooth covers detect zero.** -/
theorem isZero_of_forall_derivedPullback {A : CommAlgCat.{u} k} [Algebra.Smooth k A]
    {K : DerivedCategory (ModuleCat.{u} (differentialOperators k A))}
    (h : ∀ p : PrimeSpectrum A, ∃ (B : CommAlgCat.{u} k) (_ : Algebra.Smooth k B) (g : A ⟶ B),
      g.hom.toRingHom.Smooth ∧ p ∈ Set.range (PrimeSpectrum.comap g.hom.toRingHom) ∧
        IsZero ((Joint.derivedPullback g.hom).obj K)) : IsZero K := by
  refine DerivedCategory.isZero_of_homology fun i => ModuleCat.isZero_iff_subsingleton.2
    (subsingleton_of_forall_eq 0 fun x => eq_zero_of_forall_flat (A := A) fun p => ?_)
  obtain ⟨B, _, g, hg, hp, h⟩ := h p
  let := g.hom.toRingHom.toAlgebra
  have : IsScalarTower k A B := .of_algebraMap_eq fun r => (g.hom.commutes r).symm
  have : Module.Flat A B := hg.flat
  refine ⟨B, _, _, this, hp, ?_⟩
  obtain ⟨e⟩ := nonempty_derivedPullback_iso k A B
  have := isZero_inverseImage_iff.1 (((DerivedCategory.homologyFunctor _ i).map_isZero
    (h.of_iso (e.app K).symm)).of_iso
      (((SmoothCrystals.inverseImage k A B).mapDerivedHomologyIso i).app K).symm)
  exact Subsingleton.elim _ _

end SatakeTheory.MainEquivalence

end
