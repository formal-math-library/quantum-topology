import Canon.Lemmas.MainEquivalence.AffineImages.AffineSpaceModules
import Canon.Lemmas.MainEquivalence.AffineImages.LowerBound
import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.DirectImage
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.ChartModule

/-!
# Direct images with compact support along affine spaces are left exact

Let `S` be a polynomial ring in `d` variables over a smooth algebra `R` over a field of
characteristic zero.  The value at `M` of the partial left adjoint of derived inverse image lies in
degrees at least `a - d` when `M` lies in degrees at least `a`.  No finiteness is asked of `M`.

## Main results

* `SatakeTheory.CoarseFunctor.Joint.isGE_of_derivedPullback`
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.SmoothCrystals

namespace SatakeTheory.CoarseFunctor.Joint

variable {k R S : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  [CommRing R] [Algebra k R] [Algebra.Smooth k R] [CommRing S] [Algebra k S]

/-- **Direct images with compact support along affine spaces are left exact**, up to the number of
variables. -/
theorem isGE_of_derivedPullback {ι : Type*} [Finite ι] {f : R →ₐ[k] S}
    (e : MvPolynomial ι R ≃ₐ[k] S) (he : ∀ r, e (MvPolynomial.C r) = f r)
    {M : DerivedCategory (ModuleCat.{u} (differentialOperators k S))}
    {C : DerivedCategory (ModuleCat.{u} (differentialOperators k R))}
    {η : M ⟶ (derivedPullback f).obj C} (hη : (derivedPullback f).IsUniversalArrowTo η)
    {a : ℤ} [M.IsGE a] : C.IsGE (a - Nat.card ι) := by
  let := f.toRingHom.toAlgebra
  have : IsScalarTower k R S := IsScalarTower.of_algebraMap_eq fun r => (f.commutes r).symm
  let e' : MvPolynomial (Fin (Nat.card ι)) R ≃ₐ[R] S :=
    (MvPolynomial.renameEquiv R (Finite.equivFin ι).symm).trans
      (AlgEquiv.ofRingEquiv (f := e.toRingEquiv) he)
  have : Algebra.Smooth R (MvPolynomial (Fin (Nat.card ι)) R) := {}
  have : Algebra.Smooth R S := .of_equiv e'
  obtain ⟨_, _⟩ := preservesFiniteLimits_colimits_inverseImage (k := k) (R := R) (S := S)
  obtain ⟨i⟩ := IsDerivedInverseImage.nonempty_iso_mapDerivedCategory
    (isInverseImageAlong_derivedPullback f)
  refine DerivedCategory.isGE_of_hasInjectiveDimensionLT (inverseImage k R S) (fun I hI => ?_)
    (η ≫ i.hom.app C) (fun E φ hφ => (hη E).1 (Eq.trans ?_
      ((congrArg (η ≫ ·) ((derivedPullback f).map_zero C E)).trans Limits.comp_zero).symm)) (a := a)
  · have := hasInjectiveDimensionLT_inverseImage (k := k) e' 0 I
    rwa [zero_add] at this
  · exact (cancel_mono (i.hom.app E)).1 (by
      rw [Category.assoc, i.hom.naturality, ← Category.assoc, hφ, Limits.zero_comp])

end SatakeTheory.CoarseFunctor.Joint

end
