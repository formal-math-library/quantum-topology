import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.IsomorphismInverseImage
import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.TwistedPullback
import Canon.Lemmas.MainEquivalence.Irregular.Proofs.OrbitIntegral

/-!
# Whittaker integrals at the bundles that loops make

A loop `g` changes a bundle.  The orbit of `t ^ ν` under the unipotent radical changes it further,
with parameters in an affine space.  The Whittaker integral of complexes at these bundles is their
integral over the affine space, against the exponential of the character.

## Main definitions

* `SatakeTheory.MainEquivalence.LoopValues.whittakerIntegral`

## Main results

* `SatakeTheory.MainEquivalence.LoopValues.nonempty_iso_of_algEquiv`: changes of the parameters.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory DerivedGeometry HopfAlgebra
open LaurentSeries (mapCoeffAlgHom)
open SatakeTheory.CoarseFunctor
open SatakeTheory.CoarseFunctor.Joint (derivedPullback directImage exponentialTwist)

namespace SatakeTheory.MainEquivalence.LoopValues

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {R : Type u} [CommRing R] [Algebra k R] {C : Type*} [Category* C] (M : LoopValues k H R C)
  {S : Type u} [CommRing S] [Algebra k S] [Algebra.Smooth k S]

/-- **The Whittaker integral** at the bundle changed by a loop `g`: over the bundles that `g` times
the orbit of `t ^ ν` makes, against the exponential of the character. -/
def whittakerIntegral {ι : Type u} [Finite ι] {Λ Y : Type*} [AddCommGroup Λ] [AddCommGroup Y]
    (D : CellDatum k H ι Λ Y) (b : D.P.Base) (m : ι → ℤ) (ν : Y) (φ : R →ₐ[k] S)
    (g : LoopGroup k H S) : C ⥤ DerivedCategory (ModuleCat.{u} (differentialOperators k S)) :=
  let f := IsScalarTower.toAlgHom k S (MvPolynomial (D.OrbitIndex b m ν) S)
  M.obj (f.comp φ) (pointsMap k H (mapCoeffAlgHom f) g * D.orbitPoint b m ν S) ⋙
    exponentialTwist (k := k) (D.orbitCharacter b m ν S) ⋙ directImage f

/-- Isomorphic algebras of parameters give the same twisted integrals. -/
theorem nonempty_iso_of_algEquiv {B W : Type u} [CommRing B] [Algebra k B] [Algebra.Smooth k B]
    [CommRing W] [Algebra k W] [Algebra.Smooth k W] (φ : R →ₐ[k] B) (g : LoopGroup k H B) (ψ : B)
    (f : S →ₐ[k] B) (i : B ≃ₐ[k] W) :
    Nonempty (M.obj φ g ⋙ exponentialTwist (k := k) ψ ⋙ directImage f ≅
      M.obj (i.toAlgHom.comp φ) (pointsMap k H (mapCoeffAlgHom i.toAlgHom) g) ⋙
        exponentialTwist (k := k) (i ψ) ⋙ directImage (i.toAlgHom.comp f)) := by
  obtain ⟨a⟩ := M.pullback φ g i.toAlgHom
  obtain ⟨b⟩ := Joint.nonempty_exponentialTwist_comp_derivedPullback i.toAlgHom ψ
  have := Joint.isEquivalence_derivedPullback i
  let e : 𝟭 _ ≅ derivedPullback i.toAlgHom ⋙ directImage i.toAlgHom :=
    asIso (Joint.directImageAdjunction i.toAlgHom).unit
  let F := M.obj (i.toAlgHom.comp φ) (pointsMap k H (mapCoeffAlgHom i.toAlgHom) g)
  exact ⟨Functor.isoWhiskerLeft (M.obj φ g ⋙ exponentialTwist (k := k) ψ)
      (Functor.isoWhiskerRight e (directImage f)) ≪≫
    Functor.isoWhiskerLeft (M.obj φ g) (Functor.isoWhiskerRight b
      (directImage i.toAlgHom ⋙ directImage f)) ≪≫
    Functor.isoWhiskerRight a (exponentialTwist (k := k) (i ψ) ⋙ directImage i.toAlgHom ⋙
      directImage f) ≪≫
    Functor.isoWhiskerLeft (F ⋙ exponentialTwist (k := k) (i ψ))
      (Joint.directImageComp f i.toAlgHom).symm⟩

end SatakeTheory.MainEquivalence.LoopValues

end
