import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.CoefficientMaps
import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.TwistedPullback

/-!
# Twists and direct images

The twist of complexes of modules over operators by the exponential of a function commutes with
direct images.

## Main results

* `SatakeTheory.CoarseFunctor.Joint.nonempty_exponentialTwist_directImage`
-/

noncomputable section

universe u

open CategoryTheory

namespace SatakeTheory.CoarseFunctor.Joint

/-- **Twists commute with direct images**: direct images of twists by functions from the target. -/
theorem nonempty_exponentialTwist_directImage {k : Type u} [Field k] [CharZero k]
    [∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (DerivedGeometry.differentialOperators k R))]
    {A B : Type u} [CommRing A] [Algebra k A] [Algebra.Smooth k A] [CommRing B] [Algebra k B]
    (f : A →ₐ[k] B) (ψ : A) :
    Nonempty (exponentialTwist (f ψ) ⋙ directImage f ≅ directImage f ⋙ exponentialTwist ψ) := by
  obtain ⟨e⟩ := nonempty_exponentialTwist_comp_derivedPullback f ψ
  let E := exponentialTwist (k := k) ψ
  let E' := exponentialTwist (k := k) (f ψ)
  let i : derivedPullback f ⋙ E'.inv ≅ E.inv ⋙ derivedPullback f :=
    Functor.isoWhiskerRight E.asEquivalence.counitIso.symm (derivedPullback f ⋙ E'.inv) ≪≫
      Functor.isoWhiskerLeft E.inv (Functor.isoWhiskerRight e E'.inv) ≪≫
        Functor.isoWhiskerLeft (E.inv ⋙ derivedPullback f) E'.asEquivalence.unitIso.symm
  exact ⟨conjugateIsoEquiv (E.asEquivalence.symm.toAdjunction.comp (directImageAdjunction f))
    ((directImageAdjunction f).comp E'.asEquivalence.symm.toAdjunction) i |>.symm⟩

end SatakeTheory.CoarseFunctor.Joint

end
