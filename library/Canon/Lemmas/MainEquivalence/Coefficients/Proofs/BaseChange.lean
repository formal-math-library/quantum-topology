import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.SmoothBaseChange
import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.TwistedPullback

/-!
# Coefficients and changes of the base

The coefficients of crystals along smooth maps commute with changes of the base.

## Main results

* `SatakeTheory.CoarseFunctor.Joint.nonempty_coefficient_comp_derivedPullback`
-/

noncomputable section

universe u

open CategoryTheory Limits DerivedGeometry

namespace SatakeTheory.CoarseFunctor.Joint

/-- **Coefficients along smooth maps** commute with changes of the base. -/
theorem nonempty_coefficient_comp_derivedPullback {k : Type u} [Field k] [CharZero k]
    [∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
    {X : ClassicalPrestack k} {w w' : X.obj} [Algebra.Smooth k (X.p.obj w)]
    [Algebra.Smooth k (X.p.obj w')] (m : w ⟶ w')
    {S S' : Type u} [CommRing S] [Algebra k S] [Algebra.Smooth k S] [CommRing S'] [Algebra k S']
    [Algebra.Smooth k S'] {f : S →ₐ[k] X.p.obj w} (hf : f.toRingHom.Smooth) {g : S →ₐ[k] S'}
    {f' : S' →ₐ[k] X.p.obj w'} (h : IsPushout (CommAlgCat.ofHom f) (CommAlgCat.ofHom g) (X.p.map m)
      (CommAlgCat.ofHom f')) (ψ : X.p.obj w) : Nonempty (coefficient w f ψ ⋙ derivedPullback g ≅
        coefficient w' f' ((X.p.map m).hom ψ)) := by
  obtain ⟨i⟩ := nonempty_directImage_comp_derivedPullback hf h
  obtain ⟨j⟩ := nonempty_exponentialTwist_comp_derivedPullback (X.p.map m).hom ψ
  obtain ⟨l⟩ := nonempty_chartComplex_iso m
  exact ⟨Functor.isoWhiskerLeft (chartComplex w ⋙ exponentialTwist ψ) i ≪≫
    Functor.isoWhiskerLeft (chartComplex w) (Functor.isoWhiskerRight j (directImage f')) ≪≫
      Functor.isoWhiskerRight l (exponentialTwist _ ⋙ directImage f')⟩

end SatakeTheory.CoarseFunctor.Joint
