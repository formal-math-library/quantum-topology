import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.InverseCoefficients

/-!
# Coefficients of crystals with the same values

If two crystals have the same values at two points with isomorphic algebras, they have the same
coefficients there.

## Main results

* `SatakeTheory.CoarseFunctor.Joint.nonempty_coefficient_iso_of_values`
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry
open DerivedGeometry.Prestack (isStableCategory_qcoh)

namespace SatakeTheory.CoarseFunctor.Joint

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X Y : ClassicalPrestack k} {v : X.obj} {w : Y.obj} [Algebra.Smooth k (X.p.obj v)]
  [Algebra.Smooth k (Y.p.obj w)]

/-- **Crystals with the same values have the same coefficients.** -/
theorem nonempty_coefficient_iso_of_values {𝒟 : Type*} [Category* 𝒟]
    {Θ : 𝒟 ⥤ StableHomotopy (isStableCategory_qcoh X.deRham)}
    {Ξ : 𝒟 ⥤ StableHomotopy (isStableCategory_qcoh Y.deRham)} {e : X.p.obj v →ₐ[k] Y.p.obj w}
    (he : Function.Bijective e) (i : Θ ⋙ chartComplex v ⋙ derivedPullback e ≅ Ξ ⋙ chartComplex w)
    {S : Type u} [CommRing S] [Algebra k S] [Algebra.Smooth k S] (f : S →ₐ[k] X.p.obj v)
    (ψ : X.p.obj v) :
    Nonempty (Θ ⋙ coefficient v f ψ ≅ Ξ ⋙ coefficient w (e.comp f) (e ψ)) := by
  obtain ⟨j⟩ := nonempty_exponentialTwist_comp_derivedPullback e ψ
  have : (derivedPullback e).IsEquivalence :=
    isEquivalence_derivedPullback (k := k) (AlgEquiv.ofBijective e he)
  exact ⟨(Functor.isoWhiskerRight i.symm (exponentialTwist (e ψ) ⋙ directImage (e.comp f)) ≪≫
    Functor.isoWhiskerLeft (Θ ⋙ chartComplex v ⋙ derivedPullback e ⋙ exponentialTwist (e ψ))
      (directImageComp f e) ≪≫
    Functor.isoWhiskerRight (Functor.isoWhiskerLeft (Θ ⋙ chartComplex v) j.symm)
      (directImage e ⋙ directImage f) ≪≫
    Functor.isoWhiskerLeft (Θ ⋙ chartComplex v ⋙ exponentialTwist ψ) (Functor.isoWhiskerRight
      (asIso (directImageAdjunction e).unit).symm (directImage f))).symm⟩

end SatakeTheory.CoarseFunctor.Joint

end
