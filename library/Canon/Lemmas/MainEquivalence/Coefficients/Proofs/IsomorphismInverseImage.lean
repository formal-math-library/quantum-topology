import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.DirectImage
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Joint.Proofs.CrystalEquivalences

/-!
# Inverse images along isomorphisms

Inverse image of complexes of modules over the operators along an isomorphism of smooth algebras is
an equivalence.

## Main results

* `SatakeTheory.CoarseFunctor.Joint.isEquivalence_derivedPullback`
-/

universe u

open CategoryTheory DerivedGeometry

namespace SatakeTheory.CoarseFunctor.Joint

variable {k : Type u} [Field k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

/-- Inverse images along isomorphisms are equivalences. -/
instance isEquivalence_derivedPullback {A B : Type u} [CommRing A] [Algebra k A]
    [Algebra.Smooth k A] [CommRing B] [Algebra k B] [Algebra.Smooth k B] (e : A ≃ₐ[k] B) :
    (derivedPullback e.toAlgHom).IsEquivalence := by
  have h {A B : Type u} [CommRing A] [Algebra k A] [Algebra.Smooth k A] [CommRing B] [Algebra k B]
      [Algebra.Smooth k B] (e : A ≃ₐ[k] B) :
      Nonempty (derivedPullback e.toAlgHom ⋙ derivedPullback e.symm.toAlgHom ≅ 𝟭 _) :=
    ⟨derivedPullbackComp _ _ ≪≫ eqToIso (congrArg derivedPullback e.symm_comp) ≪≫
      (isInverseImageAlong_derivedPullback (AlgHom.id k A)).nonempty_id_iso.some⟩
  exact .mk' _ (h e).some.symm (h e.symm).some

end SatakeTheory.CoarseFunctor.Joint
