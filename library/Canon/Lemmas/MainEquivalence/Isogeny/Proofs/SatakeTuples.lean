import Canon.Lemmas.MainEquivalence.Isogeny.AutomorphicPullback
import Canon.MainEquivalence.RepresentationRestriction

/-!
# Satake functors along an isogeny: crystals on tuples

Let a map from the sheaves on maps from formal neighbourhoods to the half-twisted crystals on the
local Hecke spaces be the identity on crystals on tuples. Then so is its composite with the
restriction of representations and the pullback along an isogeny.

## Main results

* `MainEquivalence.isIdentityOnTuples_restriction`
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry HopfAlgebra LanglandsStatement

namespace MainEquivalence

variable {k H₁ H₂ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁] [Algebra.FiniteType k H₁]
  [CommRing H₂] [HopfAlgebra k H₂] [Algebra.FiniteType k H₂] {φ : H₂ →ₐc[k] H₁}
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hφ : DetTransfer.{u, u + 1} φ)

/-- The map of the local Hecke spaces of an isogeny keeps the tuples. -/
theorem automorphicMap_toTuples :
    automorphicMap hφ X ≫ automorphicPoints.toTuples k H₂ X = automorphicPoints.toTuples k H₁ X :=
  pullback.hom_ext
    (((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _))).trans
      ((pullback.lift_fst _ _ _).trans (pullback.lift_fst _ _ _).symm))
    (((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _))).trans
      (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (pullback.lift_snd _ _ _))).trans
        (pullback.lift_snd _ _ _).symm))

variable [CharZero k] {BG₁ BG₂ : Prestack k} {r : BG₂ ⟶ BG₁}

/-- **Restriction of representations, a Satake functor and the pullback along an isogeny** are the
identity on crystals on tuples. -/
theorem isIdentityOnTuples_restriction
    {S : representationFamily X BG₂ ⟶ (automorphicFamily k H₂ X : SSet.{u + 1})}
    (hS : IsIdentityOnTuples S) :
    IsIdentityOnTuples (representationRestriction X r ≫ S ≫ isogenyPullback hφ X) := by
  have h₁ : representationPullback X BG₁ ≫ representationRestriction X r ≫ S ≫
      (automorphicFamily k H₂ X).ι = automorphicPullback H₂ X := by
    rw [← Category.assoc, representationPullback_restriction]
    exact hS
  have h₂ : automorphicPullback H₂ X ≫ localHeckePullback hφ X = automorphicPullback H₁ X :=
    (Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
      (SatakeTheory.sheafFamilyPullback_comp (automorphicMap_toTuples hφ) _ _ _ _ _ _))
  exact Eq.trans (by simp only [Category.assoc]; rfl)
    ((congrArg (· ≫ localHeckePullback hφ X) h₁).trans h₂)

end MainEquivalence

end
