import Canon.Lemmas.MainEquivalence.Action.Proofs.CompactGenerators
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.Edges
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.Proofs.FramedCouniversal

/-!
# Direct images from prestacks affine over a perfect stack

A prestack `F` affine over a perfect Artin stack has perfect sheaves: the compact ones are the
dualisable ones.  So inverse images along a map from `F` to a perfect Artin stack keep compact
sheaves, and direct images preserve coproducts.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, 3.10.

## Main results

* `SatakeTheory.MainEquivalence.exists_push_of_isAffineMorphism`: direct images.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits SSet DerivedGeometry DerivedGeometry.Prestack
  LanglandsSpectral SatakeTheory.CoarseFunctor

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]

/-- **Direct images from a prestack affine over a perfect Artin stack** exist and preserve
coproducts. -/
theorem exists_push_of_isAffineMorphism {F B L : Prestack k} {r : F ⟶ B}
    (hr : IsAffineMorphism (Hom.points r)) (hB : IsPerfectArtinStack B)
    (hL : IsPerfectArtinStack L) (g : F ⟶ L) :
    ∃ Q, Nonempty (inverseImage g ⊣ Q) ∧ ∀ J : Type u, PreservesColimitsOfShape (Discrete J) Q := by
  have hF := qcoh_perfect_of_isAffineMorphism_pathReplacement r
    ((isAffineMorphism_pathReplacement_iff r).2 hr) hB
  have hQ : SSet.IsCocomplete.{u} (QCoh L : SSet.{u + 1}) := isCocomplete_qcoh _
  have hM : SSet.IsCocomplete.{u} (QCoh F : SSet.{u + 1}) := isCocomplete_qcoh _
  have : HasCoproducts.{u} (StableHomotopy (isStableCategory_qcoh L)) :=
    FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1} hQ
  have : HasCoproducts.{u} (StableHomotopy (isStableCategory_qcoh F)) :=
    FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1} hM
  have : LocallySmall.{u} (StableHomotopy (isStableCategory_qcoh F)) :=
    (StableHomotopy.hasCompactGenerators.{u} (hC := isStableCategory_qcoh F) hF.1).1
  have hg := preservesSmallColimits_underlyingPullback_field g
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u} (hC := isStableCategory_qcoh L)
    (hD := isStableCategory_qcoh F) hg
  have (J : Type u) : PreservesColimitsOfShape (Discrete J) (inverseImage g) :=
    preservesCoproducts_hoFunctor_underlyingPullback g J
  exact HasCompactGenerators.exists_rightAdjoint
    (StableHomotopy.hasCompactGenerators.{u} (hC := isStableCategory_qcoh L) hL.2.1)
    (inverseImage g) fun E hE =>
      (StableHomotopy.isCardinalCompact_iff.{u, u + 1} (hC := isStableCategory_qcoh F) hM _).1
        ((hF.2 _).2 (isDualisable_underlyingPullback g ((hL.2.2 _).1
          ((StableHomotopy.isCardinalCompact_iff.{u, u + 1} (hC := isStableCategory_qcoh L) hQ
            E.as.as).2 hE))))

end SatakeTheory.MainEquivalence

end
