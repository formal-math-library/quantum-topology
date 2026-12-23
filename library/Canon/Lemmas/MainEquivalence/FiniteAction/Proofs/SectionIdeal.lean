import Canon.Lemmas.MainEquivalence.CoherentDuality.Proofs.DualisingSheaf
import Canon.Lemmas.MainEquivalence.FiniteAction.Proofs.ClosedMaps
import Canon.Lemmas.MainEquivalence.FiniteAction.Proofs.ConnectiveAffine
import Canon.Lemmas.MainEquivalence.FiniteAction.UnitFibre

/-!
# The ideal of a section

Let `s` be a section of an affine map `p`, with smooth stacks as source and target. If `s` is a
closed map, its ideal, the fibre of `𝟙 ⟶ s_* s^* 𝟙`, has a dual. It is connective, since it pushes
forward along `p` to a direct summand of `p_* 𝟙`.

## Main results

* `SatakeTheory.MainEquivalence.exists_isUnitFibre_section`
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Simplicial Opposite SSet
  InfinityCat InfinityCat.Operators DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral
  LanglandsSpectral.RankOne MonoidalCategory SatakeTheory.CoarseFunctor SatakeTheory.Tori
  CategoryTheory.Triangulated.CompactThick
open InfinityCat.SymmetricMonoidalInfinityCategory

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)}

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours commShiftPullback isTriangulated_pullbackColourMap
  hasCoproductsColours

/-- **The ideal of a section** of an affine map between smooth stacks. -/
theorem exists_isUnitFibre_section {B V : Prestack k} (hV : IsPerfectArtinStack V)
    (hVs : IsSmoothStack V) (hBs : IsSmoothStack B) {s : B ⟶ V} {p : V ⟶ B} (h : s ≫ p = 𝟙 B)
    (hs : IsAffineMorphism (Hom.points s)) (hp : IsAffineMorphism (Hom.points p))
    (hL : LiftsInjections (Hom.points (pathReplacement.proj s)) V.proj) :
    ∃ Q, IsUnitFibre (pullbackColourMap hm s) Q ∧ isConnective hm V Q ∧
      ∃ Q', Nonempty (ExactPairing Q Q') := by
  have := isLeftAdjoint_pullbackColourMap (hm := hm) hs
  have := isLeftAdjoint_pullbackColourMap (hm := hm) hp
  let adj := CategoryTheory.Adjunction.ofIsLeftAdjoint (pullbackColourMap hm s)
  let adjp := CategoryTheory.Adjunction.ofIsLeftAdjoint (pullbackColourMap hm p)
  obtain ⟨Q, hQ⟩ := exists_isUnitFibre adj
  refine ⟨Q, hQ, ?_, ?_⟩
  · have := animatedAlgebras.quasicategory k
    have : Quasicategory B.points := quasicategory_of_leftFibrations B.2
    have := isEquivalence_pullbackColourMap hm (𝟙 B) (isEquivalence_of_isIso (𝟙 B.points))
    let e : pullbackColourMap hm (𝟙 B) ≅ pullbackColourMap hm p ⋙ pullbackColourMap hm s :=
      pullbackColourMapOfEq hm h
    have := Functor.Full.of_iso e
    have := Functor.Faithful.of_iso e
    obtain ⟨r⟩ := hQ.nonempty_retract adjp
    exact isConnective_of_pushforward hV.1 hp adjp ((isConnective hm B).prop_of_retract r
      (isConnective_pushforward hp adjp (isConnective_unit V)))
  · obtain ⟨q, δ, hT⟩ := hQ.exists_triangle adj
    obtain ⟨E, ⟨_⟩⟩ := exists_exactPairing_of_liftsInjections hV.1 hVs hBs hs hL adj
    let P := factorsFiniteSums.{u} (ColoursQCoh hm V)
    let F := pullbackColourMap hm s
    refine exists_exactPairing_of_factorsFiniteSums hV
      ((P.prop_shift_iff_of_isStableUnderShift Q (1 : ℤ)).1 ?_)
    exact P.ext_of_isTriangulatedClosed₃ _ hT (factorsFiniteSums_of_exactPairing hV (𝟙_ _) (𝟙_ _))
      (P.prop_of_iso (F.rightAdjoint.mapIso (Functor.Monoidal.εIso F))
        (factorsFiniteSums_of_exactPairing hV _ E))

end SatakeTheory.MainEquivalence
