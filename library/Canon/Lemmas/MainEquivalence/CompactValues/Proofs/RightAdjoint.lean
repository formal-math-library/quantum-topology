import Canon.Lemmas.LanglandsStatement.Whittaker.GerbeStable
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.LocalSystemsBound
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Joint.Proofs.Main
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.Proofs.KeptArrows
import Mathlib.CategoryTheory.Adjunction.Triple

/-!
# The right adjoint of the Langlands functor

A functor from half-twisted crystals to sheaves on the local systems that preserves colimits has a
right adjoint.  It is fully faithful if the left adjoint is.

## Main results

* `SatakeTheory.MainEquivalence.exists_adjunction_isIso_counit`
-/

universe u

open CategoryTheory SSet AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack
  ClassicalLanglands LanglandsStatement LanglandsSpectral

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [ConnectedSpace (PrimeSpectrum Hd)]
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {L : StackLine (bunStack X (hopfGroup k H))}

/-- **The right adjoint** is fully faithful if the left adjoint is. -/
theorem exists_adjunction_isIso_counit (hG : HopfAlgebra.IsReductive k H)
    (hGd : HopfAlgebra.IsReductive k Hd) (hη : IsClassifyingStack k Hd η) (hL : IsDetLine L)
    {c : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (localSystems X BG)}
    (hc : SSet.PreservesSmallColimits.{u} c)
    {e : StableHomotopy (isStableCategory_qcoh (localSystems X BG)) ⥤
      StableHomotopy (isStableCategory_halfTwisted L)}
    (adj : e ⊣ StableHomotopy.map (isStableCategory_halfTwisted L) (isStableCategory_qcoh _) c)
    [IsIso adj.unit] :
    ∃ (r : StableHomotopy (isStableCategory_qcoh (localSystems X BG)) ⥤
        StableHomotopy (isStableCategory_halfTwisted L))
      (adj' : StableHomotopy.map (isStableCategory_halfTwisted L) (isStableCategory_qcoh _) c ⊣ r),
      IsIso adj'.counit := by
  have : Algebra.Smooth k Hd := hGd.1
  have := (isStableCategory_halfTwisted L).quasicategory
  have := (isStableCategory_qcoh (localSystems X BG)).quasicategory
  have : (StableHomotopy.map (isStableCategory_halfTwisted L)
      (isStableCategory_qcoh (localSystems X BG)) c).IsLeftAdjoint := isLeftAdjoint_hoFunctor_map
    (CoarseFunctor.Joint.isCompactlyGenerated_halfTwisted hG L hL).isPresentable
    (isPerfectArtinStack_localSystems hGd hη).2.1.isPresentable hc
  exact ⟨_, .ofIsLeftAdjoint _, (Adjunction.Triple.mk adj
    (.ofIsLeftAdjoint _)).isIso_unit_iff_isIso_counit.1 ‹_›⟩

end SatakeTheory.MainEquivalence

end
