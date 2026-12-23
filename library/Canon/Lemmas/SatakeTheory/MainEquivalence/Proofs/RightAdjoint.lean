import Canon.LanglandsStatement.SatakeFunctor.DiscSections
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.LocalSystemsPerfectReductive
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.GerbeBunPresentable
import Canon.Lemmas.LanglandsStatement.Whittaker.GerbeStable
import Canon.Lemmas.SatakeTheory.Existence.Strata.StableHomotopy

/-!
# Right adjoints of functors to sheaves on local systems

A functor from half-twisted crystals on bundles to quasi-coherent sheaves on local systems has a
right adjoint if it preserves small colimits.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.6.

## Main result

* `SatakeTheory.MainEquivalence.isLeftAdjoint_map_localSystems`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement DerivedGeometry
  InfinityCat SSet LanglandsSpectral DerivedGeometry.Prestack

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hG : HopfAlgebra.IsReductive k H) {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  [ConnectedSpace (PrimeSpectrum Hd)] (hGd : HopfAlgebra.IsReductive k Hd)
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  (hη : IsClassifyingStack k Hd η) {L : StackLine (bunStack X (hopfGroup k H))}
  {c : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (localSystems X BG)}
  (hc : SSet.PreservesSmallColimits.{u} c)

include hG hGd hη hc in
/-- **Functors from half-twisted crystals to sheaves on local systems** that preserve small
colimits have right adjoints. -/
theorem isLeftAdjoint_map_localSystems :
    (StableHomotopy.map (isStableCategory_halfTwisted L)
      (isStableCategory_qcoh (localSystems X BG)) c).IsLeftAdjoint := by
  have := quasicategory_dgAlgebra k
  have : Algebra.Smooth k Hd := hGd.1
  obtain ⟨_, hL⟩ := exists_isPresentable_halfTwisted L
    (isPresentablySymmetricMonoidal_qcoh_gerbeBun hG X L).1
  have := (isStableCategory_qcoh (localSystems X BG)).quasicategory
  have hP := (isPerfectArtinStack_localSystems (X := X) hGd hη).2.1.isPresentable
  obtain ⟨G, ⟨adj⟩⟩ := exists_adjunction_of_overObjects (C := ⟨halfTwisted L, inferInstance⟩)
    (D := ⟨QCoh (localSystems X BG), inferInstance⟩)
    (ObjectProperty.homMk c) (exists_isStronglyFinal_overObjects hL
      (hasSmallFillers_of_locallySmall hP.2.1) c ((preservesSmallColimits_iff _).1 hc))
  exact ⟨_, ⟨adj.homotopyCategoryAdjunction⟩⟩

end SatakeTheory.MainEquivalence

end
