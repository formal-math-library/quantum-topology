import Canon.Lemmas.MainEquivalence.Coherent.Proofs.LanglandsCoherent
import Canon.Lemmas.MainEquivalence.FullFaithfulness.Proofs.LanglandsFunctors
import Canon.Lemmas.MainEquivalence.RaisedValues.Proofs.LanglandsZero
import Canon.Lemmas.MainEquivalence.TStructure.Proofs.LanglandsRightExact
import Canon.Lemmas.MainEquivalence.Whittaker.Proofs.TruncatedValues

/-!
# Langlands functors on compact crystals

A Langlands functor whose left adjoint is fully faithful is bijective on maps to compact
half-twisted crystals, and sends them to coherent sheaves.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.6.

## Main results

* `SatakeTheory.MainEquivalence.exists_le_langlands`: they are right exact up to a shift.
* `SatakeTheory.MainEquivalence.bijective_map_of_isCardinalCompact`
* `SatakeTheory.MainEquivalence.langlands_mem_supportedCoherent_univ`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial SSet DerivedGeometry Triangulated
  LanglandsStatement ClassicalLanglands SatakeTheory.CoarseFunctor
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [ConnectedSpace (PrimeSpectrum Hd)]
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {L : StackLine (bunStack X (hopfGroup k H))}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {θ : X.left.Modules}
  (hθω : Nonempty (Scheme.Modules.tensorObj θ θ ≅ Scheme.canonicalBundle X.hom))
  (hG : HopfAlgebra.IsReductive k H) {P : HopfAlgebra.Pinning k H Λ}
  (hGd : HopfAlgebra.IsReductive k Hd) {Pd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ Λ)}
  (hdual : P.IsDual Pd) (hη : IsClassifyingStack k Hd η) (hL : IsDetLine L)
  (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S)
  {coeff : (LanglandsStatement.halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k)}
  (hcoeff : CoarseFunctor.IsVacuumCoefficient P θ coeff)
  (hcorep : IsCompactlyCorepresented coeff)
  {c : (LanglandsStatement.halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (localSystems X BG)}
  (hc : SSet.PreservesSmallColimits.{u} c) (hc' : HasLanglandsLaws η S coeff c)

section Degrees

variable {T : TStructure (StableHomotopy (Prestack.isStableCategory_qcoh (localSystems X BG)))}
  (hT : ∀ E, T.le 0 E ↔ E.as.as ∈ Prestack.connectiveSheaves (localSystems X BG))

include hθω hG hGd hdual hη hL hS hcoeff hcorep hc hc' hT in
/-- The Langlands functor is right exact up to a shift. -/
theorem exists_le_langlands : ∃ n : ℤ, ∀ F : StableHomotopy (isStableCategory_halfTwisted L),
    (halfTwistedTStructure hG L).le 0 F → T.le n ((StableHomotopy.map
      (isStableCategory_halfTwisted L) (Prestack.isStableCategory_qcoh _) c).obj F) :=
  have : Algebra.Smooth k Hd := hGd.1
  exists_forall_le_of_hasLanglandsLaws hG hGd hη hL hS hcorep hc hc' hT
    (isReadOn_halfTwistedTStructure hG L) fun hb p O F hF =>
      (isZero_langlands_trunc hθω hG hGd hdual hη hL hS hcoeff hc hc' hb p O F).2 hF

end Degrees

section Compact

variable {x : (LanglandsStatement.halfTwisted L : SSet.{u + 1}) _⦋0⦌}
  (hx : SSet.IsCardinalCompact.{u} Cardinal.aleph0.{u} x)

variable (hunit : ∀ (e : StableHomotopy (Prestack.isStableCategory_qcoh (localSystems X BG)) ⥤
    StableHomotopy (isStableCategory_halfTwisted L))
  (adj : e ⊣ StableHomotopy.map (isStableCategory_halfTwisted L)
    (Prestack.isStableCategory_qcoh (localSystems X BG)) c), IsIso adj.unit)

include hθω hG hGd hdual hη hL hS hcoeff hcorep hc hc' hx hunit

/-- **The Langlands functor is bijective on maps to compact crystals.** -/
theorem bijective_map_of_isCardinalCompact (F : StableHomotopy (isStableCategory_halfTwisted L)) :
    Function.Bijective ((StableHomotopy.map (isStableCategory_halfTwisted L)
      (Prestack.isStableCategory_qcoh (localSystems X BG)) c).map : (F ⟶ hoObj x) → _) := by
  have : Algebra.Smooth k Hd := hGd.1
  have := isRightAdjoint_map_of_hasLanglandsLaws hG hGd hη hS hcorep hc' hc
  let adj := Adjunction.ofIsRightAdjoint (StableHomotopy.map (isStableCategory_halfTwisted L)
    (Prestack.isStableCategory_qcoh (localSystems X BG)) c)
  have := hunit _ adj
  obtain ⟨T, hT, -⟩ := exists_tStructure_stableHomotopy (Prestack.isStableCategory_qcoh _)
    (isTStructure_connectiveSheaves (LanglandsSpectral.isPerfectArtinStack_localSystems (X := X)
      hGd hη).1)
  have hT (E) : T.le 0 E ↔ E.as.as ∈ Prestack.connectiveSheaves (localSystems X BG) := hT E.as.as
  obtain ⟨n, hn⟩ := exists_le_langlands hθω hG hGd hdual hη hL hS hcoeff hcorep hc hc' hT
  have hx' : factorsFiniteSums.{u} (StableHomotopy (isStableCategory_halfTwisted L)) (hoObj x) :=
    (Vanishing.factorsFiniteSums_iff_isCardinalCompact (isCocomplete_halfTwisted L) _).2 hx
  have h := bijective_map_of_hasLanglandsLaws hG hGd hη hL hS hcorep hc hc' hT hn adj
    (fun hb p F h₀ hF => isZero_of_isZero_langlands hθω hG hGd hdual hη hL hS hcoeff hcorep hc hc'
      hb p h₀ hF) hx' F
  exact h

/-- **The values at compact crystals are coherent.** -/
theorem langlands_mem_supportedCoherent_univ :
    c.app _ x ∈ (Prestack.supportedCoherent (localSystems X BG) ⊤).obj _ := by
  have : Algebra.Smooth k Hd := hGd.1
  have := isRightAdjoint_map_of_hasLanglandsLaws hG hGd hη hS hcorep hc' hc
  let adj := Adjunction.ofIsRightAdjoint (StableHomotopy.map (isStableCategory_halfTwisted L)
    (Prestack.isStableCategory_qcoh (localSystems X BG)) c)
  have := hunit _ adj
  obtain ⟨T, hT, -⟩ := exists_tStructure_stableHomotopy (Prestack.isStableCategory_qcoh _)
    (isTStructure_connectiveSheaves (LanglandsSpectral.isPerfectArtinStack_localSystems (X := X)
      hGd hη).1)
  have hT (E) : T.le 0 E ↔ E.as.as ∈ Prestack.connectiveSheaves (localSystems X BG) := hT E.as.as
  obtain ⟨n, hn⟩ := exists_le_langlands hθω hG hGd hdual hη hL hS hcoeff hcorep hc hc' hT
  exact mem_supportedCoherent_of_hasLanglandsLaws hG hGd hη hL hS hcorep hc hc' hT hn adj
    (fun hb p F h₀ hF => isZero_of_isZero_langlands hθω hG hGd hdual hη hL hS hcoeff hcorep hc hc'
      hb p h₀ hF) hx

end Compact

end SatakeTheory.MainEquivalence

end
