import Canon.Lemmas.MainEquivalence.CompactValues.Proofs.CompactRetracts
import Canon.Lemmas.MainEquivalence.FullFaithfulness.Proofs.CompactCrystals
import Canon.Lemmas.MainEquivalence.TStructure.Proofs.LanglandsLeftExact

/-!
# Coherent sheaves with nilpotent singular support come from compact crystals

The Langlands functor of a reductive group goes from half-twisted crystals on the stack of bundles
to sheaves on the stack of local systems of the dual group.  It has adjoints on both sides and
finite cohomological amplitude.  So a coherent sheaf on the local systems with nilpotent singular
support is a retract of the value of a compact crystal, as soon as the left adjoint is fully
faithful.

## Main results

* `SatakeTheory.MainEquivalence.exists_bound_langlands`: the amplitude is finite.
* `SatakeTheory.MainEquivalence.exists_retract_langlands`: retracts of values of compact crystals.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial SSet DerivedGeometry Limits Triangulated
  LanglandsStatement LanglandsTheory ClassicalLanglands
open DerivedGeometry.Prestack (connectiveSheaves isStableCategory_qcoh)
open SatakeTheory.CoarseFunctor (IsVacuumCoefficient)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {θ : X.left.Modules}
  (hθω : Nonempty (Scheme.Modules.tensorObj θ θ ≅ Scheme.canonicalBundle X.hom))
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  (hG : HopfAlgebra.IsReductive k H) [ConnectedSpace (PrimeSpectrum H)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.Pinning k H Λ}
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] (hGd : HopfAlgebra.IsReductive k Hd)
  [ConnectedSpace (PrimeSpectrum Hd)]
  {Pd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ Λ)} (hdual : P.IsDual Pd)
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj} (hη : IsClassifyingStack k Hd η)
  {L : StackLine (bunStack X (hopfGroup k H))} (hL : IsDetLine L)
  {coeff : (LanglandsStatement.halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k)}
  (hcoeff : IsVacuumCoefficient P θ coeff) (hcorep : IsCompactlyCorepresented coeff)
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S)
  {c : (LanglandsStatement.halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (localSystems X BG)}
  (hc : SSet.PreservesSmallColimits.{u} c) (hcL : HasLanglandsLaws η S coeff c)

include hθω hG hGd hdual hη hL hcoeff hcorep hS hc hcL

/-- The Langlands functor has **finite cohomological amplitude**. -/
theorem exists_bound_langlands
    {T : TStructure (StableHomotopy (isStableCategory_qcoh (localSystems X BG)))}
    (hT : ∀ E, T.le 0 E ↔ E.as.as ∈ connectiveSheaves (localSystems X BG)) :
    ∃ n : ℤ, ∀ F,
      ((halfTwistedTStructure hG L).ge 0 F → T.ge (-n) ((StableHomotopy.map _ _ c).obj F)) ∧
        ((halfTwistedTStructure hG L).le 0 F → T.le n ((StableHomotopy.map _ _ c).obj F)) := by
  have : Algebra.Smooth k Hd := hGd.1
  have : HasCoproducts.{u} (StableHomotopy (isStableCategory_halfTwisted L)) :=
    FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1} (isCocomplete_halfTwisted L)
  have := (isReadOn_halfTwistedTStructure hG L).isClosedUnderColimitsOfShape_ge
    (ULift.{u} ℕ) 0
  obtain ⟨χ, hχ, h⟩ := exists_bound_of_hasLanglandsLaws hG hGd hη hS hcorep hc hcL hT
    (t := halfTwistedTStructure hG L) fun A hA =>
      (isReadOn_halfTwistedTStructure hG L).exists_isLE_of_factorsFiniteSums hA
  obtain ⟨hlocal, hglobal⟩ := leftFibrations_chains (X := X) hG
  obtain ⟨b, hb⟩ := CoarseFunctor.exists_isColourValue hS.1 (hglobal L χ hχ) hlocal
    (Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hG χ hχ) 0
  obtain ⟨n, hn, -⟩ := h hb fun p O F hF =>
    (isZero_langlands_trunc hθω hG hGd hdual hη hL hS hcoeff hc hcL hb p O F).1 hF
  obtain ⟨n', hn'⟩ := exists_le_langlands hθω hG hGd hdual hη hL hS hcoeff hcorep hc hcL hT
  exact ⟨max n n', fun F => ⟨fun hF => T.ge_antitone (by simp) _ (hn F hF),
    fun hF => T.le_monotone (le_max_right _ _) _ (hn' F hF)⟩⟩

/-- Each coherent sheaf with nilpotent singular support is a **retract of the value of a compact
crystal**, if the left adjoint of the Langlands functor is fully faithful and compact crystals have
such values. -/
theorem exists_retract_langlands
    (hunit : ∀ (e : StableHomotopy (isStableCategory_qcoh (localSystems X BG)) ⥤
      StableHomotopy (isStableCategory_halfTwisted L)) (adj : e ⊣ StableHomotopy.map _ _ c),
        IsIso adj.unit)
    (h : ∀ {x : (LanglandsStatement.halfTwisted L : SSet.{u + 1}) _⦋0⦌},
      SSet.IsCardinalCompact.{u} Cardinal.aleph0.{u} x →
      c.app _ x ∈ (Prestack.supportedCoherent (localSystems X BG) (nilpotentSupport X Hd η)).obj _)
    {M : (Prestack.QCoh (localSystems X BG) : SSet.{u + 1}) _⦋0⦌}
    (hM : M ∈ (Prestack.supportedCoherent (localSystems X BG)
      (nilpotentSupport X Hd η)).obj _) :
    ∃ x, SSet.IsCardinalCompact.{u} Cardinal.aleph0.{u} x ∧ Nonempty (Retract
      (hoObj M : StableHomotopy (isStableCategory_qcoh _)) (hoObj (c.app _ x))) := by
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u}
    (hC := isStableCategory_halfTwisted L) (hD := isStableCategory_qcoh (localSystems X BG)) hc
  have := FurtherTheory.StableHomotopy.preservesCoproducts (isCocomplete_halfTwisted L) hc
    (hC := isStableCategory_halfTwisted L) (hD := isStableCategory_qcoh _)
  have : Algebra.Smooth k Hd := hGd.1
  obtain ⟨T, hT, -⟩ := CoarseFunctor.exists_tStructure_stableHomotopy
    (isStableCategory_qcoh (localSystems X BG)) (CoarseFunctor.isTStructure_connectiveSheaves
      (LanglandsSpectral.isPerfectArtinStack_localSystems (X := X) hGd hη).1)
  have hT (E) : T.le 0 E ↔ E.as.as ∈ connectiveSheaves (localSystems X BG) := hT E.as.as
  have hK (K : StableHomotopy (isStableCategory_halfTwisted L)) :=
    StableHomotopy.isCardinalCompact_iff (hC := isStableCategory_halfTwisted L)
      (isCocomplete_halfTwisted L) K.as.as
  have := CoarseFunctor.isRightAdjoint_map_of_hasLanglandsLaws hG hGd hη hS hcorep hcL hc
  let adj := Adjunction.ofIsRightAdjoint (StableHomotopy.map (isStableCategory_halfTwisted L)
    (isStableCategory_qcoh (localSystems X BG)) c)
  have := hunit _ adj
  obtain ⟨r, adj', _⟩ := exists_adjunction_isIso_counit hG hGd hη hL hc adj
  obtain ⟨n, hn⟩ := exists_bound_langlands hθω hG hGd hdual hη hL hcoeff hcorep hS hc hcL hT
  let t := halfTwistedTStructure hG L
  let Φ := StableHomotopy.map (isStableCategory_halfTwisted L)
    (isStableCategory_qcoh (localSystems X BG)) c
  have hle (m F) (hF : t.le m F) : T.le (m + n) (Φ.obj F) :=
    t.le_obj_obj T (V := 𝟭 _) (fun F => (hn F).2) (fun _ => id) hF
  have hge (m F) (hF : t.ge m F) : T.ge (m - n) (Φ.obj F) := by
    have : t.IsGE F m := ⟨hF⟩
    have := t.isGE_shift F m m 0
    have : T.IsGE ((Φ.obj F)⟦m⟧) (-n) := ⟨(T.ge (-n)).prop_of_iso
      ((Φ.commShiftIso m).app F) ((hn _).1 this.ge)⟩
    exact (T.isGE_of_shift _ (m - n) m (-n)).ge
  obtain ⟨K, hK', h⟩ := exists_retract_of_nilpotentSupport hG hGd hη hL hT adj adj'
    (fun K hK' G => bijective_map_of_isCardinalCompact hθω hG hGd hdual hη hL hS hcoeff hcorep hc
      hcL ((hK K).2 hK') hunit G) hle hge (fun K hK' => h ((hK K).2 hK')) (M := hoObj M) hM
  exact ⟨K.as.as, (hK K).2 hK', h⟩

end SatakeTheory.MainEquivalence

end
