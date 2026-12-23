import Canon.Lemmas.LanglandsSpectral.LS.Proofs.ParabolicClause
import Canon.Lemmas.MainEquivalence.Coherent.BoundedSums
import Canon.Lemmas.MainEquivalence.Coherent.Proofs.CoherentSums
import Canon.Lemmas.MainEquivalence.CompactValues.Proofs.RightAdjoint
import Canon.Lemmas.MainEquivalence.HeckeAtPoints.Proofs.RightAdjointDegrees
import Canon.Lemmas.MainEquivalence.TStructure.Degrees
import Canon.Lemmas.MainEquivalence.TStructure.Proofs.BundleDegrees
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.LanglandsBound

/-!
# Values of Langlands functors are coherent

A Langlands functor `c` with a fully faithful left adjoint sends compact half-twisted crystals to
coherent sheaves on the local systems, if it raises degrees by a bounded number and kills no
half-twisted crystal other than zero at which the values of all representations at a point have one
bound from below on each smooth chart.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.6.

## Main results

* `SatakeTheory.MainEquivalence.mem_supportedCoherent_of_hasLanglandsLaws`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Limits Opposite ClassicalLanglands DerivedGeometry
  DerivedGeometry.Prestack LanglandsTheory LanglandsSpectral LanglandsStatement
  SatakeTheory.CoarseFunctor SSet Triangulated
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [Algebra.FiniteType k Hd]
  [ConnectedSpace (PrimeSpectrum Hd)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ)}
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {L : StackLine (bunStack X (hopfGroup k H))}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}

/-- **Values of Langlands functors at compact objects are coherent.** -/
theorem mem_supportedCoherent_of_hasLanglandsLaws (hG : HopfAlgebra.IsReductive k H)
    (hGd : HopfAlgebra.IsReductive k Hd) (hη : IsClassifyingStack k Hd η) (hL : IsDetLine L)
    (hS : IsSatakeMap P Pd η S) {coeff : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (point k)}
    (hcoeff : IsCompactlyCorepresented coeff)
    {c : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (localSystems X BG)}
    (hc' : SSet.PreservesSmallColimits.{u} c) (hc : HasLanglandsLaws η S coeff c)
    {T : TStructure (StableHomotopy (isStableCategory_qcoh (localSystems X BG)))}
    (hT : ∀ E, T.le 0 E ↔ E.as.as ∈ connectiveSheaves (localSystems X BG)) {n : ℤ}
    (hn : ∀ F, (halfTwistedTStructure hG L).le 0 F → T.le n ((StableHomotopy.map
      (isStableCategory_halfTwisted L) (isStableCategory_qcoh (localSystems X BG)) c).obj F))
    {e : StableHomotopy (isStableCategory_qcoh (localSystems X BG)) ⥤
      StableHomotopy (isStableCategory_halfTwisted L)}
    (adj : e ⊣ StableHomotopy.map (isStableCategory_halfTwisted L)
      (isStableCategory_qcoh (localSystems X BG)) c) [IsIso adj.unit]
    (hker : ∀ {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
      {hG' : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))} {b}, IsColourValue hS.1 hG' b →
      ∀ x F, (∀ O, IsZero ((StableHomotopy.map (isStableCategory_halfTwisted L)
          (isStableCategory_qcoh (localSystems X BG)) c).obj ((satakeAt η b x O).obj F))) →
        boundedValues (satakeAt η b x) (chartValues L) F → IsZero F)
    {F : (halfTwisted L : SSet.{u + 1}) _⦋0⦌}
    (hF : SSet.IsCardinalCompact.{u} Cardinal.aleph0.{u} F) :
    c.app _ F ∈ (supportedCoherent (localSystems X BG) ⊤).obj (op ⦋0⦌) := by
  have : Algebra.Smooth k Hd := hGd.1
  have hY := isPerfectArtinStack_localSystems (X := X) hGd hη
  have hYq := (isQuasiSmoothStack_and_atlas_localSystems X hGd BG η hη).1
  have hCc := isCocomplete_halfTwisted L
  have hK := isStableCategory_halfTwisted L
  have hD := isStableCategory_qcoh (localSystems X BG)
  have : HasCoproducts.{u} (StableHomotopy hK) :=
    FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1} hCc
  have : HasCoproducts.{u} (StableHomotopy hD) :=
    FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1} (isCocomplete_qcoh _)
  let A : StableHomotopy hK := hoObj F
  have hA : factorsFiniteSums.{u} _ A :=
    (Vanishing.factorsFiniteSums_iff_isCardinalCompact hCc _).2 hF
  -- the value is bounded
  have ht := isReadOn_halfTwistedTStructure hG L
  obtain ⟨a, ha⟩ := ht.exists_isLE_of_factorsFiniteSums hA
  obtain ⟨m, hm⟩ := (isEventuallyCoconnective_iff hT (X := (StableHomotopy.map hK hD c).obj A)).1
    (isEventuallyCoconnective_of_hasLanglandsLaws hG hGd hη hL hS hcoeff hc' hc hF)
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := hK) (hD := hD) hc'
  have h₁ : T.le (a + n) ((StableHomotopy.map hK hD c).obj A) :=
    TStructure.le_obj_obj (V := 𝟭 _) _ T hn (fun _ h => h) ha.le
  -- the representations at a point of the curve
  obtain ⟨χ, hχ, h⟩ := exists_map_satakeAt_iso hG hGd hη hS hc
  obtain ⟨hlocal, hglobal⟩ := leftFibrations_chains (X := X) hG
  obtain ⟨b, hb⟩ := exists_isColourValue hS.1 (hglobal L χ hχ) hlocal
    (Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hG χ hχ) 0
  obtain ⟨y⟩ := Tori.nonempty_curvePoint X
  let x (_ : Labels.{u} 0) : testScheme (CommAlgCat.of k k) ⟶ X := Over.mkIdTerminal.from _ ≫ y
  have hV (O : RepresentationSheaf X η) := preservesSmallColimits_actionAtPoint x O.1 hG hb
  choose _ _ using fun O => StableHomotopy.exists_isTriangulated_map (hC := hK) (hD := hK) (hV O)
  have (O : RepresentationSheaf X η) (J : Type u) :
      PreservesColimitsOfShape (Discrete J) (satakeAt η b x O) :=
    FurtherTheory.StableHomotopy.preservesCoproducts hCc (hV O) J
  -- its right adjoint
  obtain ⟨r, adj', _⟩ := exists_adjunction_isIso_counit hG hGd hη hL hc' adj
  have hr {M m} (hM : T.ge m M) (w : Chart (squareRootGerbe L)) :
      vanishBelow (satakeAt η b x) (chartValues L w) (m - n) (r.obj M) := fun O j hj =>
    (ht.ge_iff _ _).1 (ge_satakeAt_rightAdjoint hG hη (hS := hS) hb x hc' (h hb x) hT hn adj' O hM)
      w j hj
  refine mem_supportedCoherent_of_forall_sigma (F := (StableHomotopy.map hK hD c).obj A) hYq hT hY
    h₁ hm fun E _ m hE f => ?_
  exact exists_sigmaRestrict_eq_of_vanishBelow (a := fun _ => m - n) adj'
    (fun F hF h₀ => hker hb x F (fun O => by
      obtain ⟨w, -, i⟩ := h hb x O
      exact .of_iso (isZero_tensorClass w h₀) (i F).some) hF)
    (fun w i => hr (hE i) w) (fun w => hr (ge_sigma_of_isQuasiSmoothStack hYq hT hY.1 hE) w) hA f

end SatakeTheory.MainEquivalence

end
