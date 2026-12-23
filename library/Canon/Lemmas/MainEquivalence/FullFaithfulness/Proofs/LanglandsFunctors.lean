import Canon.Lemmas.MainEquivalence.HeckeAtPoints.Proofs.RightAdjointDegrees
import Canon.Lemmas.MainEquivalence.TStructure.Degrees
import Canon.Lemmas.MainEquivalence.TStructure.Proofs.BundleDegrees
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.LanglandsBound

/-!
# Full faithfulness of Langlands functors

A Langlands functor `c` with a fully faithful left adjoint is bijective on maps to compact
half-twisted crystals, if it raises degrees by a bounded number and kills no half-twisted crystal
other than zero at which the values of all representations at a point have one bound from below on
each smooth chart.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.6.

## Main results

* `SatakeTheory.MainEquivalence.bijective_map_of_hasLanglandsLaws`
-/

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands DerivedGeometry DerivedGeometry.Prestack
  InfinityCat LanglandsTheory LanglandsSpectral LanglandsStatement SatakeTheory.CoarseFunctor SSet
  Triangulated Limits
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [Algebra.FiniteType k Hd]
  [ConnectedSpace (PrimeSpectrum Hd)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ)}
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {L : StackLine (bunStack X (hopfGroup k H))}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}

/-- **Full faithfulness of Langlands functors** on compact objects. -/
theorem bijective_map_of_hasLanglandsLaws (hG : HopfAlgebra.IsReductive k H)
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
    {F : StableHomotopy (isStableCategory_halfTwisted L)} (hF : factorsFiniteSums.{u} _ F)
    (G : StableHomotopy (isStableCategory_halfTwisted L)) :
    Function.Bijective ((StableHomotopy.map (isStableCategory_halfTwisted L)
      (isStableCategory_qcoh (localSystems X BG)) c).map : (G ⟶ F) → _) := by
  have : Algebra.Smooth k Hd := hGd.1
  have hK := isStableCategory_halfTwisted L
  have hD := isStableCategory_qcoh (localSystems X BG)
  have := hK.quasicategory
  have := hD.quasicategory
  -- the right adjoint
  obtain ⟨r, ⟨adj'⟩⟩ := IsCompactlyGenerated.exists_adjunction
    (K := ⟨halfTwisted L, hK.quasicategory⟩) (L := ⟨QCoh (localSystems X BG), hD.quasicategory⟩)
    (Joint.isCompactlyGenerated_halfTwisted hG L hL) (isPerfectArtinStack_localSystems hGd hη).2.1
    ⟨c⟩ hc'
  obtain ⟨m, hm⟩ := (isEventuallyCoconnective_iff hT
    (X := (StableHomotopy.map hK hD c).obj F)).1 (isEventuallyCoconnective_of_hasLanglandsLaws
      hG hGd hη hL hS hcoeff hc' hc (F := F.as.as)
        ((Vanishing.factorsFiniteSums_iff_isCardinalCompact (isCocomplete_halfTwisted L) _).1 hF))
  obtain ⟨χ, hχ, h⟩ := exists_map_satakeAt_iso hG hGd hη hS hc
  -- a point of the curve
  obtain ⟨hlocal, hglobal⟩ := leftFibrations_chains (X := X) hG
  obtain ⟨b, hb⟩ := exists_isColourValue hS.1 (hglobal L χ hχ) hlocal
    (Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hG χ hχ) 0
  obtain ⟨y⟩ := Tori.nonempty_curvePoint X
  let x (_ : Labels.{u} 0) : testScheme (CommAlgCat.of k k) ⟶ X := Over.mkIdTerminal.from _ ≫ y
  have hV (O : RepresentationSheaf X η) := StableHomotopy.exists_isTriangulated_map
    (hC := hK) (hD := hK) (preservesSmallColimits_actionAtPoint x O.1 hG hb)
  choose _ _ using hV
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := hK) (hD := hD) hc'
  exact adj.bijective_map_of_isZero adj'.homotopyCategoryAdjunction
    (boundedValues (satakeAt η b x) (chartValues L)) (fun F hF h₀ => hker hb x F (fun O => by
      obtain ⟨w, -, i⟩ := h hb x O
      exact .of_iso (isZero_tensorClass w h₀) (i F).some) hF)
    (boundedValues_of_compact hG (hS := hS) hL hb x hF) (fun w => ⟨m - n, fun O i hi =>
      ((isReadOn_halfTwistedTStructure hG L).ge_iff _ _).1 (ge_satakeAt_rightAdjoint hG hη
        (hS := hS) hb x hc' (h hb x) hT hn adj'.homotopyCategoryAdjunction O hm) w i hi⟩) G

end SatakeTheory.MainEquivalence

end
