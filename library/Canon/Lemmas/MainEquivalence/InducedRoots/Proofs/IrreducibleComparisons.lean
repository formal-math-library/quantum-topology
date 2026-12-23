import Canon.Lemmas.MainEquivalence.Hecke.Proofs.IrreducibleWords
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.LabelProducts
import Canon.Lemmas.MainEquivalence.HighestParts.DominantWeights
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.IrreducibleTurns
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.IsomorphicColours
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.WordsOfSums

/-!
# Comparisons of words from those of their labels

Let `M` be a Levi subgroup of a reductive group `G`.  The colours of graded representations of the
dual group of `G` and those of their highest parts are compared, and the comparisons are
isomorphisms on the chains that lose the degree.  If the products with irreducible labels are of the
same kind, then so are comparisons of words, first with irreducible labels, then with labels of one
degree each.

## Main results

* `MainEquivalence.exists_comparedWord_of_irreducible`: words with irreducible labels.
* `MainEquivalence.exists_comparedWord_of_degree`: words with labels of one degree each.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory HopfAlgebra DerivedGeometry FDComod
  InfinityCat LanglandsStatement LanglandsSpectral LanglandsTheory SSet SatakeTheory Opposite
  SatakeTheory.MainEquivalence SatakeTheory.HeckeKernel SatakeTheory.Tori SatakeTheory.ModuleFibre
  SatakeTheory.CoarseFunctor LanglandsStatement.HeckeActionOperad
open ClassicalLanglands hiding schemePrestack
open DerivedGeometry.Prestack (toPoint point)
open SatakeTheory.Parabolic (fixedIdeal innerAction)

namespace MainEquivalence

attribute [local instance] additiveColours

variable {k H H' Λ A A' Q : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [CommRing H']
  [HopfAlgebra k H'] [Algebra.FiniteType k H'] [ConnectedSpace (PrimeSpectrum H')]
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [ConnectedSpace (PrimeSpectrum A)]
  [CommRing A'] [HopfAlgebra k A'] [Algebra.FiniteType k A'] [ConnectedSpace (PrimeSpectrum A')]
  [CommRing Q] [HopfAlgebra k Q]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {x : point k ⟶ schemeDeRham X}
  (hH : IsReductive k H) (hH' : IsReductive k H')
  -- the Levi subgroup
  {P : Pinning k H Λ} {P' : Pinning k H' Λ} {μ : Λ →+ ℤ} (hμ : P.IsDominant μ) {p : H →ₐc[k] H'}
  (hp₀ : Function.Surjective p) (hker : RingHom.ker p = fixedIdeal (innerAction P.torus) μ)
  (hPt : P'.torus.comp p = P.torus) (hPp : P'.positiveRoots = {α ∈ P.positiveRoots | μ α = 0})
  -- its dual group
  (hA : IsReductive k A) (hA' : IsReductive k A') {T : BorelTorus k A (Module.Dual ℤ Λ)}
  {Pd : Pinning k A (Module.Dual ℤ Λ)}
  {Pd' : Pinning k A' (Module.Dual ℤ Λ)} {l : Module.Dual ℤ Λ →+ ℤ} (hl : T.IsDominant l)
  {π : A →ₐc[k] Q} {ι : Q →ₐc[k] A'} {ρ : A' →ₐc[k] Q} {ζ : A' →ₐc[k] AddMonoidAlgebra k ℤ}
  (hD : IsLeviDatum T.torus l π ι ρ ζ)
  (D : HighestPart ((AddMonoidAlgebra.mapDomainBialgHom k l).comp T.torus) (ι.comp π))
  (hT : Pd'.torus.comp (ι.comp π) = T.torus)
  (hpos : Pd'.positiveRoots = {α ∈ T.positiveRoots | l α = 0})
  (hPd : Pd.torus = T.torus) (hPdl : Pd.IsDominant (-l))
  (hPd' : Pd'.positiveRoots ⊆ Pd.positiveRoots)
  (hlρ : ∀ ν : Module.Dual ℤ Λ, ν (P.twoRho - P'.twoRho) = -l ν)
  (hdual : P.IsDual Pd) (hdual' : P'.IsDual Pd')
  {BG BM : Prestack k} {η : classifyingPoints k A ⟶ BG.obj} {η' : classifyingPoints k A' ⟶ BM.obj}
  (hη : IsClassifyingStack k A η) (hη' : IsClassifyingStack k A' η')
  -- the Satake functors
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {S' : representationFamily X BM ⟶ (automorphicFamily k H' X : SSet.{u + 1})}
  (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S)
  (hS' : IsSatakeMap P'.toBorelTorus Pd'.toBorelTorus η' S')
  -- the lines
  {L : StackLine (bunStack X (hopfGroup k H))} {L' R : StackLine (bunStack X (hopfGroup k H'))}
  (i : StackLine.Iso (L'.tensor (R.tensor R)) (L.pullback (bunHopfMap X p)))
  {χ : RatioFamily.{u, u + 1} L} {χ' : RatioFamily.{u, u + 1} L'} {hχ : IsDetRatio χ}
  {hχ' : IsDetRatio χ'} (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hG' : leftFibrations (nerveMap (HeckeChain.toBase χ' hχ')))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  (hL' : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H') (X := X))))
  (hF : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))
  (hF' : IsCoCartesianFibration (globalAutomorphicFamily.proj χ' hχ'))
  (z : RepresentationsAlone hχ S) (z' : RepresentationsAlone hχ' S')
  -- the degree of a chain
  {W : FDComod.{u, u} k H'} (hW : Module.finrank k W = 1)
  (hW' : FDComod.weightSpace P'.torus W (P.twoRho - P'.twoRho) = ⊤)
  -- the dual sheaves
  {G : _} (hR : IsRealisation η G) {G' : _} (hR' : IsRealisation η' G')
  {V : (levelRepresentations ((AddMonoidAlgebra.mapDomainBialgHom k l).comp
    T.torus)).FullSubcategoryᵒᵖ ⥤ sheafColours BG} [V.Braided]
  (hV : AreDual (((levelRepresentations _).ι ⋙ corestrict (graphHom (.id k A) 1).toCoalgHom) ⋙
    hR.sheaves) V)
  {V' : (levelRepresentations ((AddMonoidAlgebra.mapDomainBialgHom k l).comp
    T.torus)).FullSubcategoryᵒᵖ ⥤ sheafColours BM} [V'.Braided]
  (hV' : AreDual (D.functor ⋙ hR'.sheaves) V')
  -- the shifts
  {J : Discrete ℕ ⥤ sheafColours (point k)} [J.Monoidal]
  (hJ : ∀ n, ∃ E, Nonempty (E ⊗ J.obj n ≅ 𝟙_ _))
  (hJ' : ∀ (Y : Prestack k) (n : ℕ) (M N : Prestack.qcohHo.obj (op Y)),
    IsShift (Prestack.QCoh Y : SSet.{u + 1}) n M.as.as N.as.as →
      Nonempty ((toSheafColours Y).obj M ⊗ (colourPullback (toPoint Y)).obj (J.obj ⟨n⟩) ≅
        (toSheafColours Y).obj N))
  [Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}
  {K : SheafColours (indexFunctor (representationFamily.proj X BG)) (colourPullbacks hm)
    (labelledSpreads X BG) (firstLabels X BG) (secondLabels X BG)}
  (hK : K = (representationReading X BG hm).sheafColours rfl)
  {K' : SheafColours (indexFunctor (representationFamily.proj X BM)) (colourPullbacks hm)
    (labelledSpreads X BM) (firstLabels X BM) (secondLabels X BM)}
  (hK' : K' = (representationReading X BM hm).sheafColours rfl)
  {U : (levelRepresentations ((AddMonoidAlgebra.mapDomainBialgHom k l).comp
    T.torus)).FullSubcategory} {m : ℕ} {hU : HasWeight (degreeCocharacter k A) m U.obj}

include hA hl hD hT hpos hPd hPdl hPd' hV hV' hH hH' hμ hp₀ hker hPt hPp hlρ hdual hdual' hA' hη hη'
  hW hW' hJ hJ' hK hK' in
/-- **Comparisons of words with irreducible labels.** -/
theorem exists_comparedWord_of_irreducible
    (κ : LabelWord.ComparedLabels (z'.readings (sourceSatakeReadings i hS'.1 hG hG' hL' hF'))
      (z.readings (inducedSatakeReadings i hS.1 hG hG' hL hF)) K' K V' V J
        (fun w p => HasWeight (degreeCocharacter k A) w p.obj) hU)
    (hκ : κ.HasProducts (fun w {_ _} c => c.IsIsoLosing hG hG' W w) IsIrreducibleLabel)
    (a : LabelWord x (levelRepresentations ((AddMonoidAlgebra.mapDomainBialgHom k l).comp
      T.torus)).FullSubcategory) {d : Fin (a.length + 1) → ℕ}
    (h₀ : IsIrreducibleLabel (d 0) a.labels.1)
    (hd : ∀ j, IsIrreducibleLabel (d j.succ) (a.labels.2 j)) {w : ℕ} (hw : ∑ j, d j = w)
    (h : HasWeight (degreeCocharacter k A) w a.total.unop.obj) :
    ∃ c : ColourComparison (z'.readings (sourceSatakeReadings i hS'.1 hG hG' hL' hF'))
        (z.readings (inducedSatakeReadings i hS.1 hG hG' hL hF))
          ((LabelWord.colours K' V').obj (op (a : Paths (LabelWord x _))))
          ((LabelWord.coloursWith V K (J.obj ⟨w⟩)).obj (op (a : Paths (LabelWord x _)))),
      c.IsIsoLosing hG hG' W w ∧
        c.Commutes (κ.label h) (a.toTotal V' K') (a.toTotalWith V K (J.obj ⟨w⟩)) := by
  refine hκ.2.elim fun C hC => κ.exists_word (isEquivalence_pullImaged_of_isNodeBijective hG hG')
    (ColourReadings.isRead_sourceSatakeReadings i hS'.1 hG hG' hL' hF' hH' z')
    (ColourReadings.isRead_inducedSatakeReadings i hS.1 hG hG' hL hF hH z)
    (ColourReadings.hasProducts_sourceSatakeReadings i hS'.1 hG hG' hL' hF' hH' z')
    (splitsColours_representationFamily X BM) (splitsColours_representationFamily X BG)
    (I := IsIrreducibleLabel) ?_ hC.1 (𝒥 := fun w {_ _} c => c.IsIsoLosing hG hG' W w) hκ.1 hC.2 ?_
      ?_ a h₀ hd hw h
  · exact fun c => mem_weightSpace_unitObj (degreeCocharacter k A) c
  · exact fun h₁ h₂ _ _ h h' => h'.of_commutes hG hG' h h₁ h₂
  · intro Y _ hY _ _ h₀ he _ hw _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h' hδ ha₁ ha₂ hb₁ hb₂ hj₁ hj₂
      hx hy
    exact isIsoLosing_of_irreducible hA hl hD D hT hpos hPd hPdl hPd' hR hR' hV hV' hH hH' hμ hp₀
      hker hPt hPp hlρ hdual hdual' hA' hη hη' hS hS' i hG hG' hL hL' hF hF' z z' hW hW' hJ hJ' hK
        hK' hY h₀ he hw h h' hδ ha₁ ha₂ hb₁ hb₂ hj₁ hj₂ hx hy

include hA hl hD hT hpos hPd hPdl hPd' hV hV' hH hH' hμ hp₀ hker hPt hPp hlρ hdual hdual' hA' hη hη'
  hW hW' hJ hJ' hK hK' in
/-- **Comparisons of words with labels of one degree each.** -/
theorem exists_comparedWord_of_degree (hl₀ : ∀ ν, T.IsDominantWeight ν → 0 ≤ l ν)
    (κ : LabelWord.ComparedLabels (z'.readings (sourceSatakeReadings i hS'.1 hG hG' hL' hF'))
      (z.readings (inducedSatakeReadings i hS.1 hG hG' hL hF)) K' K V' V J
        (fun w p => HasWeight (degreeCocharacter k A) w p.obj) hU)
    (hκ : κ.HasProducts (fun w {_ _} c => c.IsIsoLosing hG hG' W w) IsIrreducibleLabel) {w : ℕ}
    {a : LabelWord x (levelRepresentations ((AddMonoidAlgebra.mapDomainBialgHom k l).comp
      T.torus)).FullSubcategory} (h : HasDegree a w) :
    ∃ c : ColourComparison (z'.readings (sourceSatakeReadings i hS'.1 hG hG' hL' hF'))
        (z.readings (inducedSatakeReadings i hS.1 hG hG' hL hF))
          ((LabelWord.colours K' V').obj (op (a : Paths (LabelWord x _))))
          ((LabelWord.coloursWith V K (J.obj ⟨w⟩)).obj (op (a : Paths (LabelWord x _)))),
      c.IsIsoLosing hG hG' W w ∧ c.Commutes (κ.label h.hasWeight_total) (a.toTotal V' K')
        (a.toTotalWith V K (J.obj ⟨w⟩)) := by
  have : Algebra.Smooth k A := hA.1
  have : Algebra.Smooth k A' := hA'.1
  have := hR.additive_sheaves
  have := hR'.additive_sheaves
  have : MonoidalPreadditive (sheafColours BG) := monoidalPreadditive_colours _
  have : MonoidalPreadditive (sheafColours BM) := monoidalPreadditive_colours _
  have : V.Additive := hV.additive
  have : V'.Additive := hV'.additive
  exact κ.exists_word_of_irreducible i hG hG' hH hH' hS.1 hS'.1 hL hL' hF hF' z z' hK hK' hA
    (subsingleton_of_weightSpace_eq_bot hA hl₀) (fun h => h.hasWeight_total)
      (fun a _ h₀ hd _ hw h => exists_comparedWord_of_irreducible hH hH' hμ hp₀ hker hPt hPp hA hA'
        hl hD D hT hpos hPd hPdl hPd' hlρ hdual hdual' hη hη' hS hS' i hG hG' hL hL' hF hF' z z' hW
          hW' hR hR' hV hV' hJ hJ' hK hK' κ hκ a h₀ hd hw h) h

end MainEquivalence

end
