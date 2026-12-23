import Canon.Lemmas.MainEquivalence.Hecke.Proofs.WordComparisons
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.DeterminedWords
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.IrreducibleComparisons
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.RepresentationLabels

/-!
# Comparisons of words of representations and of their highest parts

Let `M` be a Levi subgroup of a reductive group `G`, with Satake functors that belong together.
Words of graded representations of the dual group of `G` have colours for `G`, and colours for `M`
by their highest parts.  We compare them, up to shifts, compatibly with maps of words and with
further labels.  The comparisons are isomorphisms on the chains that lose the degree of the word.

## Main results

* `MainEquivalence.exists_comparedWords_of_labels`: comparisons of words from those of labels.
* `MainEquivalence.exists_comparedRepresentations`: comparisons of words of representations.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory HopfAlgebra DerivedGeometry FDComod
  InfinityCat LanglandsStatement LanglandsSpectral LanglandsTheory SSet SatakeTheory Opposite
  SatakeTheory.MainEquivalence SatakeTheory.HeckeKernel SatakeTheory.Tori SatakeTheory.ModuleFibre
  SatakeTheory.CoarseFunctor
open ClassicalLanglands hiding schemePrestack
open DerivedGeometry.Prestack (toPoint point)
open SatakeTheory.Parabolic (fixedIdeal innerAction)

namespace MainEquivalence

variable {k H H' Λ A A' Q : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [CommRing H']
  [HopfAlgebra k H'] [Algebra.FiniteType k H'] [ConnectedSpace (PrimeSpectrum H')]
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [ConnectedSpace (PrimeSpectrum A)]
  [CommRing A'] [HopfAlgebra k A'] [Algebra.FiniteType k A'] [ConnectedSpace (PrimeSpectrum A')]
  [CommRing Q] [HopfAlgebra k Q]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (x : point k ⟶ schemeDeRham X)
  (hH : IsReductive k H) (hH' : IsReductive k H')
  -- the Levi subgroup
  {P : Pinning k H Λ} {P' : Pinning k H' Λ} {μ : Λ →+ ℤ} (hμ : P.IsDominant μ) {p : H →ₐc[k] H'}
  (hp₀ : Function.Surjective p) (hker : RingHom.ker p = fixedIdeal (innerAction P.torus) μ)
  (hPt : P'.torus.comp p = P.torus) (hPp : P'.positiveRoots = {α ∈ P.positiveRoots | μ α = 0})
  -- its dual group
  (hA : IsReductive k A) (hA' : IsReductive k A') {T : BorelTorus k A (Module.Dual ℤ Λ)}
  {Pd : Pinning k A (Module.Dual ℤ Λ)}
  {Pd' : Pinning k A' (Module.Dual ℤ Λ)} {l : Module.Dual ℤ Λ →+ ℤ} (hl : T.IsDominant l)
  (hl₀ : ∀ ν, T.IsDominantWeight ν → 0 ≤ l ν)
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
  {θ : X.left.Modules} (hθ : Scheme.Modules.IsLocallyFreeOfRank 1 θ)
  (hθω : Nonempty (Scheme.Modules.tensorObj θ θ ≅ Scheme.canonicalBundle X.hom))
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {S' : representationFamily X BM ⟶ (automorphicFamily k H' X : SSet.{u + 1})}
  (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S)
  (hS' : IsSatakeMap P'.toBorelTorus Pd'.toBorelTorus η' S')
  (h : IsLeviSatake P P' μ p Pd Pd' η η' θ S S')
  -- the lines
  {hp : ∀ a ∈ fixedIdeal (innerAction P.torus) μ, p a = 0}
  {L : StackLine (bunStack X (hopfGroup k H))} {L' R : StackLine (bunStack X (hopfGroup k H'))}
  (i : StackLine.Iso (L'.tensor (R.tensor R)) (L.pullback (bunHopfMap X p)))
  (hRθ : R = radicalLine _ hp hθ)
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
  (hV : DualPairing (levelValues _ ⋙ hR.sheaves) V)
  {V' : (levelRepresentations ((AddMonoidAlgebra.mapDomainBialgHom k l).comp
    T.torus)).FullSubcategoryᵒᵖ ⥤ sheafColours BM} [V'.Braided]
  (hV' : DualPairing (D.functor ⋙ hR'.sheaves) V')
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
  -- a label with an invertible highest part
  {U : (levelRepresentations ((AddMonoidAlgebra.mapDomainBialgHom k l).comp
    T.torus)).FullSubcategory} {m : ℕ} (hU : HasWeight (degreeCocharacter k A) m U.obj)
  (hm₀ : 0 < m) {d : A} {g : GroupLike k (ParabolicFunctions T.torus l)}
  (hd : IsCellFunction T.torus l d g) (hg : IsGroupLikeElem k (ι (π d)))
  (i₀ : D.functor.obj U ≅ characterObj _ hg)

omit [Algebra.FiniteType k A] [ConnectedSpace (PrimeSpectrum A)] in
include hH hH' hp₀ hA' hT hlρ hdual' hη' hW hW' hR' hV' hK hK' in
/-- **Comparisons of words** from comparisons of labels and from comparisons of the colours of words
that agree with them where all labels are equal. -/
theorem exists_comparedWords_of_labels
    (κ : LabelWord.ComparedLabels (z'.readings (sourceSatakeReadings i hS'.1 hG hG' hL' hF'))
      (z.readings (inducedSatakeReadings i hS.1 hG hG' hL hF)) K' K V' V J
        (fun w p => HasWeight (degreeCocharacter k A) w p.obj) hU)
    (hE : ∀ {w : ℕ} {a : LabelWord x (levelRepresentations ((AddMonoidAlgebra.mapDomainBialgHom k
      l).comp T.torus)).FullSubcategory} (h : HasDegree a w), ∃ c : ColourComparison
        (z'.readings (sourceSatakeReadings i hS'.1 hG hG' hL' hF'))
        (z.readings (inducedSatakeReadings i hS.1 hG hG' hL hF))
          ((LabelWord.colours K' V').obj (op (a : Paths (LabelWord x _))))
          ((LabelWord.coloursWith V K (J.obj ⟨w⟩)).obj (op (a : Paths (LabelWord x _)))),
      c.IsIsoLosing hG hG' W w ∧ c.Commutes (κ.label h.hasWeight_total) (a.toTotal V' K')
        (a.toTotalWith V K (J.obj ⟨w⟩))) :
    ∃ κ' : LabelWord.ComparedWords (z'.readings (sourceSatakeReadings i hS'.1 hG hG' hL' hF'))
      (z.readings (inducedSatakeReadings i hS.1 hG hG' hL hF)) K' K
      V' V J (fun w a => HasDegree (x := x) a w) U m,
    ∀ {w : ℕ} {a} (h : HasDegree a w), (κ'.word h).IsIsoLosing hG hG' W w := by
  refine (LabelWord.exists_comparedWords (x := x)
    (isEquivalence_pullImaged_of_isNodeBijective hG hG')
    (ColourReadings.isRead_sourceSatakeReadings i hS'.1 hG hG' hL' hF' hH' z')
    (ColourReadings.isRead_inducedSatakeReadings i hS.1 hG hG' hL hF hH z)
    (ColourReadings.hasProducts_sourceSatakeReadings i hS'.1 hG hG' hL' hF' hH' z')
    (splitsColours_representationFamily X BM) (splitsColours_representationFamily X BG) κ
    (fun {w p} h => by
      have h₁ := hU.tensor h
      rw [add_comm] at h₁
      exact_mod_cast h₁)
    (𝒟 := fun w a => HasDegree a w) (fun {w a} h => h.hasWeight_total)
    (𝒥 := fun {w a} c => c.IsIsoLosing hG hG' W w) hE ?_).elim fun κ' hκ' => ⟨κ', fun h => hκ'.2 h⟩
  have hψ : ((AddMonoidAlgebra.mapDomainBialgHom k l).comp Pd'.torus).comp (ι.comp π) =
      (AddMonoidAlgebra.mapDomainBialgHom k l).comp T.torus := by
    rw [BialgHom.comp_assoc, hT]
  intro w a b ha hb r c d S₁ t₁ ht₁ e hc hd
  exact (hE ha).elim fun c₀ h₀ => LabelWord.eq_of_commutes_total hH hH' hA' hdual'
    (IsIntegralHom.SpecMap_iff.2 (RingHom.isIntegral_of_surjective _ hp₀)) hη' hS.1 hS' i hG hG' hL
    hL' hF hF' z z' hW hW' hlρ D hψ hR' hV'.areDual hK hK' ha hb r h₀.1 ht₁ hc hd

include hH hH' hμ hp₀ hker hPt hPp hA hA' hl hl₀ hD hT hpos hPd hPdl hPd' hlρ hdual hdual' hη hη'
  hθω hS hS' h hRθ hW hW' hR hR' hV hV' hJ hJ' hU hm₀ hd i₀ hK hK' in
/-- **Comparisons of words of representations** and of their highest parts. -/
theorem exists_comparedRepresentations :
    ∃ κ : LabelWord.ComparedWords (z'.readings (sourceSatakeReadings i hS'.1 hG hG' hL' hF'))
      (z.readings (inducedSatakeReadings i hS.1 hG hG' hL hF)) K' K
      V' V J (fun w a => HasDegree (x := x) a w) U m,
    ∀ {w : ℕ} {a} (h : HasDegree a w), (κ.word h).IsIsoLosing hG hG' W w := by
  subst hRθ
  refine (exists_comparedLabels hH hH' hμ hp₀ hker hPt hPp hA hA' hl hl₀ hD D hT hpos hPd hPdl
    hPd' hlρ hdual hdual' hη hη' hθ hθω hS hS' h i hG hG' hL hL' hF hF' z z' hW hW' hR hR' hV hV' hJ
      hJ' hU hm₀ hd hg i₀ hK hK').elim fun κ hκ => ?_
  exact exists_comparedWords_of_labels x hH hH' hp₀ hA' D hT hlρ hdual' hη' hS hS' i hG hG' hL
    hL' hF hF' z z' hW hW' hR' hV' hK hK' hU κ fun h => exists_comparedWord_of_degree hH hH' hμ hp₀
      hker hPt hPp hA hA' hl hD D hT hpos hPd hPdl hPd' hlρ hdual hdual' hη hη' hS hS' i hG hG' hL
        hL' hF hF' z z' hW hW' hR hR' hV.areDual hV'.areDual hJ hJ' hK hK' hl₀ κ hκ h

end MainEquivalence

end
