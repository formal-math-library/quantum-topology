import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.DeterminedKernels
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.LabelsOfKernels
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.LargestKernels
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.SheafLetters
import Canon.Lemmas.MainEquivalence.Reducible.DualFunctors
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.DeepWord

/-!
# Comparisons of graded representations and their highest parts

Let `M` be a Levi subgroup of a reductive group `G`, with Satake functors that belong together.  The
colours of graded representations of the dual group of `G` are compared with those of their highest
parts, up to shifts.  The comparisons are isomorphisms on the chains that lose the degree, and their
products with a given label, whose highest part is a character, are of the same kind.

## Main result

* `MainEquivalence.exists_comparedLabels`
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

attribute [local instance] quasicategory_dgAlgebra

/-- Representations have functors with dual values. -/
private theorem exists_dualSheaves {k A 𝒮 : Type*} [Field k] [CommRing A] [HopfAlgebra k A]
    [Category* 𝒮] [MonoidalCategory 𝒮] [BraidedCategory 𝒮] (S : FDComod k A ⥤ 𝒮) [S.Monoidal] :
    ∃ (V : (FDComod k A)ᵒᵖ ⥤ 𝒮) (_ : V.Monoidal), Nonempty (DualPairing S V) :=
  exists_dualPairing S fun U => (FDComod.nonempty_hasRightDual U).elim fun _ =>
    ⟨_, ⟨letI := BraidedCategory.exactPairing_swap U Uᘁ; Functor.Monoidal.mapExactPairing S Uᘁ U⟩⟩

variable {k H H' Λ A A' Q : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [CommRing H']
  [HopfAlgebra k H'] [Algebra.FiniteType k H'] [ConnectedSpace (PrimeSpectrum H')]
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [ConnectedSpace (PrimeSpectrum A)]
  [CommRing A'] [HopfAlgebra k A'] [ConnectedSpace (PrimeSpectrum A')]
  [CommRing Q] [HopfAlgebra k Q]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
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
  {L : StackLine (bunStack X (hopfGroup k H))} {L' : StackLine (bunStack X (hopfGroup k H'))}
  (i : StackLine.Iso (L'.tensor ((radicalLine _ hp hθ).tensor (radicalLine _ hp hθ)))
    (L.pullback (bunHopfMap X p)))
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
  -- a label with an invertible highest part
  {U : (levelRepresentations ((AddMonoidAlgebra.mapDomainBialgHom k l).comp
    T.torus)).FullSubcategory} {m : ℕ} (hU : HasWeight (degreeCocharacter k A) m U.obj)
  (hm₀ : 0 < m) {d : A} {g : GroupLike k (ParabolicFunctions T.torus l)}
  (hd : IsCellFunction T.torus l d g) (hg : IsGroupLikeElem k (ι (π d)))
  (i₀ : D.functor.obj U ≅ characterObj _ hg)
  -- colours
  {hm : IsCoCartesianFamily (moduleFamilyProj k)}
  {K : SheafColours (indexFunctor (representationFamily.proj X BG)) (colourPullbacks hm)
    (labelledSpreads X BG) (firstLabels X BG) (secondLabels X BG)}
  (hK : K = (representationReading X BG hm).sheafColours rfl)
  {K' : SheafColours (indexFunctor (representationFamily.proj X BM)) (colourPullbacks hm)
    (labelledSpreads X BM) (firstLabels X BM) (secondLabels X BM)}
  (hK' : K' = (representationReading X BM hm).sheafColours rfl)

include hH hH' hμ hp₀ hker hPt hPp hA hA' hl hl₀ hD hT hpos hPd hPdl hPd' hlρ hdual hdual' hη hη'
  hθω hS hS' h hW hW' hR hR' hV hV' hJ hJ' hU hm₀ hd i₀ hK hK' in
/-- **Comparisons of graded representations and their highest parts.** -/
theorem exists_comparedLabels :
    ∃ κ : LabelWord.ComparedLabels (z'.readings (sourceSatakeReadings i hS'.1 hG hG' hL' hF'))
        (z.readings (inducedSatakeReadings i hS.1 hG hG' hL hF)) K' K V' V J
        (fun w p => HasWeight (degreeCocharacter k A) w p.obj) hU,
      κ.HasProducts (fun w {_ _} c => c.IsIsoLosing hG hG' W w) IsIrreducibleLabel := by
  refine (exists_isActionKernel hS'.1.choose hG' (id : Fin (0 + 1) → _) hL').elim fun 𝒦' h𝒦' => ?_
  refine (exists_isActionKernel hS.1.choose hG (id : Fin (0 + 1) → _) hL).elim fun 𝒦 h𝒦 => ?_
  refine (nonempty_sheafLetters_source i hS'.1 hG hG' hL' hF' hK' hH' z' h𝒦').elim fun l' => ?_
  refine (nonempty_sheafLetters_induced i hS.1 hG hG' hL hF hK hH z h𝒦).elim fun l₁ => ?_
  refine (exists_sheafTensor hH' hS' i hG hG' hL' hF' z' hK' l').elim fun v hv => ?_
  have hP : (z'.readings (sourceSatakeReadings i hS'.1 hG hG' hL' hF')).HasProducts :=
    ColourReadings.hasProducts_sourceSatakeReadings i hS'.1 hG hG' hL' hF' hH' z'
  refine (ColourComparison.exists_crossTensor
    (fun o ho => isEquivalence_pullImaged_of_isNodeBijective (i := i) hG hG' o ho)
    (ColourReadings.isRead_sourceSatakeReadings i hS'.1 hG hG' hL' hF' hH' z')
    (ColourReadings.isRead_inducedSatakeReadings i hS.1 hG hG' hL hF hH z) hP
    (splitsColours_representationFamily X BM) (splitsColours_representationFamily X BG)
    (isKernelFunctor_kernelSheaves i hG hG' 0) (hasTuples_representationFamily X BM)
      (hasTuples_representationFamily X BG) hK' hK l' l₁ hv).elim fun t ht => ?_
  refine (exists_dualSheaves hR'.sheaves).elim fun V₀ hV₀ => hV₀.elim fun _ hV₀ => hV₀.elim
    fun hV₀ => ?_
  refine (exists_largestKernels hH hH' hμ hp₀ hker hPt hPp hA hA' hl hD D hT hpos hPd hPdl hPd' hlρ
    hdual hdual' hη hη' hS hS' h hW hW' hR hR' hV.areDual hV₀.areDual hJ hJ' hK hK' h𝒦 h𝒦' ht).elim
      fun T₀ ha => ha.elim fun a ha => ?_
  exact exists_comparedLabels_of_largestParts hH' hA hA' hl hl₀ hD D hT hpos hdual' hη'
    ⟨⟨θ, hθ.isInvertible⟩, hθω.some⟩ hS' hL'
    (ColourReadings.isRead_sourceSatakeReadings i hS'.1 hG hG' hL' hF' hH' z')
    (ColourReadings.isRead_inducedSatakeReadings i hS.1 hG hG' hL hF hH z) hP
    (splitsColours_representationFamily X BM) (splitsColours_representationFamily X BG) h𝒦' l' l₁ ht
    hR' hV₀ hV' T₀ a ha hU hm₀ hd hg i₀

end MainEquivalence

end
