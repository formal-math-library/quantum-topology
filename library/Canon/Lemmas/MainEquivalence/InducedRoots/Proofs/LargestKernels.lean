import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.ComparedKernels
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.DegreeLosses
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.FactoredDegrees
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.JoinedLosses
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.LosingPoles
import Canon.Lemmas.MainEquivalence.Kernels.GradedParts
import Canon.Lemmas.MainEquivalence.Kernels.OppositeFunctors

/-!
# The kernels of highest parts are largest parts

Let `M` be a Levi subgroup of a reductive group `G`, with Satake functors that belong together.  The
representations of the dual group of `G` with a degree have highest parts, representations of the
dual group of `M`.  On the chains of bundles of `M` the kernels of the highest parts are largest
parts of those of the representations, up to shifts.

See more: Gaitsgory and Raskin, *Proof of the geometric Langlands conjecture I*, Section 1.5.

## Main result

* `MainEquivalence.exists_largestKernels`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra DerivedGeometry Opposite InfinityCat
  MonoidalCategory LanglandsStatement LanglandsSpectral LanglandsTheory SSet SatakeTheory TensorCat
  FDComod SatakeTheory.MainEquivalence SatakeTheory.CoarseFunctor SatakeTheory.Tori
open ClassicalLanglands hiding schemePrestack
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack (isStableCategory_qcoh toPoint point)
open LanglandsTheory.RanTuples (Labels)
open SatakeTheory.Parabolic (fixedIdeal innerAction)

namespace MainEquivalence

attribute [local instance] additiveColours quasicategory_dgAlgebra

variable {k H H' Λ A A' Q : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [CommRing H']
  [HopfAlgebra k H'] [Algebra.FiniteType k H'] [ConnectedSpace (PrimeSpectrum H')]
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [ConnectedSpace (PrimeSpectrum A)] [CommRing A'] [HopfAlgebra k A']
  [ConnectedSpace (PrimeSpectrum A')] [CommRing Q] [HopfAlgebra k Q]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] (hH : IsReductive k H)
  (hH' : IsReductive k H')
  -- the Levi subgroup
  {P : Pinning k H Λ} {P' : Pinning k H' Λ} {μ : Λ →+ ℤ} (hμ : P.IsDominant μ) {p : H →ₐc[k] H'}
  (hp : Function.Surjective p) (hker : RingHom.ker p = fixedIdeal (innerAction P.torus) μ)
  (hPt : P'.torus.comp p = P.torus) (hPp : P'.positiveRoots = {α ∈ P.positiveRoots | μ α = 0})
  -- its dual group
  (hA : IsReductive k A) (hA' : IsReductive k A') {T : BorelTorus k A (Module.Dual ℤ Λ)}
  {Pd : Pinning k A (Module.Dual ℤ Λ)} {Pd' : Pinning k A' (Module.Dual ℤ Λ)}
  {l : Module.Dual ℤ Λ →+ ℤ} (hl : T.IsDominant l) {π : A →ₐc[k] Q} {ι : Q →ₐc[k] A'}
  {ρ : A' →ₐc[k] Q} {ζ : A' →ₐc[k] AddMonoidAlgebra k ℤ} (hD : IsLeviDatum T.torus l π ι ρ ζ)
  (D : HighestPart ((AddMonoidAlgebra.mapDomainBialgHom k l).comp T.torus) (ι.comp π))
  (hT : Pd'.torus.comp (ι.comp π) = T.torus)
  (hpos : Pd'.positiveRoots = {α ∈ T.positiveRoots | l α = 0}) (hPd : Pd.torus = T.torus)
  (hPdl : Pd.IsDominant (-l)) (hPd' : Pd'.positiveRoots ⊆ Pd.positiveRoots)
  (hlρ : ∀ ν : Module.Dual ℤ Λ, ν (P.twoRho - P'.twoRho) = -l ν)
  (hdual : P.IsDual Pd) (hdual' : P'.IsDual Pd')
  {BG BM : Prestack k} {η : classifyingPoints k A ⟶ BG.obj} {η' : classifyingPoints k A' ⟶ BM.obj}
  (hη : IsClassifyingStack k A η) (hη' : IsClassifyingStack k A' η')
  -- the Satake functors
  {θ : X.left.Modules} {hθ : Scheme.Modules.IsLocallyFreeOfRank 1 θ}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {S' : representationFamily X BM ⟶ (automorphicFamily k H' X : SSet.{u + 1})}
  (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S)
  (hS' : IsSatakeMap P'.toBorelTorus Pd'.toBorelTorus η' S')
  (h : IsLeviSatake P P' μ p Pd Pd' η η' θ S S')
  -- the lines
  {hp₀ : ∀ a ∈ fixedIdeal (innerAction P.torus) μ, p a = 0}
  {L : StackLine (bunStack X (hopfGroup k H))} {L' : StackLine (bunStack X (hopfGroup k H'))}
  {i : StackLine.Iso (L'.tensor ((radicalLine _ hp₀ hθ).tensor (radicalLine _ hp₀ hθ)))
    (L.pullback (bunHopfMap X p))}
  {χ : RatioFamily.{u, u + 1} L} {χ' : RatioFamily.{u, u + 1} L'} {hχ : IsDetRatio χ}
  {hχ' : IsDetRatio χ'} {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
  {hG' : leftFibrations (nerveMap (HeckeChain.toBase χ' hχ'))}
  {hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X)))}
  {hL' : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H') (X := X)))}
  {hF : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ)}
  {hF' : IsCoCartesianFibration (globalAutomorphicFamily.proj χ' hχ')}
  {z : RepresentationsAlone hχ S} {z' : RepresentationsAlone hχ' S'}
  -- the degree of a chain
  {W : FDComod.{u, u} k H'} (hW : Module.finrank k W = 1)
  (hW' : FDComod.weightSpace P'.torus W (P.twoRho - P'.twoRho) = ⊤)
  -- the dual sheaves
  {G : _} (hR : IsRealisation η G) {G' : _} (hR' : IsRealisation η' G')
  {V : (levelRepresentations ((AddMonoidAlgebra.mapDomainBialgHom k l).comp
    T.torus)).FullSubcategoryᵒᵖ ⥤ sheafColours BG}
  (hV : AreDual (((levelRepresentations _).ι ⋙ corestrict (graphHom (.id k A) 1).toCoalgHom) ⋙
    hR.sheaves) V)
  {V' : (FDComod.{u, u} k A')ᵒᵖ ⥤ sheafColours BM} (hV' : AreDual hR'.sheaves V')
  -- the shifts
  {J : Discrete ℕ ⥤ sheafColours (point k)}
  (hJ : ∀ n, ∃ E, Nonempty (E ⊗ J.obj n ≅ 𝟙_ _))
  (hJ' : ∀ (Y : Prestack k) (n : ℕ) (M N : Prestack.qcohHo.obj (op Y)),
    IsShift (Prestack.QCoh Y : SSet.{u + 1}) n M.as.as N.as.as →
      Nonempty ((toSheafColours Y).obj M ⊗ (colourPullback (toPoint Y)).obj (J.obj ⟨n⟩) ≅
        (toSheafColours Y).obj N))
  -- the colours of sheaves
  {hm : IsCoCartesianFamily (moduleFamilyProj k)}
  {K : SheafColours (indexFunctor (representationFamily.proj X BG)) (colourPullbacks hm)
    (labelledSpreads X BG) (firstLabels X BG) (secondLabels X BG)}
  (hK : K = (representationReading X BG hm).sheafColours rfl)
  {K' : SheafColours (indexFunctor (representationFamily.proj X BM)) (colourPullbacks hm)
    (labelledSpreads X BM) (firstLabels X BM) (secondLabels X BM)}
  (hK' : K' = (representationReading X BM hm).sheafColours rfl)
  -- the kernels
  {𝒦 : sheafColours (spreadPrestack X BG (Labels.{u} 0)) ⥤
    StableHomotopy (isStableCategory_qcoh (labelsActionFibre L (id : Fin 1 → Fin 1)).deRham)}
  (h𝒦 : IsActionKernel hS.1.choose hG id 𝒦)
  {𝒦' : sheafColours (spreadPrestack X BM (Labels.{u} 0)) ⥤
    StableHomotopy (isStableCategory_qcoh (labelsActionFibre L' (id : Fin 1 → Fin 1)).deRham)}
  (h𝒦' : IsActionKernel hS'.1.choose hG' id 𝒦')
  {l' : LetterKernels (z'.readings (sourceSatakeReadings i hS'.1 hG hG' hL' hF'))
    (K'.colour ⟨0, Fin.elim0⟩) 𝒦' (kernelSheaves i hG hG' 0)}
  {l₁ : LetterKernels (z.readings (inducedSatakeReadings i hS.1 hG hG' hL hF))
    (K.colour ⟨0, Fin.elim0⟩) (𝒦 ⋙ hoPull (deRhamMap (inducedFibre i _)))
      (kernelSheaves i hG hG' 0)}
  {m : ValueTensor 𝒦'} {m' : m.CrossTensor (𝒦 ⋙ hoPull (deRhamMap (inducedFibre i _)))}
  (ht : ∀ {A B A' B'} {c : SheafComparison (z'.readings (sourceSatakeReadings i hS'.1 hG hG' hL'
        hF')) (z.readings (inducedSatakeReadings i hS.1 hG hG' hL hF)) K' K A B}
      {c' : SheafComparison _ _ K' K A' B'} {d}, ColourComparison.IsProduct c c' d →
    m'.tensor (LetterKernels.kernelMap (isKernelFunctor_kernelSheaves i hG hG' 0) l' l₁ c)
      (LetterKernels.kernelMap (isKernelFunctor_kernelSheaves i hG hG' 0) l' l₁ c') =
        LetterKernels.kernelMap (isKernelFunctor_kernelSheaves i hG hG' 0) l' l₁ d)

include hH hH' hμ hp hker hPt hPp hA hA' hl hD hT hpos hPd hPdl hPd' hlρ hdual hdual' hη hη' hW hW'
  hR hR' hV hV' hJ hJ' hK hK' ht in
/-- **Products of maps from the kernels of highest parts** that are isomorphisms where the degrees
are lost are isomorphisms where their sum is lost. -/
theorem isIso_hoPull_tensor_of_degrees {q q' : (boundedRepresentations
      ((AddMonoidAlgebra.mapDomainBialgHom k l).comp T.torus)).FullSubcategory}
    {f : 𝒦'.obj ((V' ⋙ colourPullback (entryValue X BM (⟨0⟩ : Labels.{u} 0))).obj
      (op ((ofBounded _ ⋙ D.functor).obj q))) ⟶ (𝒦 ⋙ hoPull (deRhamMap (inducedFibre i _))).obj
        ((LabelWord.factoredValues X (ofBounded _) (representationDegree _) V J).obj (op q))}
    {g : 𝒦'.obj ((V' ⋙ colourPullback (entryValue X BM (⟨0⟩ : Labels.{u} 0))).obj
      (op ((ofBounded _ ⋙ D.functor).obj q'))) ⟶ (𝒦 ⋙ hoPull (deRhamMap (inducedFibre i _))).obj
        ((LabelWord.factoredValues X (ofBounded _) (representationDegree _) V J).obj (op q'))}
    (hf : IsIso ((hoPull (deRhamMap (losesDegreeι L' id W (q.obj.1.as : ℤ)))).map f))
    (hg : IsIso ((hoPull (deRhamMap (losesDegreeι L' id W (q'.obj.1.as : ℤ)))).map g)) :
    IsIso ((hoPull (deRhamMap (losesDegreeι L' id W ((q.obj.1.as + q'.obj.1.as : ℕ) : ℤ)))).map
      (m'.tensor f g)) := by
  have hM (q) : HasLosses hG' hS'.1.choose ((V' ⋙ colourPullback (entryValue X BM
      (⟨0⟩ : Labels.{u} 0))).obj (op ((ofBounded _ ⋙ D.functor).obj q))) W q.obj.1.as :=
    fun {_ _ _} => hasLosses_highestPart hA hl hD D hT hpos hPd hPdl hPd' hlρ hR hR' hV hV' q hH'
      hA' hdual' hη' hS' hL' hW hW'
  have hN (q) : HasSheafPoles hG hS.1.choose ((LabelWord.factoredValues X (ofBounded _)
      (representationDegree _) V J).obj (op q)) P (P.twoRho - P'.twoRho) fun _ => q.obj.1.as :=
    fun {_ _ _} => hasSheafPoles_factoredValues hA hl hD D hT hpos hPd hPdl hPd' hlρ hR hR' hV hV' q
      hH hdual hη hS hL hJ hJ'
  have key := isIso_hoPull_tensor_of_losses hH hH' hμ hp hker hPt hPp hW hW' hK hK' l' l₁ (hM q)
    (hM q') (hN q) (hN q') (t := m'.tensor f g)
    (fun h hc hc' => (congrArg₂ m'.tensor hc.symm hc'.symm).trans (ht h)) hf hg
  rwa [Nat.cast_add]

variable [V.Monoidal] [V'.Monoidal] [J.Monoidal]

include hH hH' hμ hp hker hPt hPp hA hA' hl hD hT hpos hPd hPdl hPd' hlρ hdual hdual' hη hη' h hW
  hW' hR hR' hV hV' hJ hJ' hK hK' h𝒦 h𝒦' ht

/-- **The kernels of highest parts are largest parts** of the kernels of the representations with a
degree, up to shifts. -/
theorem exists_largestKernels :
    ∃ (t : ValueTensor.LargestParts (m'.comap
        (V' ⋙ colourPullback (entryValue X BM (⟨0⟩ : Labels.{u} 0)))
        (LabelWord.factoredValues X (ofBounded ((AddMonoidAlgebra.mapDomainBialgHom k l).comp
          T.torus)) (representationDegree _) V J)))
      (a : (ofBounded _ ⋙ D.functor).op ⋙
        (V' ⋙ colourPullback (entryValue X BM (⟨0⟩ : Labels.{u} 0))) ⋙ 𝒦' ≅ t.functor),
      ∀ q, IsIso ((hoPull (deRhamMap (losesDegreeι L' id W (q.unop.obj.1.as : ℤ)))).map
        (a.hom.app q ≫ t.incl q)) := by
  have := h𝒦'.additive hH' hS'.1
  have : IsLocallyFinite k (FDComod.{u, u} k A) :=
    { abelian := ⟨inferInstance, rfl⟩
      finite_hom := fun M N => inferInstanceAs (Module.Finite k (FDComod.homSubmodule M N))
      hasFiniteLength := FDComod.hasFiniteLength }
  have : IsSemisimple (FDComod.{u, u} k A) := hA.isSemisimple_comod
  have : Algebra.Smooth k A' := hA'.1
  have := hR'.additive_sheaves
  have : MonoidalPreadditive (sheafColours BM) := monoidalPreadditive_colours _
  have : V'.Additive := hV'.additive
  have hU {w : ℕ} (U : (ofDegreeProperty (boundedRepresentations
      ((AddMonoidAlgebra.mapDomainBialgHom k l).comp T.torus)) w).FullSubcategory)
      (hU : Simple U.obj) :=
    (exists_values_iso hA hl hD D hT hpos hPd hPdl hPd' hlρ hR hR' hV hV' U hU).2
  have hS₀ : IsSeenAtFields (labelsActionFibre L' (id : Fin 1 → Fin 1)) :=
    isSeenAtFields_rootedCurveFibre i (IsIntegralHom.SpecMap_iff.2
      (RingHom.isIntegral_of_surjective _ hp)) hH' hH _
  refine exists_largestParts_of_degrees m' (N := ofBounded _ ⋙ D.functor)
    (W₁ := V' ⋙ colourPullback (entryValue X BM (⟨0⟩ : Labels.{u} 0)))
    (r := fun w : ℕ => hoPull (deRhamMap (losesDegreeι L' id W (w : ℤ)))) (fun q Z => ?_)
    (fun q Z => ?_) (fun {q q' f g} hf hg => ?_) fun w => nonempty_iso_factoredValues
      (nonempty_kernels_iso hH hH' hA hl hD D hT hpos hPd hPdl hPd' hlρ hS hS' h i hW hW' h𝒦 h𝒦' hR
        hR' hV (hV'.precomp D.functor) hJ' w)
  · obtain ⟨⟨⟨w⟩, U⟩, hU'⟩ := q
    exact bijective_hoPull_of_degree hH' hA' hdual' hη' hW hW' hS' h𝒦' hL' hR'
      (V' := D.functor.op ⋙ V') hU hS₀ ⟨U, hU'⟩ Z
  · obtain ⟨⟨⟨w⟩, U⟩, hU'⟩ := q
    exact injective_hoPull_of_degree hH' hA' hdual' hη' hW hW' hS' h𝒦' hL' hR'
      (V' := D.functor.op ⋙ V') hU hS₀ ⟨U, hU'⟩ Z
  · exact isIso_hoPull_tensor_of_degrees hH hH' hμ hp hker hPt hPp hA hA' hl hD D hT hpos hPd hPdl
      hPd' hlρ hdual hdual' hη hη' hS hS' hW hW' hR hR' hV hV' hJ hJ' hK hK' ht hf hg

end MainEquivalence

end
