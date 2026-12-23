import Canon.Lemmas.MainEquivalence.HighestParts.SimpleParts
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.CorrespondingPairs
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.LabelsOfParts
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.NormalisedKernels

/-!
# Comparisons of labels from largest parts

Let `M` be a reductive group, and let the largest parts of the kernels of graded representations be
the kernels of their highest parts, which are representations of the dual group of `M`.  Then the
colours of the representations are compared with those of their highest parts.

## Main result

* `MainEquivalence.exists_comparedLabels_of_largestParts`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory HopfAlgebra DerivedGeometry Opposite
  InfinityCat LanglandsStatement LanglandsSpectral LanglandsTheory SSet SatakeTheory FDComod
  SatakeTheory.MainEquivalence SatakeTheory.Tori SatakeTheory.CoarseFunctor Functor.LaxMonoidal
  LanglandsStatement.HeckeActionOperad SatakeTheory.HeckeKernel SatakeTheory.ModuleFibre
open ClassicalLanglands hiding schemePrestack
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack (point isStableCategory_qcoh)
open LanglandsTheory.RanTuples (Labels)

namespace MainEquivalence

open LetterKernels LabelWord

attribute [local instance] quasicategory_dgAlgebra Functor.monoidalOp

/-- Maps that are isomorphisms up to isomorphisms of their source. -/
private theorem isIso_map_of_eq {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) {A B E : C}
    {f : B ⟶ E} (hf : IsIso (F.map f)) {g : A ⟶ E} (h : ∃ i : A ≅ B, g = i.hom ≫ f) :
    IsIso (F.map g) := by
  obtain ⟨i, rfl⟩ := h
  rw [F.map_comp]
  infer_instance

variable {k H H' Λ A A' Q : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [CommRing H'] [HopfAlgebra k H']
  [Algebra.FiniteType k H'] [ConnectedSpace (PrimeSpectrum H')] [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]
  [ConnectedSpace (PrimeSpectrum A)] [CommRing A'] [HopfAlgebra k A']
  [ConnectedSpace (PrimeSpectrum A')] [CommRing Q] [HopfAlgebra k Q]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] (hH' : IsReductive k H')
  {P' : Pinning k H' Λ}
  -- the dual groups
  (hA : IsReductive k A) (hA' : IsReductive k A') {T : BorelTorus k A (Module.Dual ℤ Λ)}
  {Pd' : Pinning k A' (Module.Dual ℤ Λ)} {l : Module.Dual ℤ Λ →+ ℤ} (hl : T.IsDominant l)
  (hl₀ : ∀ ν, T.IsDominantWeight ν → 0 ≤ l ν)
  {π : A →ₐc[k] Q} {ι : Q →ₐc[k] A'} {ρ : A' →ₐc[k] Q} {ζ : A' →ₐc[k] AddMonoidAlgebra k ℤ}
  (hD : IsLeviDatum T.torus l π ι ρ ζ)
  (D : HighestPart ((AddMonoidAlgebra.mapDomainBialgHom k l).comp T.torus) (ι.comp π))
  (hT : Pd'.torus.comp (ι.comp π) = T.torus)
  (hpos : Pd'.positiveRoots = {α ∈ T.positiveRoots | l α = 0})
  (hdual' : P'.IsDual Pd') {BG BM : Prestack k} {η' : classifyingPoints k A' ⟶ BM.obj}
  (hη' : IsClassifyingStack k A' η') (θ : CanonicalSquareRoot X.hom)
  {S' : representationFamily X BM ⟶ (automorphicFamily k H' X : SSet.{u + 1})}
  (hS' : IsSatakeMap P'.toBorelTorus Pd'.toBorelTorus η' S')
  -- the chains
  {p : H →ₐc[k] H'} {L : StackLine (bunStack X (hopfGroup k H))}
  {L' R : StackLine (bunStack X (hopfGroup k H'))}
  {i : StackLine.Iso (L'.tensor (R.tensor R)) (L.pullback (bunHopfMap X p))}
  {χ : RatioFamily.{u, u + 1} L} {χ' : RatioFamily.{u, u + 1} L'} {hχ : IsDetRatio χ}
  {hχ' : IsDetRatio χ'} {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
  {hG' : leftFibrations (nerveMap (HeckeChain.toBase χ' hχ'))}
  (hL' : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H') (X := X))))
  -- the colours
  {𝒳₁ 𝒳₂ : Type*} [Category* 𝒳₁] [Category* 𝒳₂] {P₁ : 𝒳₁ ⥤ FactorisationOperad.{u + 1}}
  {P₂ : 𝒳₂ ⥤ FactorisationOperad.{u + 1}}
  {R₁ : ColourReadings (InducedPair.exists_isHomLift (i := i) hG hG')
    (InducedPair.existsUnique_factor (i := i) hG hG') P₁}
  {R₂ : ColourReadings (InducedPair.exists_isHomLift (i := i) hG hG')
    (InducedPair.existsUnique_factor (i := i) hG hG') P₂}
  (hR₁ : R₁.IsRead) (hR₂ : R₂.IsRead) (hP : R₁.HasProducts) (hP₁ : SplitsColours P₁)
  (hP₂ : SplitsColours P₂) {hm : IsCoCartesianFamily (moduleFamilyProj k)}
  {K₁ : SheafColours P₁ (colourPullbacks hm) (labelledSpreads X BM) (firstLabels X BM)
    (secondLabels X BM)}
  {K₂ : SheafColours P₂ (colourPullbacks hm) (labelledSpreads X BG) (firstLabels X BG)
    (secondLabels X BG)}
  -- the kernels
  {𝒦₁ : sheafColours (spreadPrestack X BM (Labels.{u} 0)) ⥤
    StableHomotopy (isStableCategory_qcoh (labelsActionFibre L' (id : Fin (0 + 1) → _)).deRham)}
  (h𝒦₁ : IsActionKernel hS'.1.choose hG' id 𝒦₁)
  {𝒦₂ : sheafColours (spreadPrestack X BG (Labels.{u} 0)) ⥤
    StableHomotopy (isStableCategory_qcoh (labelsActionFibre L' (id : Fin (0 + 1) → _)).deRham)}
  (l₁ : LetterKernels R₁ (K₁.colour ⟨0, Fin.elim0⟩) 𝒦₁ (kernelSheaves i hG hG' 0))
  (l₂ : LetterKernels R₂ (K₂.colour ⟨0, Fin.elim0⟩) 𝒦₂ (kernelSheaves i hG hG' 0))
  {v : ValueTensor 𝒦₁} {t : v.CrossTensor 𝒦₂}
  (ht : ∀ {A B A' B'} {c : SheafComparison R₁ R₂ K₁ K₂ A B} {c' : SheafComparison R₁ R₂ K₁ K₂ A' B'}
    {d}, ColourComparison.IsProduct c c' d →
    t.tensor (kernelMap (isKernelFunctor_kernelSheaves i hG hG' 0) l₁ l₂ c)
      (kernelMap (isKernelFunctor_kernelSheaves i hG hG' 0) l₁ l₂ c') =
        kernelMap (isKernelFunctor_kernelSheaves i hG hG' 0) l₁ l₂ d)
  -- dual values
  {G' : _} (hR' : IsRealisation η' G') {V₀ : (FDComod.{u, u} k A')ᵒᵖ ⥤ sheafColours BM}
  [V₀.Monoidal] (hV₀ : DualPairing hR'.sheaves V₀)
  {V' : (levelRepresentations ((AddMonoidAlgebra.mapDomainBialgHom k l).comp
    T.torus)).FullSubcategoryᵒᵖ ⥤ sheafColours BM} [V'.Braided]
  (hV' : DualPairing (D.functor ⋙ hR'.sheaves) V')
  {V : (levelRepresentations ((AddMonoidAlgebra.mapDomainBialgHom k l).comp
    T.torus)).FullSubcategoryᵒᵖ ⥤ sheafColours BG} [V.Braided]
  {J : Discrete ℕ ⥤ sheafColours (point k)} [J.Monoidal]
  -- the largest parts
  {W : FDComod.{u, u} k H'} (q : ValueTensor.LargestParts (t.comap
    (V₀ ⋙ colourPullback (entryValue X BM (⟨0⟩ : Labels.{u} 0)))
    (factoredValues X (ofBounded _) (representationDegree _) V J)))
  (a : (ofBounded _ ⋙ D.functor).op ⋙
    (V₀ ⋙ colourPullback (entryValue X BM (⟨0⟩ : Labels.{u} 0))) ⋙ 𝒦₁ ≅ q.functor)
  (ha : ∀ U, IsIso ((hoPull (deRhamMap (losesDegreeι L' id W (U.unop.obj.1.as : ℤ)))).map
    (a.hom.app U ≫ q.incl U)))
  -- a label with an invertible highest part
  {U : (levelRepresentations ((AddMonoidAlgebra.mapDomainBialgHom k l).comp
    T.torus)).FullSubcategory} {m : ℕ} (hU : HasWeight (degreeCocharacter k A) m U.obj)
  (hm₀ : 0 < m) {d : A} {g : GroupLike k (ParabolicFunctions T.torus l)}
  (hd : IsCellFunction T.torus l d g) (hg : IsGroupLikeElem k (ι (π d)))
  (i₀ : D.functor.obj U ≅ characterObj _ hg)

include hH' hA hA' hl hl₀ hD hT hpos hdual' hη' θ hS' hL' hR₁ hR₂ hP hP₁ hP₂ h𝒦₁ ht hV₀ hV' ha hm₀
  hd i₀ in
/-- **Comparisons of labels** from largest parts. -/
theorem exists_comparedLabels_of_largestParts :
    ∃ κ : ComparedLabels R₁ R₂ K₁ K₂ V' V J
        (fun w p => HasWeight (degreeCocharacter k A) w p.obj) hU,
      κ.HasProducts (fun w {_ _} c => c.IsIsoLosing hG hG' W w) IsIrreducibleLabel := by
  refine (exists_ofBounded_iso hU).elim fun p₁ hp₁ => hp₁.elim fun i₁ he₁ => he₁.elim fun e₁ => ?_
  have hm₁ : 0 < p₁.obj.1.as := (Discrete.eq_of_hom e₁).subst (motive := (0 < ·)) hm₀
  refine (exists_normalisedKernelMaps hH' hA hA' hl₀ hD D hdual' hη' θ hS' hL' h𝒦₁ hR' hV₀ hd hg q a
    hm₁ (D.functor.mapIso i₁ ≪≫ i₀)).elim fun κ hκ => hκ.2.2.elim fun C hC => ?_
  exact exists_comparedLabels_of_parts hG hG'
    (fun o ho => isEquivalence_pullImaged_of_isNodeBijective (i := i) hG hG' o ho) hR₁ hR₂ hP hP₁
    hP₂ l₁ l₂ ht D hV₀ hV' (κ := κ) (W := W) (fun q => isIso_map_of_eq _ (ha (op q)) (hκ.1 (op q)))
    hU i₁ e₁ hκ.2.1 hC.1 fun hV => (D.exists_simple_or_isZero hA hl hD hT hpos hV).imp fun q hq =>
      hq.imp fun j hq => hq.imp_right fun hq q' => hC.2 q q' hq

end MainEquivalence

end
