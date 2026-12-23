import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ComparedValues
import Canon.Lemmas.MainEquivalence.HighestParts.MultipleParts
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.ComparedColourValues
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.ProductSatake
import Canon.Lemmas.MainEquivalence.Parabolic.ReductiveLevi
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.DeepWordKernels
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.WordLosses

/-!
# Comparisons of the values of deep words

Words of representations of the dual group act on half-twisted crystals on bundles, and so do the
words of their highest parts, for a Levi subgroup.  The colours of these words are compared, by an
isomorphism on the chains of modifications that lose the degree of the word.

Let the word be deep, and take a crystal that vanishes below a deep stratum.  On the bundles of the
Levi subgroup that have a deep type the other chains do not count, so the comparison of the values
of the word is an isomorphism there.

## Main results

* `SatakeTheory.MainEquivalence.eventually_isIso_comparedValues`: these comparisons are isomorphisms.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands CurveField DerivedGeometry FDComod Filter
  HopfAlgebra LanglandsSpectral LanglandsStatement MonoidalCategory SatakeTheory.CoarseFunctor
  SatakeTheory.Parabolic SatakeTheory.Tori TensorProduct _root_.MainEquivalence
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open DerivedGeometry.Prestack (QCoh point qcohHo toPoint)
open InfinityCat (IsCoCartesianFibration IsShift Operation)
open SatakeTheory.ModuleFibre (colourAction mapOperation)
open SSet (leftFibrations)

namespace SatakeTheory.MainEquivalence

attribute [local instance] quasicategory_dgAlgebra

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)] {Λ : Type u} [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  [Algebra.FiniteType k Hd] [ConnectedSpace (PrimeSpectrum Hd)] (hG : HopfAlgebra.IsReductive k H)
  {P : HopfAlgebra.Pinning k H Λ} (hGd : HopfAlgebra.IsReductive k Hd)
  {Pd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ Λ)} (hdual : P.IsDual Pd) {BG : Prestack k}
  {η : classifyingPoints k Hd ⟶ BG.obj} (hη : IsClassifyingStack k Hd η)
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S)
  -- the parabolic subgroup of the dual group
  {A B : Type u} [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B]
  {l : Module.Dual ℤ Λ →+ ℤ} {π : Hd →ₐc[k] A} {ι : A →ₐc[k] B} {ρ : B →ₐc[k] A}
  {ζ : B →ₐc[k] AddMonoidAlgebra k ℤ} (hD : IsLeviDatum Pd.torus l π ι ρ ζ)
  {BM : Prestack k} {ηM : classifyingPoints k B ⟶ BM.obj} (hηM : IsClassifyingStack k B ηM)
  {x : point k ⟶ schemeDeRham X}
  -- the Levi subgroup of the group
  {μ : Module.Dual ℤ Λ} (hμ : P.IsDominant μ.toAddMonoidHom)
  {Pd' : HopfAlgebra.Pinning k B (Module.Dual ℤ Λ)} (hdual' : (leviPinning hG P hμ).IsDual Pd')
  (hPd' : Pd'.torus.comp (ι.comp π) = Pd.torus)
  {S' : representationFamily X BM ⟶ (automorphicFamily k
    (H ⧸ fixedIdeal (innerAction P.torus) μ.toAddMonoidHom) X : SSet.{u + 1})}
  (hS' : IsSatakeMap (leviPinning hG P hμ).toBorelTorus Pd'.toBorelTorus ηM S')
  -- the character of the parabolic subgroup
  (hlr : Pd.toBorelTorus.radicalCoroots l = l) {α : Module.Dual ℤ Λ}
  (h₀ : 0 < l α) (h : ∀ β ∈ Pd.toBorelTorus.simpleRoots, β ≠ α → l β = 0)
  (hlμ : ∀ α ∈ Pd.positiveRoots, ∀ c, Pd.IsCoroot α c → (l α = 0 ↔ c μ = 0))
  {d : Hd} {g : GroupLike k (ParabolicFunctions Pd.torus l)}
  (hdμ : Pd.torus d = AddMonoidAlgebra.single μ 1) (hg : IsGroupLikeElem k (ι (π d)))
  -- deep types
  {I F : Type u} [Finite I] {C₀ : CellDatum k H I Λ (Λ →+ ℤ)} [C₀.P.IsReduced] {b : C₀.P.Base}
  {n : b.support → ℕ} {V : ∀ i : b.support, C₀.FundamentalRep b i (n i)} [Field F] [Algebra k F]
  [IsCurveField k F] {C : TwoChartCover X.hom} {ψ : k ⊗[k] C.toTwoChartCurve.A →ₐ[k] F}
  (hψ : TwoChartCurve.IsFunctionField ψ) {δ : ℕ}
  (hδ : (δ : ℤ) = degree (poleDivisor (k := k) (ψ (C.toTwoChartCurve.coord k))))
  (R : RootDecomposition P.torus C₀.P) (hC₀ : C₀.torus = P.torus) {j₀ : b.support}
  (hj₀ : μ (C₀.P.root j₀) < 0) (hj₀' : ∀ j ∈ b.support, j ≠ j₀ → μ (C₀.P.root j) = 0)
  {r : Λ →+ ℤ} (β : CellDatum.DeepTypes V r μ.toAddMonoidHom j₀)
  -- the lines on bundles
  {L : StackLine (bunStack X (hopfGroup k H))} {L' R' : StackLine (bunStack X (hopfGroup k
    (H ⧸ fixedIdeal (innerAction P.torus) μ.toAddMonoidHom)))}
  (ε : StackLine.Iso (L'.tensor (R'.tensor R')) (L.pullback (bunHopfMap X
    (Bialgebra.Quotient.mkBialgHom (R := k) (fixedIdeal (innerAction P.torus) μ.toAddMonoidHom)))))
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ} {χ' : RatioFamily.{u, u + 1} L'}
  {hχ' : IsDetRatio χ'} {hlG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
  {hlM : leftFibrations (nerveMap (HeckeChain.toBase χ' hχ'))}
  {hl₁ : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X)))}
  {hl₁' : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k)
    (H := H ⧸ fixedIdeal (innerAction P.torus) μ.toAddMonoidHom) (X := X)))}
  {hF : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ)}
  {hF' : IsCoCartesianFibration (globalAutomorphicFamily.proj χ' hχ')}
  {z : RepresentationsAlone hχ S} {z' : RepresentationsAlone hχ' S'}

variable
  -- representations and their highest parts
  (D₀ : HighestPart ((AddMonoidAlgebra.mapDomainBialgHom k l).comp Pd.torus) (ι.comp π))
  {V₀ : (levelRepresentations ((AddMonoidAlgebra.mapDomainBialgHom k l).comp
    Pd.torus)).FullSubcategory} {m : ℤ} (hV₀ : HasWeight (degreeCocharacter k Hd) m V₀.obj)
  (i₀ : D₀.functor.obj V₀ ≅ characterObj _ hg)
  {G₁ : _} {hR₁ : IsRealisation η G₁} {G₁' : _} {hR₁' : IsRealisation ηM G₁'}
  {V₁ : (levelRepresentations ((AddMonoidAlgebra.mapDomainBialgHom k l).comp
    Pd.torus)).FullSubcategoryᵒᵖ ⥤ sheafColours BG} [V₁.Braided]
  (p : DualPairing (levelValues _ ⋙ hR₁.sheaves) V₁)
  {V₁' : (levelRepresentations ((AddMonoidAlgebra.mapDomainBialgHom k l).comp
    Pd.torus)).FullSubcategoryᵒᵖ ⥤ sheafColours BM} [V₁'.Braided]
  (p' : DualPairing (D₀.functor ⋙ hR₁'.sheaves) V₁')
  {J : Discrete ℕ ⥤ sheafColours (point k)} [J.Monoidal]
  (hJ : ∀ (Y : Prestack k) (n : ℕ) (M N : qcohHo.obj (Opposite.op Y)),
    IsShift (QCoh Y : SSet.{u + 1}) n M.as.as N.as.as →
      Nonempty ((toSheafColours Y).obj M ⊗ (colourPullback (toPoint Y)).obj (J.obj ⟨n⟩) ≅
        (toSheafColours Y).obj N))
  {q : ℕ} {hH : IsReductive k H}
  {hH' : IsReductive k (H ⧸ fixedIdeal (innerAction P.torus) μ.toAddMonoidHom)}
  -- the character of the Levi subgroup
  {W₁ : FDComod.{u, u} k (H ⧸ fixedIdeal (innerAction P.torus) μ.toAddMonoidHom)}
  (hW₁ : Module.finrank k W₁ = 1) {ω : Λ}
  (hω : FDComod.weightSpace (leviPinning hG P hμ).torus W₁ ω = ⊤)
  (hlω : ∀ ν : Module.Dual ℤ Λ, ν ω = -l ν)

variable
  -- comparisons of the colours of words
  {κ : LabelWord.ComparedWords
    (z'.readings (sourceSatakeReadings ε hS'.1 hlG hlM hl₁' hF'))
    (z.readings (inducedSatakeReadings ε hS.1 hlG hlM hl₁ hF)) (representationColours X BM)
    (representationColours X BG) V₁' V₁ J (fun w a => HasDegree (x := x) a w) V₀ q}
  (hκ : ∀ {w : ℕ} {a} (h : HasDegree a w), (κ.word h).IsIsoLosing hlG hlM W₁ w)
  -- the values of words
  {W : HoHalfTwisted L ⥤ HoHalfTwisted L} {W' : HoHalfTwisted L' ⥤ HoHalfTwisted L'}
  {A₁ : CrystalWords hS.1 hlG x V₁ V₀ W
    (satakeRead hH (isCoCartesianFamily_moduleFamilyProj k) hS.1)}
  {A₁' : CrystalWords hS'.1 hlM x V₁' V₀ W'
    (satakeRead hH' (isCoCartesianFamily_moduleFamilyProj k) hS'.1)}
  {B₁ : A₁.words.ValuesWith J q fun w =>
    shiftFunctor _ (-(w : ℤ)) ⋙ A₁.embedding.functor ⋙ labelledModules hS.1 hlG 1}
  {G₂ : ℕ → HoHalfTwisted L ⥤ HoHalfTwisted L'}
  {ε₁ : ∀ w T, Comparison (sourceSatakeReadings ε hS'.1 hlG hlM hl₁' hF')
    (inducedSatakeReadings ε hS.1 hlG hlM hl₁ hF) moduleOutputs
      ((A₁'.embedding.functor ⋙ labelledModules hS'.1 hlM 1).obj ((G₂ w).obj T))
      ((shiftFunctor _ (-(w : ℤ)) ⋙ A₁.embedding.functor ⋙ labelledModules hS.1 hlG 1).obj T)}
  (hε₁ : ∀ w T h h', IsIso ((ε₁ w T).app (ρ := Operation.identity _ (ModuleOperation.modulePosition
    (HeckeActionOperad.moduleObject.{u + 1} 1))) rfl (RootTuple.output _) h h'))
  {τ : ∀ w, G₂ (w + q) ⋙ W' ⟶ W ⋙ G₂ w} (c : LabelWord.ComparedValues κ A₁'.words B₁ ε₁ τ)

include hGd hdual hη hD hηM hdual' hPd' hlr h₀ h hlμ hdμ hψ hδ R hV₀ i₀ p p' hJ hW₁ hω hlω hκ hε₁ in
/-- **Comparisons of the values of deep words are isomorphisms** on the bundles of the Levi subgroup
that have a deep type, for crystals that vanish below a deep stratum. -/
theorem eventually_isIso_comparedValues :
    ∀ᶠ N in atTop, ∀ {d a} (_ : IsDeepWord (x := x) Pd β m N d a) {w : ℕ} (hw : HasDegree a w) {T}
      (_ : vanishingHalfTwisted L (β.below (X := X) C δ (genus k F) (N + d)) T) (h₁ h₂),
        IsIso ((restrictImaged (bundlesOver ε hlG hlM (mapOperation
          (colourAction.{u + 1} a.length id))
            (β.isOpenPart_leviPart C δ (genus k F) N hC₀ hj₀ hj₀'))).map ((c.app hw T).app
              (ρ := Operation.identity _ (ModuleOperation.modulePosition
                (HeckeActionOperad.moduleObject.{u + 1} (a.length + 1)))) rfl (RootTuple.output _)
                  h₁ h₂)) := by
  have hM := isReductive_levi hG P.toBorelTorus μ.toAddMonoidHom
  have hB := hD.isReductive hGd
  have := hD.connectedSpace
  have := hD.finiteType
  have hl : Pd.IsDominant l := Pd.toBorelTorus.isDominant_of_forall_simpleRoots hGd fun β hβ => by
    obtain rfl | h' := eq_or_ne β α
    exacts [h₀.le, (h β hβ h').ge]
  have hφ : IsIntegralHom (isogenyHom (Bialgebra.Quotient.mkBialgHom (R := k)
      (fixedIdeal (innerAction P.torus) μ.toAddMonoidHom))).left :=
    isIntegralHom_isogenyHom_of_surjective
      (Ideal.Quotient.mk_surjective (I := fixedIdeal (innerAction P.torus) μ.toAddMonoidHom))
  filter_upwards [eventually_vanishesAt_pointsOff (x := x) hG hGd hdual hη hS hR₁ p hμ hl hlr hlμ hψ
    hδ R hC₀ hj₀ hj₀' β ε hlG hW₁ hω hlω (D₀.apply_eq_of_iso_characterObj hD hdμ hg hV₀ i₀)]
    with N hN d a ha w hw T hT h₁ h₂
  have hU := β.isOpenPart_below (X := X) C δ (genus k F) (N + d)
  have := isStableUnderShift_vanishingHalfTwisted L hU.of_hom
  exact isIso_restrict_comparesAt ε hφ hM hG hS'.1 hS.1 hlG hlM hl₁' hl₁ hF' hF hW₁
    (β.isOpenPart_leviPart (X := X) C δ (genus k F) N hC₀ hj₀ hj₀')
    (𝒲 := (Paths (LabelWord x (levelRepresentations ((AddMonoidAlgebra.mapDomainBialgHom k l).comp
      Pd.torus)).FullSubcategory))ᵒᵖ) (𝒞₁ := HoHalfTwisted L') (𝒞₂ := HoHalfTwisted L)
    (G := LabelWord.labelSets 1) (F₁ := LabelWord.colours (representationColours X BM) V₁')
    (F₂ := LabelWord.coloursWith V₁ (representationColours X BG) (J.obj ⟨w⟩))
    (N₁ := A₁'.embedding.functor) (N₂ := shiftFunctor _ (-(w : ℤ)) ⋙ A₁.embedding.functor)
    (v₁ := A₁'.words.colourValues) (v₂ := B₁.value w) (a := Opposite.op a) (D₁ := a.colour V₁')
    (D₂ := LabelWord.withFactor (J.obj ⟨w⟩) (a.colour V₁)) rfl rfl (@hκ _ _ hw) (hε₁ w T)
    (h₁ := (representationColours X BM).obj_colour _)
    (h₂ := (representationColours X BG).obj_colour _) (c.compares hw T)
    (losesDegree_of_hasDegree hM hB hdual' hηM hS' hR₁' hPd' D₀ p' hW₁ hω hlω hw)
    (fun hf _ hM => hN ha hw (hJ · w) hf (hM ▸ vanishing_labelPullback _
      (A₁.embedding.vanishing_functor hU.of_hom ((vanishingHalfTwisted L _).le_shift _ T hT))))
    (n := a.length) rfl h₁ h₂

end SatakeTheory.MainEquivalence

end
