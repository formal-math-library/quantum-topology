import Canon.Lemmas.MainEquivalence.CompactValues.Proofs.FrameImages
import Canon.Lemmas.MainEquivalence.Comparison.Proofs.FunctorExists
import Canon.Lemmas.MainEquivalence.ConstantRank.Proofs.UnitPoints
import Canon.Lemmas.MainEquivalence.Contraction.OrthogonalTriangle
import Canon.Lemmas.MainEquivalence.DeepBundles.LeviParts
import Canon.Lemmas.MainEquivalence.Deformations.Proofs.SheafFunctor
import Canon.Lemmas.MainEquivalence.HeckeAtPoints.Proofs.ActionLaws
import Canon.Lemmas.MainEquivalence.HeckeAtPoints.Proofs.DeepValues
import Canon.Lemmas.MainEquivalence.HeckeAtPoints.Proofs.DualActions
import Canon.Lemmas.MainEquivalence.HeckeAtPoints.Proofs.InvertibleDuals
import Canon.Lemmas.MainEquivalence.HighestParts.BoundedRepresentations
import Canon.Lemmas.MainEquivalence.HighestParts.Existence
import Canon.Lemmas.MainEquivalence.InducedRoots.ClosedSubgroups
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.LeviLanglands
import Canon.Lemmas.MainEquivalence.LeviDatum.DualPinning
import Canon.Lemmas.MainEquivalence.LeviDatum.RadicalCoroots
import Canon.Lemmas.MainEquivalence.LeviTwist.Proofs.TwistedSheaves
import Canon.Lemmas.MainEquivalence.LeviTwist.RootTwist
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.CarriedMultiples
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.CharacterTwists
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.DeepLabels
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.DeepMaps
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.DeepParts
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.DeepWord
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.DeepWordValues
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.DescendedActions
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.ExtendedCrystals
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.HighestValues
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.InvertibleUnits
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.MultipliedWords
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.ProductValues
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.PureWords
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.RepresentationActions
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.RepresentationWords
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.SeenValues
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.StartDegrees
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.TransferredMaps
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.TransferredMultiples
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.TwistedWords
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.WordStarts
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.WordsWithFactor
import Canon.Lemmas.MainEquivalence.Reducible.TransferFactors
import Canon.MainEquivalence.LeviTransfer
import Canon.MainEquivalence.ParabolicComodules

/-!
# Maps from deep words are those from words of highest parts

Words of representations of the dual group of `G` act on half-twisted crystals, and the words of
their highest parts on those for a Levi subgroup.  At a deep stratum, the maps from the words to the
crystals that vanish below it are the maps from the words of highest parts to the restrictions.

## Main result

* `SatakeTheory.MainEquivalence.eventually_exists_isoAlong`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack Pretriangulated
  LanglandsStatement LanglandsSpectral ClassicalLanglands HopfAlgebra SatakeTheory.Parabolic
  MonoidalCategory SatakeTheory.CoarseFunctor SatakeTheory.Tori FDComod Filter CurveField TensorProduct
  _root_.MainEquivalence

open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] {BG : Prestack k}
  {η : classifyingPoints k Hd ⟶ BG.obj} {L : StackLine (bunStack X (hopfGroup k H))}

variable [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  [Algebra.FiniteType k Hd]
  [ConnectedSpace (PrimeSpectrum Hd)] (hG : HopfAlgebra.IsReductive k H)
  {P : HopfAlgebra.Pinning k H Λ} (hGd : HopfAlgebra.IsReductive k Hd)
  {Pd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ Λ)} (hdual : P.IsDual Pd)
  (hη : IsClassifyingStack k Hd η)
  -- the Langlands functor
  {θ : X.left.Modules} (hθ : Scheme.Modules.IsLocallyFreeOfRank 1 θ)
  (hθω : Nonempty (Scheme.Modules.tensorObj θ θ ≅ Scheme.canonicalBundle X.hom)) (hL : IsDetLine L)
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S)
  {coeff : (LanglandsStatement.halfTwisted L : SSet.{u + 1}) ⟶ QCoh (point k)}
  (hcoeff : IsVacuumCoefficient P θ coeff)
  {c : (LanglandsStatement.halfTwisted L : SSet.{u + 1}) ⟶ QCoh (localSystems X BG)}
  (hc : SSet.PreservesSmallColimits.{u} c) (hc' : HasLanglandsLaws η S coeff c)
  {e : StableHomotopy (isStableCategory_qcoh (localSystems X BG)) ⥤
    StableHomotopy (isStableCategory_halfTwisted L)}
  (adj : e ⊣ StableHomotopy.map (isStableCategory_halfTwisted L)
    (isStableCategory_qcoh (localSystems X BG)) c)
  -- the parabolic subgroup of the dual group
  {A B : Type u} [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B]
  {l : Module.Dual ℤ Λ →+ ℤ} {π : Hd →ₐc[k] A} {ι : A →ₐc[k] B} {ρ : B →ₐc[k] A}
  {ζ : B →ₐc[k] AddMonoidAlgebra k ℤ} (hD : IsLeviDatum Pd.torus l π ι ρ ζ)
  {BM : Prestack k} {ηM : classifyingPoints k B ⟶ BM.obj} (hηM : IsClassifyingStack k B ηM)
  (x : point k ⟶ schemeDeRham X)
  -- the Levi subgroup of `G`
  {μ : Module.Dual ℤ Λ} (hμ : P.IsDominant μ.toAddMonoidHom)
  (hμr : P.toBorelTorus.radicalCoroots μ.toAddMonoidHom = μ.toAddMonoidHom)
  {Pd' : HopfAlgebra.Pinning k B (Module.Dual ℤ Λ)} (hdual' : (leviPinning hG P hμ).IsDual Pd')
  (hPd' : Pd'.torus.comp (ι.comp π) = Pd.torus)
  -- the character of `P`
  (hlr : Pd.toBorelTorus.radicalCoroots l = l) {α : Module.Dual ℤ Λ}
  (hα : α ∈ Pd.toBorelTorus.simpleRoots) (h₀ : 0 < l α)
  (h : ∀ β ∈ Pd.toBorelTorus.simpleRoots, β ≠ α → l β = 0)
  (hlμ : ∀ α ∈ Pd.positiveRoots, ∀ c, Pd.IsCoroot α c → (l α = 0 ↔ c μ = 0))
  {d : Hd} {g : GroupLike k (ParabolicFunctions Pd.torus l)} (hd : IsCellFunction Pd.torus l d g)
  (hdμ : Pd.torus d = AddMonoidAlgebra.single μ 1) (hg : IsGroupLikeElem k (ι (π d)))
  -- deep types
  {t : ℤ} (ht : Scheme.Modules.HasLineDegree X.hom θ t) {I F : Type u} [Finite I]
  {C₀ : CellDatum k H I Λ (Λ →+ ℤ)} [C₀.P.IsReduced]
  {b : C₀.P.Base} {n : b.support → ℕ} (V : ∀ i : b.support, C₀.FundamentalRep b i (n i)) [Field F]
  [Algebra k F] [IsCurveField k F] {C : TwoChartCover X.hom}
  {ψ : k ⊗[k] C.toTwoChartCurve.A →ₐ[k] F} (hψ : TwoChartCurve.IsFunctionField ψ) {δ : ℕ}
  (hδ : (δ : ℤ) = degree (poleDivisor (k := k) (ψ (C.toTwoChartCurve.coord k))))
  (R : RootDecomposition P.torus C₀.P) (hC₀ : C₀.torus = P.torus) {j₀ : b.support}
  (hj₀ : μ (C₀.P.root j₀) < 0) (hj₀' : ∀ j ∈ b.support, j ≠ j₀ → μ (C₀.P.root j) = 0)
  (hb : leviBorelTorus hG (R.toBorelTorus P.isMaximalTorus b) μ.toAddMonoidHom =
    leviBorelTorus hG P.toBorelTorus μ.toAddMonoidHom)
  (β : CellDatum.DeepTypes V (t • ∑ᶠ β ∈ P.toBorelTorus.positiveCoroots, (β : Λ →+ ℤ))
    μ.toAddMonoidHom j₀)

-- the Langlands functor of the Levi subgroup
variable {L' : StackLine (bunStack X (hopfGroup k
    (H ⧸ fixedIdeal (innerAction P.torus) μ.toAddMonoidHom)))} (hL' : IsDetLine L')
  {S' : representationFamily X BM ⟶ (automorphicFamily k
    (H ⧸ fixedIdeal (innerAction P.torus) μ.toAddMonoidHom) X : SSet.{u + 1})}
  (hS' : IsSatakeMap (leviPinning hG P hμ).toBorelTorus Pd'.toBorelTorus ηM S')
  {Qd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ Λ)} (hQt : Qd.torus = Pd.torus)
  (hQ : (R.toPinning P.isMaximalTorus b).IsDual Qd)
  (hSS : IsLeviSatake (R.toPinning P.isMaximalTorus b) (leviPinning hG P hμ) (-μ.toAddMonoidHom)
    (Bialgebra.Quotient.mkBialgHom (R := k) _) Qd Pd' η ηM θ S S')
  {coeff' : (LanglandsStatement.halfTwisted L' : SSet.{u + 1}) ⟶ QCoh (point k)}
  (hcoeff' : IsVacuumCoefficient (leviPinning hG P hμ) θ coeff')
  {c' : (LanglandsStatement.halfTwisted L' : SSet.{u + 1}) ⟶ QCoh (localSystems X BM)}
  (hc₁ : SSet.PreservesSmallColimits.{u} c') (hc₂ : HasLanglandsLaws ηM S' coeff' c')
  {e' : StableHomotopy (isStableCategory_qcoh (localSystems X BM)) ⥤
    StableHomotopy (isStableCategory_halfTwisted L')}
  (adj' : e' ⊣ StableHomotopy.map (isStableCategory_halfTwisted L')
    (isStableCategory_qcoh (localSystems X BM)) c')
  -- the lines on the bundles of the Levi subgroup
  {hp : ∀ a ∈ fixedIdeal (innerAction (R.toPinning P.isMaximalTorus b).torus) (-μ.toAddMonoidHom),
    Bialgebra.Quotient.mkBialgHom (R := k) (fixedIdeal (innerAction P.torus) μ.toAddMonoidHom) a =
      0}
  (ε : StackLine.Iso (L'.tensor ((radicalLine _ hp hθ).tensor (radicalLine _ hp hθ)))
    (L.pullback (bunHopfMap X (Bialgebra.Quotient.mkBialgHom (R := k)
      (fixedIdeal (innerAction P.torus) μ.toAddMonoidHom)))))

variable {V}

variable {G : _} (hR : IsRealisation η G) {G' : _} (hR' : IsRealisation ηM G')
  (D₀ : HighestPart ((AddMonoidAlgebra.mapDomainBialgHom k l).comp Pd.torus) (ι.comp π))
  -- representations of highest weights `n μ`
  {V₀ : (levelRepresentations ((AddMonoidAlgebra.mapDomainBialgHom k l).comp
    Pd.torus)).FullSubcategory} {m : ℤ} (hV₀ : HasWeight (degreeCocharacter k Hd) m V₀.obj)
  (i₀ : D₀.functor.obj V₀ ≅ characterObj _ hg)
  {W₀ : ℕ → (levelRepresentations ((AddMonoidAlgebra.mapDomainBialgHom k l).comp
    Pd.torus)).FullSubcategory}
  (hW₀ : ∀ n : ℕ, HasWeight (degreeCocharacter k Hd) (n * m) (W₀ n).obj) [∀ n, Simple (W₀ n).obj]
  (hW₁ : ∀ n, Pd.IsHighestWeight ((levelValues _).obj (W₀ n)) (n • μ))

include hGd hdual hη hθω hL hS hcoeff hc hc' adj hD hηM hμr hdual' hPd' hlr hα h₀ h hlμ hd hdμ ht
  hψ hδ R hC₀ hj₀ hj₀' hb hL' hS' hQt hQ hSS hcoeff' hc₁ hc₂ adj' hV₀ i₀ hW₀ hW₁ in
/-- **Maps from words** to half-twisted crystals that vanish below a deep stratum are the maps from
the words of highest parts to their restrictions to the Levi subgroup. -/
theorem eventually_exists_isoAlong {W' : HoHalfTwisted L ⥤ HoHalfTwisted L}
    {D : WordValues (LabelWord x (levelRepresentations ((AddMonoidAlgebra.mapDomainBialgHom k
      l).comp Pd.torus)).FullSubcategory) (LabelWord.mul V₀).obj W' (squareRootGerbe L).deRham}
    (hD₀ : IsWordValue x (levelValues _) hS D)
    (hcov : ∀ a, ∃ (Y : Prestack k) (c : Y ⟶ D.tuples a), IsPerfectCover c)
    {Λ' : HoHalfTwisted L' ⥤ HoHalfTwisted L'}
    {D' : WordValues (LabelWord x (levelRepresentations ((AddMonoidAlgebra.mapDomainBialgHom k
      l).comp Pd.torus)).FullSubcategory) (LabelWord.mul V₀).obj Λ' (squareRootGerbe L').deRham}
    (hD₁ : IsWordValue x D₀.functor hS' D')
    (hcov' : ∀ a, ∃ (Y : Prestack k) (c : Y ⟶ D'.tuples a), IsPerfectCover c)
    (hbot : ∀ a T, vanishingValues X L' ⊥ _ ((D'.value a).obj T)) :
    let V₁ (N) := (colourPullback (evaluationAt x BG)).obj
      (hR.sheaves.obj ((levelValues _).obj (W₀ N)))
    let V₁' (N) := (colourPullback (evaluationAt x BM)).obj
      (hR'.sheaves.obj (D₀.functor.obj (W₀ N)))
    let e₁ := ofSheafColours (localSystems X BG) ⋙ e
    let e₁' := ofSheafColours (localSystems X BM) ⋙ e'
    let J := StableHomotopy.map (isStableCategory_halfTwisted L) (isStableCategory_halfTwisted L')
      (LeviTwist.halfTwistedAlong _ ε)
    ∀ᶠ N : ℕ in atTop, ∃ (E₀ : sheafColours (localSystems X BM))
      (C₁ : HoHalfTwisted L' ≌ HoHalfTwisted L') (_ : tensorRight E₀ ⋙ e₁' ≅ e₁' ⋙ C₁.functor)
      (s : ℕ → ℤ) (τ : ∀ d, (J ⋙ shiftFunctor _ (s (d + 1))) ⋙ Λ' ⟶ W' ⋙ J ⋙ shiftFunctor _ (s d)),
      IsCarriedOver (ofBorelDegree (leviPinning hG P hμ).toBorelTorus {startDegree P t - N • μ})
        (e₁'.obj (V₁' N ⊗ E₀)) ∧
      Nonempty (WordMaps.IsoAlong (D.maps (𝟙 _) ((halfTwistedSheaf L).obj (e₁.obj (V₁ N))))
        (D'.maps (𝟙 _) ((halfTwistedSheaf L').obj (e₁'.obj (V₁' N ⊗ E₀))))
        (fun d => J ⋙ shiftFunctor _ (s d)) τ
        (fun d => vanishingHalfTwisted L (β.below (X := X) C δ (genus k F) (N + d)))
        (IsDeepWord Pd β m N)) := by
  intro V₁ V₁' e₁ e₁' J
  have hM := isReductive_levi hG P.toBorelTorus μ.toAddMonoidHom
  have ev₂ := eventually_vanishingValues hG hGd hdual hη hS hψ hδ R hC₀ β hD₀ m
  have ev₃ := eventually_exists_start hG hGd hdual hη hθ hθω hL hS hcoeff hc hc' adj x hD hηM hμ hμr
    hdual' hPd' h₀ h hd hdμ hg ht hψ hδ R hC₀ hj₀ hj₀' hb β hL' hS' hcoeff' hc₁ hc₂ adj' ε hR hR' D₀
    hV₀ i₀ hW₀ hW₁
  have ev₄ := eventually_nonempty_isoAlong hG hGd hdual hη hθ hθω hS hD hηM x hμ hμr hdual' hPd' hlr
    hα h₀ h hlμ hd hdμ hg hψ hδ R hC₀ hj₀ hj₀' hb β hS' hQt hQ hSS ε D₀ hV₀ i₀ hD₀ hD₁
  have ev₇ := eventually_ofBorelDegree_le hG hμ hψ hδ R hC₀ hj₀ hj₀' hb β
  have ev₈ := β.eventually_exists_triangle hψ hδ (hC₀.symm ▸ R) L
  obtain ⟨q⟩ := LeviTwist.nonempty_halfTwistedAlong_comp_iso _ ε
  have ev := ev₂.and (ev₃.and (ev₄.and (ev₇.and ev₈)))
  refine ev.mono ?_
  rintro N ⟨h₂, ⟨E₀, C₁, i₁, r, Y, i₂, c₀, hc₀, hcar⟩, ⟨s₀, τ, hτ⟩, h₇, h₈⟩
  obtain ⟨A₀, S₀, a₀, r₀, δ₀, hT₀, hS₀, hA₀⟩ := h₈ (e₁.obj (V₁ N))
  have hU := β.isOpenPart_below (X := X) C δ (genus k F) N
  have := isStableUnderShift_vanishingHalfTwisted L hU.of_hom
  have hF := (leftOrthogonal_obj₁_iff hT₀).1 hA₀
  have hT := β.isOpenPart_leviPart C δ (genus k F) N hC₀ hj₀ hj₀' (X := X)
  exact ⟨E₀, C₁, i₁, s₀, τ, hcar, WordValues.nonempty_isoAlong (E := IsDeepWord Pd β m N)
    (𝒪 := fun d => vanishingHalfTwisted L (β.below (X := X) C δ (genus k F) (N + d))) hU.of_hom hT
    (fun a _ => exists_finiteType_squareRootGerbe hM L' a) q i₂ (hcar.mono h₇) hc₀
    ⟨S₀, r₀, hS₀, hF⟩ hcov hcov' h₂ hbot hτ⟩

end SatakeTheory.MainEquivalence

end
