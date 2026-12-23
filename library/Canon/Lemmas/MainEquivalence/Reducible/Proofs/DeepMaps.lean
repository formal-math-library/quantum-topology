import Canon.Lemmas.MainEquivalence.Crystals.Proofs.ShiftPowers
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ShiftedWords
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ZeroModules
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.InducedSheaves
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.LeviWords
import Canon.Lemmas.MainEquivalence.LeviDatum.PositiveDegree
import Canon.Lemmas.MainEquivalence.Reducible.BraidedDuals
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.DeepComparisons
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.RepresentationWords

/-!
# Maps from deep words to crystals on the bundles of a Levi subgroup

Words of graded representations of the dual group of a reductive group `G` act on half-twisted
crystals, and so do the words of their highest parts for a Levi subgroup `M` of `G`.  Let the word
be deep, and take crystals that vanish below a deep stratum.  On the bundles for `M` that have a
deep type, the maps from the value of the word for `G` are those from the value for `M`.

## Main result

* `SatakeTheory.MainEquivalence.eventually_nonempty_isoAlong`: these bijections.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack Limits
  Pretriangulated LanglandsStatement LanglandsTheory LanglandsSpectral ClassicalLanglands HopfAlgebra
  SatakeTheory.Parabolic MonoidalCategory SatakeTheory.CoarseFunctor SatakeTheory.Tori FDComod Function
  Filter ClassicalLanglands.BunG CurveField TensorProduct _root_.MainEquivalence
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open InfinityCat (IsCoCartesianFibration Operation)

namespace SatakeTheory.MainEquivalence

attribute [local instance] quasicategory_dgAlgebra Tori.flat_hopfGroup
  Tori.locallyOfFinitePresentation_hopfGroup

/-- Inverse images of half-twisted crystals commute with shifts. -/
theorem nonempty_halfTwistedAlong_shift_iso {k : Type u} [Field k] [CharZero k]
    {X Y : ClassicalPrestack k} {L : StackLine X} {N R : StackLine Y}
    (J : Y.toBasedCategory ⥤ᵇ X.toBasedCategory)
    (ε : StackLine.Iso (N.tensor (R.tensor R)) (L.pullback J)) (n : ℤ) :
    Nonempty (StableHomotopy.map (isStableCategory_halfTwisted L) (isStableCategory_halfTwisted N)
        (LeviTwist.halfTwistedAlong J ε) ⋙ shiftFunctor _ n ≅
      shiftFunctor _ n ⋙ StableHomotopy.map _ _ (LeviTwist.halfTwistedAlong J ε)) := by
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u}
    (F := LeviTwist.halfTwistedAlong J ε) (hC := isStableCategory_halfTwisted L)
    (hD := isStableCategory_halfTwisted N)
    (preservesSmallColimits_halfTwistedPullback (LeviTwist.rootTwistAlong_map_negHom J ε))
  exact ⟨(Functor.commShiftIso _ n).symm⟩

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)] {Λ : Type u} [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  [Algebra.FiniteType k Hd] [ConnectedSpace (PrimeSpectrum Hd)] {BG : Prestack k}
  {η : classifyingPoints k Hd ⟶ BG.obj} {L : StackLine (bunStack X (hopfGroup k H))}
  (hG : HopfAlgebra.IsReductive k H) {P : HopfAlgebra.Pinning k H Λ}
  (hGd : HopfAlgebra.IsReductive k Hd) {Pd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ Λ)}
  (hdual : P.IsDual Pd) (hη : IsClassifyingStack k Hd η)
  -- the Satake functor
  {θ : X.left.Modules} (hθ : Scheme.Modules.IsLocallyFreeOfRank 1 θ)
  (hθω : Nonempty (Scheme.Modules.tensorObj θ θ ≅ Scheme.canonicalBundle X.hom))
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S)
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
  -- the character of the parabolic subgroup
  (hlr : Pd.toBorelTorus.radicalCoroots l = l) {α : Module.Dual ℤ Λ}
  (hα : α ∈ Pd.toBorelTorus.simpleRoots) (h₀ : 0 < l α)
  (h : ∀ β ∈ Pd.toBorelTorus.simpleRoots, β ≠ α → l β = 0)
  (hlμ : ∀ α ∈ Pd.positiveRoots, ∀ c, Pd.IsCoroot α c → (l α = 0 ↔ c μ = 0))
  {d : Hd} {g : GroupLike k (ParabolicFunctions Pd.torus l)} (hd : IsCellFunction Pd.torus l d g)
  (hdμ : Pd.torus d = AddMonoidAlgebra.single μ 1) (hg : IsGroupLikeElem k (ι (π d)))
  -- deep types
  {t : ℤ} {I F : Type u} [Finite I] {C₀ : CellDatum k H I Λ (Λ →+ ℤ)} [C₀.P.IsReduced]
  {b : C₀.P.Base} {n : b.support → ℕ} {V : ∀ i : b.support, C₀.FundamentalRep b i (n i)} [Field F]
  [Algebra k F] [IsCurveField k F] {C : TwoChartCover X.hom}
  {ψ : k ⊗[k] C.toTwoChartCurve.A →ₐ[k] F} (hψ : TwoChartCurve.IsFunctionField ψ) {δ : ℕ}
  (hδ : (δ : ℤ) = degree (poleDivisor (k := k) (ψ (C.toTwoChartCurve.coord k))))
  (R : RootDecomposition P.torus C₀.P) (hC₀ : C₀.torus = P.torus) {j₀ : b.support}
  (hj₀ : μ (C₀.P.root j₀) < 0) (hj₀' : ∀ j ∈ b.support, j ≠ j₀ → μ (C₀.P.root j) = 0)
  (hb : leviBorelTorus hG (R.toBorelTorus P.isMaximalTorus b) μ.toAddMonoidHom =
    leviBorelTorus hG P.toBorelTorus μ.toAddMonoidHom)
  (β : CellDatum.DeepTypes V (t • ∑ᶠ β ∈ P.toBorelTorus.positiveCoroots, (β : Λ →+ ℤ))
    μ.toAddMonoidHom j₀)
  -- the Satake functor of the Levi subgroup
  {L' : StackLine (bunStack X (hopfGroup k
    (H ⧸ fixedIdeal (innerAction P.torus) μ.toAddMonoidHom)))}
  {S' : representationFamily X BM ⟶ (automorphicFamily k
    (H ⧸ fixedIdeal (innerAction P.torus) μ.toAddMonoidHom) X : SSet.{u + 1})}
  (hS' : IsSatakeMap (leviPinning hG P hμ).toBorelTorus Pd'.toBorelTorus ηM S')
  {Qd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ Λ)} (hQt : Qd.torus = Pd.torus)
  (hQ : (R.toPinning P.isMaximalTorus b).IsDual Qd)
  (hSS : IsLeviSatake (R.toPinning P.isMaximalTorus b) (leviPinning hG P hμ) (-μ.toAddMonoidHom)
    (Bialgebra.Quotient.mkBialgHom (R := k) _) Qd Pd' η ηM θ S S')
  -- the lines on the bundles of the Levi subgroup
  {hp : ∀ a ∈ fixedIdeal (innerAction (R.toPinning P.isMaximalTorus b).torus) (-μ.toAddMonoidHom),
    Bialgebra.Quotient.mkBialgHom (R := k) (fixedIdeal (innerAction P.torus) μ.toAddMonoidHom) a =
      0}
  (ε : StackLine.Iso (L'.tensor ((radicalLine _ hp hθ).tensor (radicalLine _ hp hθ)))
    (L.pullback (bunHopfMap X (Bialgebra.Quotient.mkBialgHom (R := k)
      (fixedIdeal (innerAction P.torus) μ.toAddMonoidHom)))))
  -- the highest parts
  (D₀ : HighestPart ((AddMonoidAlgebra.mapDomainBialgHom k l).comp Pd.torus) (ι.comp π))
  {V₀ : (levelRepresentations ((AddMonoidAlgebra.mapDomainBialgHom k l).comp
    Pd.torus)).FullSubcategory} {m : ℤ} (hV₀ : HasWeight (degreeCocharacter k Hd) m V₀.obj)
  (i₀ : D₀.functor.obj V₀ ≅ characterObj _ hg)

section Words

variable {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ} {χ' : RatioFamily.{u, u + 1} L'}
  {hχ' : IsDetRatio χ'} {hlG : SSet.leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
  {hlM : SSet.leftFibrations (nerveMap (HeckeChain.toBase χ' hχ'))}
  -- the labels
  {G₁ : _} {hR₁ : IsRealisation η G₁} {G₁' : _} {hR₁' : IsRealisation ηM G₁'}
  {V₁ : (levelRepresentations ((AddMonoidAlgebra.mapDomainBialgHom k l).comp
    Pd.torus)).FullSubcategoryᵒᵖ ⥤ sheafColours BG} [V₁.Braided]
  (p : DualPairing (levelValues _ ⋙ hR₁.sheaves) V₁)
  {V₁' : (levelRepresentations ((AddMonoidAlgebra.mapDomainBialgHom k l).comp
    Pd.torus)).FullSubcategoryᵒᵖ ⥤ sheafColours BM} [V₁'.Braided]
  (p' : DualPairing (D₀.functor ⋙ hR₁'.sheaves) V₁')
  {hH : IsReductive k H}
  {hH' : IsReductive k (H ⧸ fixedIdeal (innerAction P.torus) μ.toAddMonoidHom)}

include hGd hdual hη hθω hD hηM hdual' hPd' hlr h₀ h hlμ hd hdμ hb hQt hQ hSS hψ hδ R hV₀ i₀ p p' hα
  hμr in
/-- The maps from deep words, for chosen actions of the words. -/
private theorem eventually_nonempty_isoAlong_aux {W : HoHalfTwisted L ⥤ HoHalfTwisted L}
    {W' : HoHalfTwisted L' ⥤ HoHalfTwisted L'}
    (A₁ : CrystalWords hS.1 hlG x V₁ V₀ W
      (satakeRead hH (isCoCartesianFamily_moduleFamilyProj k) hS.1))
    (A₁' : CrystalWords hS'.1 hlM x V₁' V₀ W'
      (satakeRead hH' (isCoCartesianFamily_moduleFamilyProj k) hS'.1)) :
    let J := StableHomotopy.map (isStableCategory_halfTwisted L) (isStableCategory_halfTwisted L')
      (LeviTwist.halfTwistedAlong _ ε)
    ∀ᶠ N in atTop, ∃ (s : ℕ → ℤ)
      (τ : ∀ d, (J ⋙ shiftFunctor _ (s (d + 1))) ⋙ W' ⟶ W ⋙ J ⋙ shiftFunctor _ (s d)),
      let j := gerbePart L' (β.isOpenPart_leviPart C δ (genus k F) N hC₀ hj₀ hj₀')
      ∀ M, Nonempty (WordMaps.IsoAlong
        ((A₁.modules.values (splitProd X (squareRootGerbe L))).maps
          (j ≫ ClassicalPrestack.deRhamMap (LeviTwist.rootTwistAlong _ ε)) M)
        ((A₁'.modules.values (splitProd X (squareRootGerbe L'))).maps j M)
        (fun d => J ⋙ shiftFunctor _ (s d)) τ
        (fun d => vanishingHalfTwisted L (β.below (X := X) C δ (genus k F) (N + d)))
        (IsDeepWord Pd β m N)) := by
  intro J₀
  have hl := (leftFibrations_chains (X := X) hH).1
  have hl' := (leftFibrations_chains (X := X) hH').1
  have hF := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ
  have hF' := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH' χ' hχ'
  have hlP : Pd.IsDominant l := Pd.toBorelTorus.isDominant_of_forall_simpleRoots hGd fun β hβ =>
    (eq_or_ne β α).elim (fun e => e ▸ h₀.le) fun e => (h β hβ e).ge
  have hm : 0 < m := (_root_.MainEquivalence.apply_pos_of_isDual hG hGd hdual hμ hμr hlP hlμ hα.1
    h₀).trans_eq (D₀.apply_eq_of_iso_characterObj hD hdμ hg hV₀ i₀)
  refine (nonempty_representationsAlone hχ hlG hl hF hS.1).elim fun z => ?_
  refine (nonempty_representationsAlone hχ' hlM hl' hF' hS'.1).elim fun z' => ?_
  refine (Int.eq_ofNat_of_zero_le hm.le).elim fun q hq => (exists_shiftPowers k).elim fun J hJ =>
    hJ.1.elim fun _ => ?_
  refine (_root_.MainEquivalence.exists_leviComparedWords hG hGd hdual hη hθ hθω hS hD hηM x hμ
    hdual' hPd' hlP hlr hlμ hd hg R (fun j hj => (eq_or_ne j j₀).elim (fun e => e ▸ hj₀.le)
      fun e => (hj₀' j hj e).le) hb hS' hQt hQ hSS ε hlG hlM hl hl' hF hF' z z' D₀ hR₁ hR₁' p p'
        hJ.2.1 hJ.2.2 (hq ▸ hV₀) (Int.natCast_pos.1 (hq ▸ hm)) i₀).elim
      fun W₁ h' => h'.elim fun ω h' => h'.2.2.2.elim fun κ hκ => ?_
  refine (PointWords.nonempty_valuesWith (hS := hS) hH A₁.toPointWords J hJ.2.2 q).elim fun B₁ => ?_
  have e (w : ℕ) : J₀ ⋙ shiftFunctor _ (-(w : ℤ)) ≅ shiftFunctor _ (-(w : ℤ)) ⋙ J₀ :=
    (nonempty_halfTwistedAlong_shift_iso _ ε _).some
  refine (CrystalWords.exists_isoAlong ε A₁ A₁' κ B₁ e).elim fun ε₁ he => he.elim fun τ he =>
    he.elim fun c he => ?_
  refine (eventually_isIso_comparedValues hG hGd hdual hη hS hD hηM hμ hdual' hPd' hS' hlr h₀ h hlμ
    hdμ hg hψ hδ R hC₀ hj₀ hj₀' β ε D₀ hV₀ i₀ p p' hJ.2.2 h'.1 h'.2.1 h'.2.2.1 hκ he.1
    c).mono fun M hM => ⟨fun d => -((q * d : ℕ) : ℤ), fun d => τ (q * d), fun K => ?_⟩
  have hd (d : ℕ) : ((q * d : ℕ) : ℤ) = d * m := by rw [hq, Nat.cast_mul, mul_comm]
  exact he.2 (E := IsDeepWord Pd β m M) (fun {d a} ha => (congrArg (HasDegree a) (hd d)).mpr ha.1) _
    (fun {d a} ha {T} hT => hM ha _ hT) K

end Words

include hGd hdual hη hθω hD hηM hdual' hPd' hlr h₀ h hlμ hd hdμ hb hQt hQ hSS hψ hδ R hV₀ i₀ hα
  hμr in
/-- **Maps from deep words** to crystals on the bundles of the Levi subgroup that have a deep type
are those from the words of the highest parts, for crystals that vanish below a deep stratum. -/
theorem eventually_nonempty_isoAlong {W : HoHalfTwisted L ⥤ HoHalfTwisted L}
    {E : WordValues (LabelWord x (levelRepresentations ((AddMonoidAlgebra.mapDomainBialgHom k
      l).comp Pd.torus)).FullSubcategory) (LabelWord.mul V₀).obj W (squareRootGerbe L).deRham}
    (hE : IsWordValue x (levelValues _) hS E) {W' : HoHalfTwisted L' ⥤ HoHalfTwisted L'}
    {E' : WordValues (LabelWord x (levelRepresentations ((AddMonoidAlgebra.mapDomainBialgHom k
      l).comp Pd.torus)).FullSubcategory) (LabelWord.mul V₀).obj W' (squareRootGerbe L').deRham}
    (hE' : IsWordValue x D₀.functor hS' E') :
    let J := StableHomotopy.map (isStableCategory_halfTwisted L) (isStableCategory_halfTwisted L')
      (LeviTwist.halfTwistedAlong _ ε)
    ∀ᶠ N in atTop, ∃ (s : ℕ → ℤ)
      (τ : ∀ d, (J ⋙ shiftFunctor _ (s (d + 1))) ⋙ W' ⟶ W ⋙ J ⋙ shiftFunctor _ (s d)),
      let j := gerbePart L' (β.isOpenPart_leviPart C δ (genus k F) N hC₀ hj₀ hj₀')
      ∀ M, Nonempty (WordMaps.IsoAlong
        (E.maps (j ≫ ClassicalPrestack.deRhamMap (LeviTwist.rootTwistAlong _ ε)) M) (E'.maps j M)
        (fun d => J ⋙ shiftFunctor _ (s d)) τ
        (fun d => vanishingHalfTwisted L (β.below (X := X) C δ (genus k F) (N + d)))
        (IsDeepWord Pd β m N)) := by
  obtain ⟨hH, χ, hχ, hlG, G, hR, V₁, p, A₁⟩ := hE
  obtain ⟨hH', χ', hχ', hlM, G', hR', V₁', p', A₁'⟩ := hE'
  let := DualPairing.braided (V := levelValues _ ⋙ hR.sheaves) p
  let := DualPairing.braided (V := D₀.functor ⋙ hR'.sheaves) p'
  exact eventually_nonempty_isoAlong_aux hG hGd hdual hη hθ hθω hS hD hηM x hμ hμr hdual' hPd'
    hlr hα h₀ h hlμ hd hdμ hg hψ hδ R hC₀ hj₀ hj₀' hb β hS' hQt hQ hSS ε D₀ hV₀ i₀ p p' A₁ A₁'

end SatakeTheory.MainEquivalence

end
