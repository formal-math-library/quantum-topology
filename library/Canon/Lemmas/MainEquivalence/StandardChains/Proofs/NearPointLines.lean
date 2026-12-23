import Canon.Lemmas.MainEquivalence.CasselmanShalika.DualHighestWeights
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ConstantKernel
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.FunctionKernels
import Canon.Lemmas.MainEquivalence.StandardChains.Proofs.NearPointValues

/-!
# The line of the functions of a degree on the cone

The functions of a degree on the cone of highest weight vectors of the dual group have a Hecke
colour.  Over ordered zeros of a section its kernel at a bundle and its push is a product of values
at the zeros, smooth locally.  The values are those of one line bundle with connection on the curve
for all degrees and all sections.

## Main result

* `MainEquivalence.exists_nearPointLine`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Opposite Simplicial SSet AlgebraicGeometry HopfAlgebra
  DerivedGeometry InfinityCat LanglandsStatement LanglandsTheory LanglandsSpectral
open ClassicalLanglands hiding schemePrestack
open LanglandsTheory.CrystalPoint (smooth_of_fullSubcategory isSeparated_of_fullSubcategory
  schemePrestack)
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack hiding deRhamMap
open LanglandsTheory.BunPicard (inducedFunctor)
open LanglandsTheory.RanTuples (Labels)
open LanglandsStatement.FactorisationOperation (identity)
open SatakeTheory SatakeTheory.CoarseFunctor SatakeTheory.DerivedFoundations SatakeTheory.HeckeKernel
open SatakeTheory.LocalHecke SatakeTheory.MainEquivalence SatakeTheory.ModuleFibre SatakeTheory.OneLabel
open SatakeTheory.OpenWindow SatakeTheory.Parabolic SatakeTheory.Tori
open scoped TensorProduct

namespace MainEquivalence

attribute [local instance high] containsZero_isQuasicoherentDModule
attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory
  StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver HopfAlgebra.finiteType_addMonoidAlgebra

open CartesianMonoidalCategory in
/-- **The line of the functions of a degree**: the kernels of their Hecke colours at a bundle and
its push are products of values of one line bundle with connection on the curve at ordered zeros,
smooth locally. -/
theorem exists_nearPointLine {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H]
    [HopfAlgebra k H] [Algebra.FiniteType k H] [Algebra.FinitePresentation k H]
    [ConnectedSpace (PrimeSpectrum H)]
    (hG : IsReductive k H) {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    {P : Pinning k H Λ} {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [Algebra.FiniteType k Hd]
    [ConnectedSpace (PrimeSpectrum Hd)] (hGd : IsReductive k Hd)
    {Pd : Pinning k Hd (Module.Dual ℤ Λ)} (hdual : P.IsDual Pd)
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
    (θ : CanonicalSquareRoot X.hom) {BG BL Z : Prestack k}
    {η : classifyingPoints k Hd ⟶ BG.obj} (hη : IsClassifyingStack k Hd η)
    {ηL : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ BL.obj} (hηL : IsClassifyingStack k _ ηL)
    {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
    (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S)
    -- the cone
    {l : Module.Dual ℤ Λ →+ ℤ} {μ : Module.Dual ℤ Λ} {d : Hd}
    {g : GroupLike k (ParabolicFunctions Pd.torus l)} (hl : Pd.toBorelTorus.IsDominant l)
    (hd : IsCellFunction Pd.torus l d g) (hdμ : Pd.torus d = AddMonoidAlgebra.single μ 1)
    {ζ' : (ClassicalPrestack.quotient (affineAction (invariantCoaction (graphHom
      (Bialgebra.Quotient.mkBialgHom (R := k) (attractorIdeal (innerAction Pd.torus) l))
        g)))).animatedPoints ⟶ Z.obj} {f : Z ⟶ Prestack.prod BG BL}
    (hf : IsAffineQuotient (productClassifyingMap η ηL) _ ζ' f)
    (hμ : P.IsDominant μ.toAddMonoidHom)
    -- the functions of a degree
    {c₀ : (SheafClasses BL)ˣ} (hc₀ : IsRepresentationClass ηL (degreeZero (characterComodule
      (AddMonoidAlgebra.single (-1 : ℤ) (1 : k)) (AddMonoidAlgebra.isGroupLikeElem_single_one _)))
        (c₀ : SheafClasses BL)) {β₀ : qcohHo.obj (op (ranSpread X (Prestack.prod BG BL)))}
    {β : (sheafPullback (ranSpreadMap X f)).obj β₀ ⟶ Tori.unitSheaf (ranSpread X Z)}
    (D : FunctionDegrees c₀ β) (π : point k ⟶ BL) :
    ∃ M : (QCoh (LanglandsStatement.schemeDeRham X) : SSet.{u + 1}) _⦋0⦌,
      IsLineBundle (LanglandsStatement.schemeDeRham X) M ∧
      ∀ {m : ℕ} {N : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) _⦋0⦌}
        (_ : (toSheafColours _).obj (hoObj N) ≅ (D.nearPoint π m).obj)
        {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L}
        {hχ : IsDetRatio χ} (hL : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
        {v₀ : partPoints (Limits.pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
          automorphicPoints.toOperation k H X) (colourChain.{u} m) ⟶ moduleFamily k}
        (hv₀ : IsCorrespondenceSection
          (Limits.pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
            automorphicPoints.toOperation k H X)
          (Limits.pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k))
          (moduleFamilyProj k) (colourChain.{u} m) v₀)
        {T₀ : (automorphicFamily k H X : SSet.{u + 1}) _⦋0⦌}
        (_ : S.app _ ((fromSpreadSheaves X BG m).app _ N).1 = T₀) (_ : T₀.1 = ⟨_, v₀, hv₀⟩)
        -- a bundle and its push
        {B : CommAlgCat.{u} k} {ℓ : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op B))}
        {s : SectionOfLine ℓ} [Mono (lift s.partToCurve s.partToBase)]
        {ϖ : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ P.borel} {γ : Contraction P.toBorelTorus.borelGroup}
        {γ' : Contraction P.toBorelTorus.torusGroup} (_ : γ.cocharacter = groupMap
          ((AddMonoidAlgebra.mapDomainBialgHom k μ.toAddMonoidHom).comp
            P.toBorelTorus.torusRestriction))
        {W W₀ : BunPoint X P.toBorelTorus.torusGroup} {τ : TypePush γ' W W₀} {r : τ.SectionMap s}
        {R : BunPoint X P.toBorelTorus.borelGroup ⥤ (squareRootGerbe L).obj}
        {i : R ⋙ (squareRootGerbeProj L).toFunctor ≅ inducedFunctor X P.toBorelTorus.borelInclusion}
        {φ₀ : B ⟶ W₀.algebra} {hφ₀ : φ₀ ≫ τ.base = r.base}
        {y : (rootedPairsOff L s.partToBase s.partToCurve).obj}
        (_ : r.IsPushPair (groupMap ϖ) i γ hφ₀ y)
        -- ordered zeros
        {q : ℕ} {e : Fin (m + 1) → Fin q} {Q : CommAlgCat.{u} k} {O : ClassicalPrestack k}
        {α : O.toBasedCategory ⥤ᵇ (rootedPairsOff L s.partToBase s.partToCurve).toBasedCategory}
        {Φ : O.toBasedCategory ⥤ᵇ (affineBase Q).toBasedCategory}
        {φ : (affineBase Q).toBasedCategory ⥤ᵇ (affineBase B).toBasedCategory}
        (hΦ : Φ.comp φ = α.comp (pairsToBase L)) {Y : Over (Spec (CommRingCat.of k))}
        {p' : Y ⟶ (algSpec (.of k)).obj (op Q)} {q' : Y ⟶ s.part}
        (hq : IsPullback q' p' s.partToBase ((algSpec (.of k)).map (affineMap φ).op))
        {z : Fin (mapOperation (colourAction.{u + 1} m e)).tgt.size →
          ((algSpec (.of k)).obj (op Q) ⟶ X)}
        (o : graphsComplement (fun j => z (actionLabels e j)) ⟶ Y)
        (ho : o ≫ lift (q' ≫ s.partToCurve) p' = graphsComplementι fun j => z (actionLabels e j))
        (_ : (s.pullback (X ◁ (algSpec (.of k)).map (affineMap φ).op)).HasZeros
          fun j => z (actionLabels e j)) {a : O.obj} [Algebra.Smooth k (O.p.obj a)]
        (_ : y ⟶ α.obj a),
        AgreeLocally (pullbackClass (deRhamMap (pointsTo a))
            (pullbackClass (deRhamMap ((extensionLabels hΦ hq o ho).chains (isStep_colourAction e)))
              (Prestack.sheafClass (labelsChainSheaf hL e hv₀))))
          (∏ i : Fin (m + 1), weightValue P.toBorelTorus μ.toAddMonoidHom (Prestack.sheafClass M)
            (testHom (fromBase Φ a) ≫ z (actionLabels e ⟨i⟩))) := by
  let _ (Y : (smoothSeparatedFiniteType k).FullSubcategory) : HasDerivedCategory (DModule Y.obj) :=
    HasDerivedCategory.standard _
  have := hG.1
  have := hGd.1
  choose V hV₀ v hv₀ hv hV using
    hd.exists_simple_isHighestWeight hGd Pd.toBorelTorus hl hdμ
  obtain ⟨x, hx, -⟩ := exists_isRepresentationClass hη
  have := quasicategory_dgAlgebra k
  have h (n) : ∃ O : sheafColours BG,
      IsRepresentationClass η (degreeZero (V n)) (toSkeleton O) := by
    obtain ⟨O, hO⟩ : ∃ O : sheafColours BG, toSkeleton O = x (degreeZero (V n)) :=
      Quotient.exists_rep _
    exact ⟨O, hO ▸ hx _⟩
  choose 𝒱 h𝒱 using h
  choose 𝒱' p𝒱 using fun n => exists_exactPairing_sheaf hη (h𝒱 n)
  let _ (n) : ExactPairing (𝒱 n) (𝒱' n) := (p𝒱 n).some
  choose U pU hU using fun n => exists_dual_representationClass
    (hm := isCoCartesianFamily_moduleFamilyProj k) (O' := 𝒱' n) hη (h𝒱 n)
  let _ (n) : ExactPairing (V n) (U n) := (pU n).some
  have hU₀ (n : ℕ) : Simple (U n) :=
    let _ : HasRightDual (V n) := ⟨U n⟩
    simple_rightDual hGd.isSemisimple_comod (V := V n)
  obtain ⟨𝒜⟩ := nonempty_halfFormAtlas θ
  obtain ⟨F⟩ := nonempty_adjointForm hG
  have hH := (leftFibrations_chains (X := X) hG).1
  obtain ⟨E, hE, hloc, hpull, hEc, hE₀, hext, -⟩ := exists_monoidal_isCrystalComparison k
  have hq := isCoCartesianFibration_localHeckeSheaves (X := X) hG
  have := hq.1
  have : InnerFibration (automorphicFamily.proj k H X) :=
    (isCoCartesianFibration_fullSubfamily hq (isPushforwardClosed_isHalfTwisted hG)).1
  obtain ⟨ρ, hρ, J, hJw, hJ⟩ :=
    exists_constantKernel hG 𝒜 F hH hGd hE hloc hpull hEc hE₀ hext hdual hη
  choose κ hκ using fun n => ((representationsOfReductiveGroups_proved k Hd (Module.Dual ℤ Λ) hGd
    Pd.toBorelTorus).2.1 _ (hU₀ n)).2.1.exists
  obtain ⟨g₀, s₀, hg₀, -, hs₀⟩ := exists_isDominant_comp hG P.toBorelTorus (-μ.toAddMonoidHom)
  obtain ⟨M, hM, hJM⟩ := hJ S hS (U 1) (hU₀ 1)
  refine ⟨M, hM, ?_⟩
  intro m N i₀ L χ hχ hL v₀ hv₀' T₀ hT₀ hT₀' B ℓ s _ ϖ γ γ' hγ W W₀ τ r R i φ₀ hφ₀ y hy q e Q O α
    Φ φ hΦ Y p' q' hq z o ho hz a _ m'
  subst hT₀
  have hκ' (n : ℕ) : (κ n).toAddMonoidHom = n • (-μ.toAddMonoidHom).comp (s₀ : Λ →+ Λ) := by
    have h₀ : (-(n • μ).toAddMonoidHom).comp (s₀ : Λ →+ Λ) =
        n • (-μ.toAddMonoidHom).comp (s₀ : Λ →+ Λ) := by
      ext
      simp
    rw [← h₀]
    refine eq_comp_of_isHighestWeight hdual hG hGd (hV n) (hκ n) hg₀ ?_
    rw [h₀]
    exact fun α hα => nsmul_nonneg (hs₀ α hα) n
  have hN : Prestack.sheafClass N = toSkeleton (D.nearPoint π m).obj := congr_toSkeleton_of_iso i₀
  have key := agreeLocally_nearPoint_of_isPushPair hG 𝒜 F hρ hH hE hloc hpull hE₀ hL hGd hη hηL hl
    hf hc₀ hv₀ hv h𝒱 D π hS.1 hU (J := fun n => J (U n)) (fun n => hJ S hS _ (hU₀ n)) hs₀
      (fun n {_ _} hV' hs' => hκ' n ▸ hJw (hU₀ n) (hκ n) hV' hs') (RK1.isUnit_sheafClass hM) hJM hN
        hv₀' hT₀' hγ hy hg₀ hΦ hq o ho hz m'
  have hw {R : CommAlgCat.{u} k} (x : testScheme R ⟶ X) : weightValue P.toBorelTorus
      ((-μ.toAddMonoidHom).comp (s₀ : Λ →+ Λ)) (Prestack.sheafClass M) x =
        weightValue P.toBorelTorus μ.toAddMonoidHom (Prestack.sheafClass M) x := by
    rw [weightValue, comp_twoRho_eq hG hμ hg₀ hs₀]
    rfl
  exact (congrArg _ (Finset.prod_congr rfl fun _ _ => hw _)).mp key

end MainEquivalence

end
