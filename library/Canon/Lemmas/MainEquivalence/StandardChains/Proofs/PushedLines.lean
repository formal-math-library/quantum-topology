import Canon.Lemmas.MainEquivalence.StandardChains.Proofs.NearPointLines
import Canon.Lemmas.MainEquivalence.StandardChains.Proofs.PushedInvariants

/-!
# The invariants of the functions of a degree on the cone at a bundle and its push

The functions of a degree on the cone of highest weight vectors of the dual group have a Hecke
colour.  At a bundle and its push along a section, the invariants of its kernel over the ordered
zeros are a product of values of one line bundle with connection on the curve, up to finite order.

## Main result

* `MainEquivalence.exists_hasPushValues`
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

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory
  StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver HopfAlgebra.finiteType_addMonoidAlgebra

open CartesianMonoidalCategory in
/-- **The line of the functions of a degree**: at a bundle and its push, the invariants of the
kernels of their Hecke colours are products of values of one line bundle with connection on the
curve at the zeros, up to finite order. -/
theorem exists_hasPushValues {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H]
    [HopfAlgebra k H] [Algebra.FiniteType k H] [Algebra.FinitePresentation k H]
    [ConnectedSpace (PrimeSpectrum H)] [∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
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
        {ϖ : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ P.borel} {γ : Contraction P.toBorelTorus.borelGroup}
        {γ' : Contraction P.toBorelTorus.torusGroup} (_ : γ.cocharacter = groupMap
          ((AddMonoidAlgebra.mapDomainBialgHom k μ.toAddMonoidHom).comp
            P.toBorelTorus.torusRestriction))
        {R : BunPoint X P.toBorelTorus.borelGroup ⥤ (squareRootGerbe L).obj}
        (i : R ⋙ (squareRootGerbeProj L).toFunctor ≅
          inducedFunctor X P.toBorelTorus.borelInclusion),
        HasPushValues i ϖ hL hv₀ γ γ' μ.toAddMonoidHom (Prestack.sheafClass M) := by
  obtain ⟨M, hM, h⟩ := exists_nearPointLine hG hGd hdual θ hη hηL hS hl hd hdμ hf hμ hc₀ D π
  refine ⟨M, hM, ?_⟩
  intro m N i₀ L χ hχ hL v₀ hv₀ T₀ hT₀ hT₀' ϖ γ γ' hγ R i
  apply hasPushValues_of_agreeLocally
  intro V W t _ f hf a hp A φ U p' q hq z d hd hz w _ g
  exact h i₀ hL hv₀ hT₀ hT₀' hγ hp (e := id) (fiberProduct_condition φ (pairsToBase L)) hq (z := z)
    d hd hz g

end MainEquivalence

end
