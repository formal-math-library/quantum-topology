import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.MovedTypes
import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.TypeCohomology
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.SatakeCoefficients
import Canon.Lemmas.MainEquivalence.Vacuum.Proofs.GluedVacuum
import Canon.Lemmas.MainEquivalence.VacuumCharacter.NormalisedFrames

/-!
# The vacuum coefficient of the values of a representation

The vacuum coefficient of the values of a representation at a half-twisted crystal is the cohomology
of the coefficient of the crystal at a type. The torus bundle of this type is that of the vacuum,
moved by the weight of the representation at a point of the curve.

## Main result

* `SatakeTheory.MainEquivalence.exists_vacuum_satakeAt_addEquiv`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsSpectral DerivedGeometry SSet LanglandsTheory LanglandsTheory.Hecke MonoidalCategory
  SatakeTheory.CoarseFunctor SatakeTheory.ModuleFibre TorusFrame CartesianMonoidalCategory Opposite
  Simplicial MainEquivalence
open LanglandsTheory.RanTuples (Labels)
open LanglandsTheory.BunPicard (inducedFunctor)
open DerivedGeometry.Prestack (QCoh isStableCategory_qcoh)
open SatakeTheory.PointFibre (ratPoint)
open scoped TensorProduct

namespace SatakeTheory.MainEquivalence

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver HopfAlgebra.finiteType_addMonoidAlgebra

/-- **The vacuum coefficient of the values of a representation** is the cohomology of a coefficient
at the type moved by the weight of the representation, naturally in the half-twisted crystal. -/
theorem exists_vacuum_satakeAt_addEquiv {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
    [∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
    (hG : IsReductive k H) {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    {P : Pinning k H Λ} {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
    (hGd : IsReductive k Hd) [ConnectedSpace (PrimeSpectrum Hd)]
    {Pd : Pinning k Hd (Module.Dual ℤ Λ)} (hdual : P.IsDual Pd)
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {BG : Prestack k}
    {η : classifyingPoints k Hd ⟶ BG.obj} (hη : IsClassifyingStack k Hd η)
    {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
    (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S)
    {L : StackLine (bunStack X P.toBorelTorus.ambientGroup)} {ξ : RatioFamily.{u, u + 1} L}
    {hξ : IsDetRatio ξ} {hG' : leftFibrations (nerveMap (HeckeChain.toBase ξ hξ))}
    {a : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) ⊗
      (LanglandsStatement.halfTwisted L : SSet.{u + 1}) ⟶
        halfTwistedProd L (pointsStack X (Labels.{u} 0))}
    (ha : IsColourValue hS.1 hG' a) {x : Labels.{u} 0 → (testScheme (CommAlgCat.of k k) ⟶ X)}
    {ι : Type u} [Fintype ι] (D : CellDatum k H ι Λ (Λ →+ ℤ)) (b : D.P.Base)
    (R : RootDecomposition P.torus D.P) (hDt : D.torus = P.torus) (hDr : D.root = R.rootCurve)
    (hDl : ∀ x l, D.P.toLinearMap x l = l x) (hDp : ∀ i, i ∈ D.lpos ↔ b.IsPos i)
    (hDb : P.HasBasedRootDatum D.P b) {θ : X.left.Modules}
    (hθω : Nonempty (Scheme.Modules.tensorObj θ θ ≅ Scheme.canonicalBundle X.hom))
    {F : SchemeTorsor P.toBorelTorus.torusGroup X} (hF : IsRhoTorsor P.toBorelTorus θ F)
    {M : ModuleCat.{u} k} [Module.Invertible k M]
    (i : StackLine.Iso ((StackLine.constant (bunUnipotentStack P.toBorelTorus X F) M).tensor
      (StackLine.constant (bunUnipotentStack P.toBorelTorus X F) M))
        (L.pullback (bunUnipotentToBunGroup P.toBorelTorus X F)))
    {χ : (bunUnipotentStack P.toBorelTorus X F).toBasedCategory ⥤ᵇ
        (ClassicalPrestack.affineLine k).toBasedCategory} (hχ : IsRootCharacter P F χ)
    {e : (Prestack.QCoh (ClassicalPrestack.affineLine k).deRham : SSet.{u + 1}) _⦋0⦌} {δ : ℤ}
    {coeff : (LanglandsStatement.halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k)}
    (he : IsExponentialCrystal e)
    (hcoeff : IsTwistedCohomology ((LanglandsStatement.halfTwisted L).ι ≫
      Prestack.underlyingPullback (ClassicalPrestack.deRhamMap (rootSection
        (bunUnipotentToBunGroup P.toBorelTorus X F) i)))
          ((Prestack.underlyingPullback (ClassicalPrestack.deRhamMap χ)).app _ e) (2 * δ) coeff)
    {r : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ P.borel} (hinj : Function.Injective P.productHom)
    (hr : ∀ f, P.productHom (r f) = f ⊗ₜ[k] 1) {c : Contraction P.toBorelTorus.borelGroup}
    {c' : Contraction P.toBorelTorus.torusGroup} (hc' : c'.act = snd _ _)
    (hc : c.IsCompatible c' (groupMap r)) {ν : Λ →+ ℤ}
    (hν' : c'.cocharacter = groupMap (AddMonoidAlgebra.mapDomainBialgHom k ν)) (hν : c.cocharacter =
      groupMap ((AddMonoidAlgebra.mapDomainBialgHom k ν).comp P.toBorelTorus.torusRestriction))
    {T : SchemeTorsor P.toBorelTorus.torusGroup (X ⊗ (algSpec (.of k)).obj (op (.of k k)))}
    (p : TypePush c' ⟨.of k k, T⟩ (constantType F)) {m : ℕ}
    (hp : p.sec.HasZeros fun _ : Fin m => x ⟨0⟩) (O : RepresentationSheaf X η)
    (hκ : P.IsDominant (m • ν)) (hO : IsOppositeWeight S P D (x ⟨0⟩) O.1 (m • ν))
    {ψ : ∀ E : BundlesOfType X (groupMap r) ⟨.of k k, T⟩, E.right.algebra}
    (hψ : ∀ {E E' : BundlesOfType X (groupMap r) ⟨.of k k, T⟩} (m : E ⟶ E'),
      m.right.map (ψ E) = ψ E')
    (hψ₀ : p.IsPullbackFunction c ψ fun E => lineValue χ (constantTypePoint hinj hr F E))
    {rt : BunPoint X P.toBorelTorus.borelGroup ⥤ (squareRootGerbe L).obj}
    (j : rt ⋙ (squareRootGerbeProj L).toFunctor ≅ inducedFunctor X P.toBorelTorus.borelInclusion)
    {b' : BundlesOfType X (groupMap r) ⟨.of k k, T⟩} [Algebra.Smooth k
      ((squareRootGerbe L).p.obj ((CoefficientDatum.ofRoots j ⟨.of k k, T⟩ ψ hψ).point.obj b'))]
    (hb' : IsFreeAtlas (BundlesOfType.toAlgebra X (groupMap r) ⟨.of k k, T⟩) b') :
    ∃ (q : ℤ) (φ : ∀ N : StableHomotopy (isStableCategory_halfTwisted L),
        (unitObject (Prestack.point k) ⟶ (StableHomotopy.map (isStableCategory_halfTwisted L)
          (isStableCategory_qcoh _) coeff).obj ((satakeAt η a x O).obj N)) ≃+
        ((CoefficientDatum.ofRoots j ⟨.of k k, T⟩ ψ hψ).cohomology b' q).obj N),
      ∀ {N N'} (f : N ⟶ N') (u), φ N' (u ≫ (StableHomotopy.map (isStableCategory_halfTwisted L)
        (isStableCategory_qcoh _) coeff).map ((satakeAt η a x O).map f)) =
          ((CoefficientDatum.ofRoots j ⟨.of k k, T⟩ ψ hψ).cohomology b' q).map f (φ N u) := by
  refine (LanglandsTheory.LoopFamilies.exists_uniformizer (ratPoint (x ⟨0⟩))).elim fun t ht => ?_
  refine (exists_normalisedFrame ht hθω hF hχ hG hDt hDb).elim fun w h => h.elim fun τ h =>
    h.elim fun l h => ?_
  refine (exists_satakeAt_coefficient_iso hG hGd hdual hη hS ha ht D b R hDt hDr hDl hDp hDb O hκ hO
    h.1 h.2.1 h.2.2.1 h.2.2.2.1).elim fun n q => q.elim fun i₀ q => q.elim fun f q => q.elim
      fun hw q => q.elim fun A q => q.elim fun n' q => q.elim fun i₁ q => q.elim fun f' q =>
        q.elim fun hw' q => q.elim fun A' q => (q (2 * δ)).elim fun q e => ?_
  have hl : lineValue χ A.point = A.character l :=
    h.2.2.2.2 A.point i₀ f A.coord hw.root_mem A.isGluedBy
  have hl' (E : BundlesOfType X (groupMap r) (constantType F)) (x : Fin n' → E.right.algebra)
      (hx : w.IsGluedBy (constantTypePoint hinj hr F E) (w.gluing D i₁ f' x)) :
      lineValue χ (constantTypePoint hinj hr F E) = ∑ t, l (i₁ t) (f' t) • x t :=
    h.2.2.2.2 (constantTypePoint hinj hr F E) i₁ f' x hw'.root_mem hx
  have h₁ := exists_vacuum_addEquiv_gluedAtlas hG i he hcoeff hDt hw A hl
  have e' := TypePush.nonempty_ofRoots_coefficient_iso (P := P.toBorelTorus) hG hDt hinj hr hc' hc
    hν' hν p ht h.1 hp hw' A' (l := l)
    (ψ₀ := fun E => lineValue χ (constantTypePoint hinj hr F E)) hl' hψ hψ₀ j hb'
  have h₂ : ∃ φ : ∀ N : StableHomotopy (isStableCategory_halfTwisted L),
        (unitObject (Prestack.point k) ⟶ (satakeAt η a x O ⋙ StableHomotopy.map
          (isStableCategory_halfTwisted L) (isStableCategory_qcoh _) coeff).obj N) ≃+
        (satakeAt η a x O ⋙ A.coefficient l ⋙ DerivedCategory.homologyFunctor _ (2 * δ) ⋙
            forget₂ _ AddCommGrpCat.{u}).obj N,
      ∀ {N N'} (f : N ⟶ N') (u), φ N' (u ≫ (satakeAt η a x O ⋙ StableHomotopy.map
        (isStableCategory_halfTwisted L) (isStableCategory_qcoh _) coeff).map f) =
          (satakeAt η a x O ⋙ A.coefficient l ⋙ DerivedCategory.homologyFunctor _ (2 * δ) ⋙
            forget₂ _ AddCommGrpCat.{u}).map f (φ N u) :=
    h₁.elim fun φ hφ => ⟨fun N => φ ((satakeAt η a x O).obj N), fun f u => hφ _ u⟩
  have h₃ : Nonempty ((satakeAt η a x O ⋙ A.coefficient l) ⋙
      DerivedCategory.homologyFunctor _ (2 * δ) ≅ (CoefficientDatum.ofRoots j ⟨.of k k, T⟩ ψ
        hψ).coefficient b' ⋙ DerivedCategory.homologyFunctor _ q) :=
    e.map2 (fun e e' => e ≪≫
      Functor.isoWhiskerRight e'.symm (DerivedCategory.homologyFunctor _ q)) e'
  have h₄ : Nonempty (satakeAt η a x O ⋙ A.coefficient l ⋙
      DerivedCategory.homologyFunctor _ (2 * δ) ⋙ forget₂ _ AddCommGrpCat.{u} ≅
        (CoefficientDatum.ofRoots j ⟨.of k k, T⟩ ψ hψ).cohomology b' q) :=
    h₃.map fun i => Functor.isoWhiskerRight i (forget₂ _ AddCommGrpCat.{u})
  exact ⟨q, exists_natural_addEquiv_of_iso h₂ h₄⟩

end SatakeTheory.MainEquivalence

end
