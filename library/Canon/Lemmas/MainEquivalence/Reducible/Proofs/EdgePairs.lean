import Canon.Lemmas.LanglandsTheory.DetRatio.Exists
import Canon.Lemmas.MainEquivalence.Exchange.Proofs.CarriedValues
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.InvertibleCoefficients
import Canon.Lemmas.MainEquivalence.Reducible.CorepresentedPairs
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.DeepParts
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.EdgeVacuum

/-!
# Dual pairs at a deep stratum

Let a sequence of deep types grow along a coweight `μ` of the centre of a Levi subgroup. The left
adjoint of the Langlands functor takes the representations of highest weights `n μ` at a point of
the curve to crystals. For large `n`, the maps from them to the crystals that vanish below the
stratum `n` are the maps from one crystal for the Levi subgroup to the restrictions. This crystal is
the value of the left adjoint for the Levi subgroup at an invertible sheaf, and it is carried by the
bundles of the degree of the stratum.

## Main result

* `SatakeTheory.MainEquivalence.eventually_exists_isDualPair`
-/

noncomputable section

universe u

open CategoryTheory hiding inducedFunctor
open AlgebraicGeometry ClassicalLanglands CurveField DerivedGeometry DerivedGeometry.Prestack Filter
open HopfAlgebra LanglandsTheory LanglandsTheory.BunPicard LanglandsTheory.Hecke LanglandsSpectral
open LanglandsStatement
open MonoidalCategory Opposite SSet SatakeTheory.CoarseFunctor SatakeTheory.Parabolic SatakeTheory.Tori
open TensorProduct _root_.MainEquivalence _root_.MainEquivalence.LeviTwist
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open LanglandsTheory.RanTuples (Labels)

namespace SatakeTheory.MainEquivalence

set_option maxHeartbeats 1000000 in
/-- **Maps from the values of representations to crystals at a deep stratum** are the maps from a
value of the left adjoint for the Levi subgroup to their restrictions. -/
theorem eventually_exists_isDualPair {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
    {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FinitePresentation k H]
    [ConnectedSpace (PrimeSpectrum H)]
    {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [ConnectedSpace (PrimeSpectrum Hd)]
    {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
    (hG : IsReductive k H) {P : Pinning k H Λ} (hGd : IsReductive k Hd)
    {Pd : Pinning k Hd (Module.Dual ℤ Λ)} (hdual : P.IsDual Pd) (hη : IsClassifyingStack k Hd η)
    -- the Langlands functor
    {θ : X.left.Modules} (hθ : Scheme.Modules.IsLocallyFreeOfRank 1 θ)
    (hθω : Nonempty (Scheme.Modules.tensorObj θ θ ≅ Scheme.canonicalBundle X.hom))
    {L : StackLine (bunStack X (hopfGroup k H))} (hL : IsDetLine L)
    {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
    (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S)
    {coeff : (LanglandsStatement.halfTwisted L : SSet.{u + 1}) ⟶ QCoh (point k)}
    (hcoeff : CoarseFunctor.IsVacuumCoefficient P θ coeff)
    {c : (LanglandsStatement.halfTwisted L : SSet.{u + 1}) ⟶ QCoh (localSystems X BG)}
    (hc : SSet.PreservesSmallColimits.{u} c) (hc' : HasLanglandsLaws η S coeff c)
    {e : StableHomotopy (isStableCategory_qcoh (localSystems X BG)) ⥤
      StableHomotopy (isStableCategory_halfTwisted L)}
    (adj : e ⊣ StableHomotopy.map (isStableCategory_halfTwisted L)
      (isStableCategory_qcoh (localSystems X BG)) c)
    (x : point k ⟶ schemeDeRham X)
    -- the Levi subgroup
    {μ : Module.Dual ℤ Λ} (hμ : P.IsDominant μ.toAddMonoidHom)
    (hμr : P.toBorelTorus.radicalCoroots μ.toAddMonoidHom = μ.toAddMonoidHom)
    {B : Type u} [CommRing B] [HopfAlgebra k B] [ConnectedSpace (PrimeSpectrum B)]
    (hB : IsReductive k B) {Pd' : Pinning k B (Module.Dual ℤ Λ)}
    (hdual' : (leviPinning hG P hμ).IsDual Pd') {BM : Prestack k}
    {ηM : classifyingPoints k B ⟶ BM.obj} (hηM : IsClassifyingStack k B ηM)
    {g : B} (hg : IsGroupLikeElem k g) (hgμ : Pd'.torus g = AddMonoidAlgebra.single μ 1)
    {L' : StackLine (bunStack X (hopfGroup k
      (H ⧸ fixedIdeal (innerAction P.torus) μ.toAddMonoidHom)))} (hL' : IsDetLine L')
    {S' : representationFamily X BM ⟶ (automorphicFamily k
      (H ⧸ fixedIdeal (innerAction P.torus) μ.toAddMonoidHom) X : SSet.{u + 1})}
    (hS' : IsSatakeMap (leviPinning hG P hμ).toBorelTorus Pd'.toBorelTorus ηM S')
    {coeff' : (LanglandsStatement.halfTwisted L' : SSet.{u + 1}) ⟶ QCoh (point k)}
    (hcoeff' : CoarseFunctor.IsVacuumCoefficient (leviPinning hG P hμ) θ coeff')
    {c' : (LanglandsStatement.halfTwisted L' : SSet.{u + 1}) ⟶ QCoh (localSystems X BM)}
    (hc₁ : SSet.PreservesSmallColimits.{u} c') (hc₂ : HasLanglandsLaws ηM S' coeff' c')
    {e' : StableHomotopy (isStableCategory_qcoh (localSystems X BM)) ⥤
      StableHomotopy (isStableCategory_halfTwisted L')}
    (adj' : e' ⊣ StableHomotopy.map (isStableCategory_halfTwisted L')
      (isStableCategory_qcoh (localSystems X BM)) c')
    {R₀ : StackLine (bunStack X (hopfGroup k
      (H ⧸ fixedIdeal (innerAction P.torus) μ.toAddMonoidHom)))}
    (ε : StackLine.Iso (L'.tensor (R₀.tensor R₀))
      (L.pullback (bunStackMap X (leviInclusion (innerAction P.torus) μ.toAddMonoidHom))))
    -- deep types
    {t : ℤ} (ht : Scheme.Modules.HasLineDegree X.hom θ t) {I F : Type u} [Finite I]
    {C₀ : CellDatum k H I Λ (Λ →+ ℤ)} [C₀.P.IsReduced] {b : C₀.P.Base} {n : b.support → ℕ}
    {V : ∀ i : b.support, C₀.FundamentalRep b i (n i)} [Field F] [Algebra k F] [IsCurveField k F]
    {C : TwoChartCover X.hom} {ψ : k ⊗[k] C.toTwoChartCurve.A →ₐ[k] F}
    (hψ : TwoChartCurve.IsFunctionField ψ) {δ : ℕ}
    (hδ : (δ : ℤ) = degree (poleDivisor (k := k) (ψ (C.toTwoChartCurve.coord k))))
    (R : RootDecomposition P.torus C₀.P) (hC₀ : C₀.torus = P.torus) {j₀ : b.support}
    (hj₀ : μ (C₀.P.root j₀) < 0) (hj₀' : ∀ j : b.support, j ≠ j₀ → μ (C₀.P.root j) = 0)
    (hb : leviBorelTorus hG (R.toBorelTorus P.isMaximalTorus b) μ.toAddMonoidHom =
      leviBorelTorus hG P.toBorelTorus μ.toAddMonoidHom)
    (β : CellDatum.DeepTypes V (t • ∑ᶠ β ∈ P.toBorelTorus.positiveCoroots, (β : Λ →+ ℤ))
      μ.toAddMonoidHom j₀) :
    ∀ᶠ n in atTop, ∀ {U : FDComod.{u, u} k Hd} [Simple U],
      Pd.toBorelTorus.IsHighestWeight U (n • μ) → ∀ {o : sheafColours BG},
      IsRepresentationClass η (degreeZero U) (toSkeleton o) →
      ∃ (D : sheafColours (localSystems X BM)) (W : HoHalfTwisted L' ⥤ HoHalfTwisted L') (s : ℤ)
        (d : ∀ {T : HoHalfTwisted L}, (e.obj ((ofSheafColours _).obj
            ((colourPullback (evaluationAt x BG)).obj o)) ⟶ T) →
          (e'.obj ((ofSheafColours _).obj D) ⟶ (StableHomotopy.map (isStableCategory_halfTwisted L)
            (isStableCategory_halfTwisted L') (halfTwistedAlong _ ε) ⋙ shiftFunctor _ s).obj T)),
        IsUnit (toSkeleton D) ∧ W.IsEquivalence ∧
        Nonempty (tensorLeft D ⋙ ofSheafColours _ ⋙ e' ≅ (ofSheafColours _ ⋙ e') ⋙ W) ∧
        IsDualPair (vanishingHalfTwisted L (β.below C δ (genus k F) n)) (StableHomotopy.map
          (isStableCategory_halfTwisted L) (isStableCategory_halfTwisted L')
            (halfTwistedAlong _ ε) ⋙ shiftFunctor _ s) d ∧
        IsCarriedOver (ofBorelDegree (leviPinning hG P hμ).toBorelTorus {startDegree P t - n • μ})
          (e'.obj ((ofSheafColours _).obj D)) := by
  classical
  have hM := isReductive_levi hG P.toBorelTorus μ.toAddMonoidHom
  have : Algebra.FiniteType k (H ⧸ fixedIdeal (innerAction P.torus) μ.toAddMonoidHom) :=
    .of_surjective (Ideal.Quotient.mkₐ k _) (Ideal.Quotient.mkₐ_surjective k _)
  let _ (R : Type u) [CommRing R] [Algebra k R] :
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R)) :=
    (DerivedCategory.nonempty_hasDerivedCategory _).some
  -- the values of colours
  obtain ⟨hl₁, hg₁⟩ := leftFibrations_chains (X := X) hG
  obtain ⟨ξ, hξ⟩ := exists_isDetRatio.{u, u + 1} hG hL
  obtain ⟨a, ha⟩ := exists_isColourValue hS.1 (hg₁ L ξ hξ) hl₁
    (Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hG ξ hξ) 0
  obtain ⟨hl₂, hg₂⟩ := leftFibrations_chains (X := X) hM
  obtain ⟨ξ', hξ'⟩ := exists_isDetRatio.{u, u + 1} hM hL'
  obtain ⟨a', ha'⟩ := exists_isColourValue hS'.1 (hg₂ L' ξ' hξ') hl₂
    (Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hM ξ' hξ') 0
  obtain ⟨O', hO₁', hO'⟩ := exists_isUnit_forall_isSimpleOfWeightAt hB hηM hS' hg hgμ
  obtain ⟨ι, _, D, b', R', hD, hroot, -, -, hev, hlpos, -, -, hb', -⟩ :=
    P.toBorelTorus.exists_cellDatum hG
  let _ := Fintype.ofFinite ι
  obtain ⟨N, hN⟩ := exists_vacuum_satakeAtPoints_addEquiv hG hμ hμr hGd hdual hη hS hL ha D b' R' hD
    hroot hev hlpos hb' hθ hθω ht hcoeff hB hdual' hηM hS' hL' ha' O' hO' hcoeff' ε
  have : Unique (Labels.{u} 0) := inferInstanceAs (Unique (ULift.{u} (Fin 1)))
  obtain ⟨z, p, hz, hp⟩ := exists_withConstant_entryPoint (X := X) (ι := Labels.{u} 0) x
  obtain ⟨p, rfl⟩ : ∃ q, (fun _ => q) = p :=
    ⟨p ⟨0⟩, funext fun i => congrArg p (Subsingleton.elim _ _)⟩
  filter_upwards [eventually_ge_atTop N, β.eventually_nonempty_iso hψ hδ hj₀ hj₀' hG hC₀ hμ hb]
    with m hm hm' U _ hU o ho
  obtain ⟨O, hO, hO₁⟩ := exists_corepresentableBy_satakeAt hG hGd hη hS hc hc' adj ha hdual hD hev
    hU ho
  obtain ⟨ys, hys, s, φ, hφ⟩ := hN hm O (hO p) (β.isOpenPart_below C δ (genus k F) m) hm'
  obtain ⟨D', W, hD', hW, hW', ⟨h'⟩⟩ := exists_corepresentableBy_satakeAtPoints_of_isUnit hM hB hηM
    hS' hc₁ hc₂ adj' ha' O' hO₁' ys
  obtain ⟨h⟩ := hO₁ (hp _)
  rw [hz] at h
  obtain ⟨d, hd⟩ := exists_isDualPair_of_corepresentableBy h h' (P := StableHomotopy.map
    (isStableCategory_halfTwisted L) (isStableCategory_halfTwisted L') (halfTwistedAlong _ ε) ⋙
      shiftFunctor _ s) (NatIso.ofComponents (fun T => (φ T).toEquiv.toIso) fun f => by
        ext u
        exact hφ f u)
  refine ⟨D', W, s, d, hD', hW, hW', hd, fun T hT f => h'.homEquiv.injective ?_⟩
  exact (hys T hT _).trans (hys T hT _).symm

end SatakeTheory.MainEquivalence

end
