import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.FibreProductCover
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.StackInvariance
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.PoleModel
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.TorsorRetract

/-!
# Local systems are the quotient of a scheme

Local systems for a connected reductive group on a smooth projective curve are affine over the
bundles that one twist frames, and these are the quotient of a smooth quasi-affine scheme by a
general linear group.  So local systems are the quotient, by a general linear group, of a derived
scheme with finitely many affine charts.

## Main results

* `SatakeTheory.MainEquivalence.exists_torsor_cover`: stacks that are affine over a quotient.
* `SatakeTheory.MainEquivalence.exists_torsor_cover_localSystems`: local systems.
-/

universe u

open CategoryTheory CategoryTheory.Limits Opposite Simplicial AlgebraicGeometry SSet InfinityCat
open ClassicalLanglands ClassicalLanglands.BunG LanglandsStatement
open DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.PoleChart
open Module.GeneralLinearBasis (CoordRing)

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] {T P : Prestack k}

/-- **Finite affine open covers pull back along affine maps.** -/
theorem hasFiniteAffineOpenCover_of_isAffineMorphism (f : T ⟶ P)
    (hf : IsAffineMorphism (Hom.points f))
    (h : HasFiniteAffineOpenCover (animatedAlgebras.piZero k) P.proj) :
    HasFiniteAffineOpenCover (animatedAlgebras.piZero k) T.proj := by
  have := animatedAlgebras.quasicategory k
  have : Quasicategory P.points := quasicategory_of_leftFibrations P.property
  obtain ⟨n, S, hS, hcov⟩ := h
  refine ⟨n, fun i => (Hom.points f).app _ ⁻¹' S i, fun i =>
    ⟨isZariskiOpen_preimage_map f (hS i).1, ?_⟩, fun x hx => hcov _ (isField_pointRing_map f x hx)⟩
  obtain ⟨s, hs⟩ := (hS i).2
  obtain ⟨v, hv⟩ := hf.exists_isStronglyInitial_pullback
    (InfinityCat.leftFibrations_fullSubcomplex_ι _ fun _ _ e => (hS i).1.mem_of_edge e) hs
  obtain ⟨f', -, sq⟩ := exists_isPullback_fullSubcomplex_preimage (Hom.points f) (S i)
  exact ⟨_, (isStronglyInitial_app_iff_of_isIso (sq.flip.isoPullback).inv v).2 hv⟩

end DerivedGeometry.Prestack

namespace SatakeTheory.MainEquivalence

open CoarseFunctor

section

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {P W Z : Prestack k} {q : P ⟶ W}

/-- **A stack that is affine over the quotient of a scheme** is the quotient of a scheme, too. -/
theorem exists_torsor_cover (hq : IsQuotientStack k H q)
    (hP : HasFiniteAffineOpenCover (animatedAlgebras.piZero k) P.proj) (f : Z ⟶ W)
    (hf : IsAffineMorphism (Hom.points f)) :
    ∃ (B : Prestack k) (η : classifyingPoints k H ⟶ B.obj) (v : Z ⟶ B),
      IsClassifyingStack k H η ∧
        HasFiniteAffineOpenCover (animatedAlgebras.piZero k) (torsor η v).proj := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨-, B, η, φ, e, hη, he, -⟩ := hq
  have := pointSlice.quasicategory_base W
  have := pointSlice.quasicategory_base P
  have := pointSlice.quasicategory_base B
  let t := η.left.app _ (trivialTorsor k H)
  let F : Prestack k := ⟨basePointFibre φ t, UnitLocusQuotient.leftFibrations_fibre φ t⟩
  have := pointSlice.quasicategory_base F
  obtain ⟨g, hg⟩ := exists_inverse_of_isEquivalence (ObjectProperty.homMk e : P ⟶ F) he
  let v : Z ⟶ B := f ≫ ObjectProperty.homMk φ
  let σ := altSlice.forget (SSet.const t : Δ[0] ⟶ B.points)
  have hσ : leftFibrations σ := altSlice.leftFibrations_forget _
  have sq := isPullback_fibreProduct φ.left σ
  have hp := pointSlice.leftFibrations_points B t
  have sq' : IsPullback (Hom.points (torsor.proj η v)) (Hom.points (strictPullback.snd v _ hp))
    (Hom.points f ≫ φ.left) σ := strictPullback.isPullback_points v _ hp
  let m : (torsor η v).points ⟶ F.points :=
    sq.lift (Hom.points (torsor.proj η v) ≫ Hom.points f) _ ((Category.assoc _ _ _).trans sq'.w)
  have hm₁ : m ≫ _ = Hom.points (torsor.proj η v) ≫ Hom.points f := sq.lift_fst _ _ _
  have hm₂ : m ≫ _ = Hom.points (strictPullback.snd v _ hp) := sq.lift_snd _ _ _
  have hm : IsAffineMorphism m := hf.of_isPullback
    (IsPullback.of_bot ((congrArg (IsPullback _ · _ _) hm₂).mpr sq') hm₁.symm sq)
    (MorphismProperty.of_isPullback (P := leftHornInclusions.{u + 1}.rlp) sq.flip hσ)
  have hw : m ≫ F.proj = (torsor η v).proj :=
    (congrArg (m ≫ ·) (Category.assoc _ _ W.obj.hom).symm).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ W.obj.hom) hm₁).trans ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (Hom.points_proj f)).trans (Hom.points_proj _)))))
  exact ⟨B, η, v, hη, hasFiniteAffineOpenCover_of_isAffineMorphism
    (ObjectProperty.homMk (Over.homMk m hw) ≫ g)
    (hm.comp (isAffineMorphism_of_isEquivalence hg)) hP⟩

end

attribute [local instance] DivisionRing.toRatAlgebra

section

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {P : PoleChart X} {Z : Prestack k} {ι : Type (u + 1)}
  {u : ι → (P.bundleStack Z).points _⦋0⦌}

/-- **Local systems are affine over one chart of bundles.** -/
theorem isAffineMorphism_localSystems_openBundles (h : P.MeetsLocalSystems Z u)
    (hG : InfinityCat.IsEquivalence (P.toZeroLocus Z).left)
    (hd : IsDerivedStack Z.obj) (x : DiscretePoint (P.openBundles Z u).proj)
    (hcov : ∀ y : (P.openBundles Z u).points _⦋0⦌,
      ∃ (y' : (P.openBundles Z u).points _⦋0⦌) (c : SSet.Edge y y'),
        (P.openBundles Z u).proj.app _ c.edge ∈ etaleCoverings k ∧
          Nonempty (SSet.Edge x.pt y'))
    (qV : DiscretePoint (chartBaseChange (P.wholePoint x) P.forgetPolarHom).hom)
    (hqV : IsStronglyInitial qV.pt)
    (eV : SSet.Edge (DiscretePoint.identity (P.wholePoint x)).pt
      ((pullback.fst (chartMap (P.bundleStack Z) (P.wholePoint x).pt)
        (Hom.points (pathReplacement.proj P.forgetPolarHom))).app _ qV.pt))
    (heV : (DiscretePoint.hom (x := DiscretePoint.identity (P.wholePoint x))
      (y := qV.map (pullback.fst (chartMap (P.bundleStack Z) (P.wholePoint x).pt)
        (Hom.points (pathReplacement.proj P.forgetPolarHom))) rfl) eV).hom.toRingHom.Smooth)
    (qU : DiscretePoint (chartBaseChange (P.wholePoint x) P.poleBundleHom).hom)
    (hqU : IsStronglyInitial qU.pt)
    (eU : SSet.Edge (DiscretePoint.identity (P.wholePoint x)).pt
      ((pullback.fst (chartMap (P.bundleStack Z) (P.wholePoint x).pt)
        (Hom.points (pathReplacement.proj P.poleBundleHom))).app _ qU.pt))
    (heU : (DiscretePoint.hom (x := DiscretePoint.identity (P.wholePoint x))
      (y := qU.map (pullback.fst (chartMap (P.bundleStack Z) (P.wholePoint x).pt)
        (Hom.points (pathReplacement.proj P.poleBundleHom))) rfl) eU).hom.toRingHom.Smooth) :
    IsAffineMorphism (Hom.points
      (toOpenPole h ≫ P.openPolarPart Z u ≫ P.openForget Z u)) := by
  have := pointSlice.quasicategory_base (P.openBundles Z u)
  have := pointSlice.quasicategory_base (P.openPole Z u)
  obtain ⟨hdW, hdU, hdV⟩ := P.isDerivedStack_openParts u hd
  obtain ⟨q, hq, e, he⟩ := exists_isStronglyInitial_chartBaseChange_coveredPart
    P.forgetPolarHom u x qV hqV eV heV
  obtain ⟨q', hq', e', he'⟩ := exists_isStronglyInitial_chartBaseChange_coveredPart
    P.poleBundleHom u x qU hqU eU heU
  have hpole : IsAffineMorphism (Hom.points (P.openPolarPart Z u ≫ P.openForget Z u)) := by
    rw [P.openPolarPart_openForget]
    exact fun z => ((isAffineMorphismWith_of_chart _ hdU hdW x q' hq' e' he' hcov).exists_initial
      z).imp fun _ hz => hz.1
  exact (isAffineMorphism_toOpenPole h hG (fun z => ((isAffineMorphismWith_of_chart
    (P.openForget Z u) hdV hdW x q hq e he hcov).exists_initial z).imp fun _ hz => hz.1)
    hpole).comp hpole

end

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.Smooth k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- **Local systems are the quotient of a scheme** with finitely many affine charts by a general
linear group. -/
theorem exists_torsor_cover_localSystems [ConnectedSpace (PrimeSpectrum H)]
    (hG : HopfAlgebra.IsReductive k (A := H))
    {BG : DerivedGeometry.Prestack k} {η : classifyingPoints k H ⟶ BG.obj}
    (hη : IsClassifyingStack k H η) :
    ∃ (a : ℕ) (B : Prestack k) (η₀ : classifyingPoints k (CoordRing k a) ⟶ B.obj)
      (v : localSystems X BG ⟶ B), IsClassifyingStack k (CoordRing k a) η₀ ∧
        HasFiniteAffineOpenCover (animatedAlgebras.piZero k) (torsor η₀ v).proj := by
  obtain ⟨hd, hl, ψ, hψ⟩ := exists_classifyingData hη
  obtain ⟨C, h₀, h₁, μ, hμ, n, c, σ, hc, hσ, hdet, htop, m, a, hfr⟩ :=
    exists_coordinateCover_frames (X := X) hG
  obtain ⟨Q⟩ := exists_frameScheme (C := C.toTwoChartCurve) (m := m) (a := a) hσ hc hμ htop
  obtain ⟨M₀⟩ := nonempty_model (Q.family Q.unionPoint)
  have hsm := Q.smooth_unionAlgebra hc hμ
  have hM := Q.isSchematicAt_unionPoint hc M₀
  obtain ⟨K, h, dvd, hP, hs, f, hfam, hf, hmeet⟩ := exists_presentation_at_family ψ hψ h₀ h₁ M₀
    fun A hA => Q.nonempty_hom_unionPoint M₀ hfr A hA
  have := hsm
  obtain ⟨x₀, hpt, hR, hx, -, -, -, hcov⟩ := PoleChart.exists_chart_openBundles K h dvd M₀ hM
    hd hl (fun j => injectiveOnShift_classifyingStack hη (Int.natCast_nonneg j)) f hf
  have : Algebra.Smooth k x₀.R := by rw [hR]; exact hsm
  let P : PoleChart X := ⟨C.toTwoChartCurve, K, h, dvd, C.ι₀, C.ι₁, C.isPullback_ι.w⟩
  have hP' : P.IsAdapted := hP
  have := hP'.finite_quotient
  let c₀ : ChartFamily H C.toTwoChartCurve := ⟨Q.unionAlgebra, Q.family Q.unionPoint⟩
  have : Algebra.Smooth k c₀.base := hsm
  obtain ⟨b, α, hα, huniv⟩ := PoleChart.exists_universal_poleConnection (P := P) (a := c₀)
    (FDComod.coact_basis (HopfAlgebra.adjointComodule k H) (adjointBasis k H))
    (FDComod.isComatrix_coeff (HopfAlgebra.adjointComodule k H)
      (adjointBasis k H)).transpose_antipode hs
  have hinj := P.injectiveOnShift_chartBaseChange_poleBundleHom hψ hl
    (fun j => injectiveOnShift_classifyingStack hη (Int.natCast_nonneg j)) hfam hf c₀
    (liftsDeformations_bundleChart M₀ hM f hf) hs
  obtain ⟨qV, hqV, eV, heV⟩ := P.exists_polarBaseChange ψ hl
    (fun j => injectiveOnShift_classifyingStack hη (Int.natCast_nonneg j)) hψ hfam hf c₀ x₀ hpt hR
  obtain ⟨qU, hqU, eU, heU⟩ := P.exists_poleBaseChange ψ hl hψ hfam hf c₀ x₀ hpt hR b α huniv hα
    hinj
  -- the quotient
  have : Algebra.Smooth k (CoordRing k a) :=
    have := (Module.GeneralLinearBasis.isStandardSmoothOfRelativeDimension k a).isStandardSmooth
    inferInstance
  let A₀ : CommAlgCat.{u} k := CommAlgCat.of k Q.A
  obtain ⟨W, η', hη'⟩ := exists_isUniversalMapTo_isDerivedStack
    (ClassicalPrestack.quotient Q.action).animatedPoints
  obtain ⟨B, η₀, hη₀⟩ :=
    exists_isUniversalMapTo_isDerivedStack (classifyingPoints k (CoordRing k a))
  obtain ⟨W₁, φ, -, η₁, hφ, -, hη₁, hfac, -⟩ := exists_quotientModel η₀ η' hη₀.2.1 hη'
  obtain ⟨g, hg⟩ := Q.exists_isEquivalence_quotient_openBundles (P := P) f hf hc hμ hd x₀ hpt hx
    hcov (W := ⟨W₁, hη₁.1⟩) hη₁
  obtain ⟨g', hg'⟩ := exists_inverse_of_isEquivalence g hg
  obtain ⟨X', hsep, -, hqa, eX, heX, -⟩ := exists_scheme_unitLocus A₀ Q.f (Q.smooth_away hc hμ)
  have : IsSeparated X'.hom := hsep
  have : CompactSpace X'.left := hqa.1
  obtain ⟨S, ηS, q, hηS, hcl, hq⟩ := exists_isQuotientStack_schemeStack (BG := ⟨B, hη₀.1⟩)
    (W := ⟨W₁, hη₁.1⟩) (unitLocusPointsIso (F := Q.action.space) (A₀ := A₀) Q.f
      (fun _ => Equiv.refl _) (fun _ _ => rfl) eX heX) hη₀ hη₁ φ hφ hfac
  have := pointSlice.quasicategory_base (P.openBundles BG (Q.unionBundle f))
  have := pointSlice.quasicategory_base ⟨W₁, hη₁.1⟩
  have haff := isAffineMorphism_localSystems_openBundles hmeet
    (PoleChart.isEquivalence_toZeroLocus hη hP) hd x₀ hcov qV hqV eV heV qU hqU eU heU
  exact ⟨a, exists_torsor_cover hq (isQuasiCompactScheme_of_schemeOnClassicalPoints hηS hcl).2
    (_ ≫ g') (haff.comp (isAffineMorphism_of_isEquivalence hg'))⟩

end SatakeTheory.MainEquivalence
