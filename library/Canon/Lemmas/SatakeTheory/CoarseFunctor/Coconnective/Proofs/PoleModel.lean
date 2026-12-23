import Canon.Lemmas.DerivedGeometry.PerfectStacks.Proofs.QuotientProjection
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.EvaluationFibresAffine
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.LocalSystemsPerfectReductive

/-!
# Local systems over bundles with a connection with poles

Local systems for a connected reductive group are affine over the bundles with a connection with
poles along a fixed divisor, met by the framed families of one twist.  These bundles form a smooth
perfect Artin stack with an affine scheme as atlas, and the local systems are the zeros of their
polar part.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, Section 10.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.toOpenPole`: the connection with poles of a local system.
* `SatakeTheory.CoarseFunctor.exists_poleModel`: the bundles with a connection with poles.
* `SatakeTheory.CoarseFunctor.exists_zeroLocus_localSystems`: local systems as zeros of a section.
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial AlgebraicGeometry InfinityCat
open ClassicalLanglands.BunG LanglandsStatement
open DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.PoleChart

noncomputable section

namespace SatakeTheory.CoarseFunctor

attribute [local instance] DivisionRing.toRatAlgebra

section

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {P : PoleChart X} {Z : Prestack k} {ι : Type (u + 1)}
  {u : ι → (P.bundleStack Z).points _⦋0⦌}

/-- The connection with poles of a local system. -/
abbrev toOpenPole (h : P.MeetsLocalSystems Z u) : localSystems X Z ⟶ P.openPole Z u :=
  ObjectProperty.homMk (openRestrictPole h)

omit [CharZero k] in
/-- The bundle of the connection with poles is the bundle. -/
theorem toOpenPole_comp (h : P.MeetsLocalSystems Z u) :
    toOpenPole h ≫ P.openPolarPart Z u ≫ P.openForget Z u =
      openToZeroLocus h ≫ fibreProduct.fst _ _ := by
  refine ObjectProperty.hom_ext _ ?_
  have e₁ : openRestrictPole h ≫ (P.openPolarPart Z u).hom ≫ (P.openForget Z u).hom =
      openRestrictBundle h := by
    rw [← Category.assoc, ← openRestrict_comm h, Category.assoc]
    exact (congrArg (_ ≫ ·) (congrArg (·.hom) (P.openZero_openForget Z u))).trans
      (Category.comp_id _)
  exact e₁.trans (Over.OverMorphism.ext
    (pathFibreProduct.lift_projections _ _ (openRestrict_comm h)).1.symm)

/-- **Local systems are affine over bundles with a connection with poles.** -/
theorem isAffineMorphism_toOpenPole (h : P.MeetsLocalSystems Z u)
    (hG : InfinityCat.IsEquivalence (P.toZeroLocus Z).left)
    (hpolar : IsAffineMorphism (Hom.points (P.openForget Z u)))
    (hpole : IsAffineMorphism (Hom.points (P.openPolarPart Z u ≫ P.openForget Z u))) :
    IsAffineMorphism (Hom.points (toOpenPole h)) := by
  have := animatedAlgebras.quasicategory k
  have := pointSlice.quasicategory_base (P.openBundles Z u)
  have := pointSlice.quasicategory_base (P.openPole Z u)
  have := pointSlice.quasicategory_base
    (fibreProduct (P.openZero Z u) (P.openPolarPart Z u))
  have sq := isPullback_points_toPathReplacement (P.openZero Z u) (P.openPolarPart Z u)
  have haff : IsAffineMorphism (Hom.points (fibreProduct.fst (P.openZero Z u)
      (P.openPolarPart Z u))) :=
    (isAffineMorphism_pathReplacement_proj _ _ hpolar hpole).of_isPullback_over
      (pathReplacement.leftFibrations_points _) (P.openPolar Z u).property
      (show SSet.leftFibrations (Hom.points (P.openZero Z u) ≫ (P.openPolar Z u).proj) by
        rw [Hom.points_proj]
        exact (P.openBundles Z u).property) sq
  have hc := (isAffineMorphism_of_isEquivalence (isEquivalence_openToZeroLocus h hG)).comp haff
  refine (isAffineMorphism_pathReplacement_iff _).1 (isAffineMorphism_dgPointsMap _
    (pathReplacement.leftFibrations_points _) (isEquivalence_toAnimated k)
    (isAffineMorphism_pathReplacement_proj (toOpenPole h) _ hpole ?_))
  rw [toOpenPole_comp]
  exact hc

/-- A stack with an affine map to a perfect Artin stack is perfect when it is an Artin stack. -/
theorem isPerfectArtinStack_of_isAffineMorphism {V W : Prestack k} (f : V ⟶ W)
    (hf : IsAffineMorphism (Hom.points f)) (hV : IsArtinStack V) (hW : IsPerfectArtinStack W) :
    IsPerfectArtinStack V :=
  ⟨hV, qcoh_perfect_of_isAffineMorphism_pathReplacement f
    ((isAffineMorphism_pathReplacement_iff f).2 hf) hW⟩

/-- **Bundles with a connection with poles over one chart** of a perfect stack of bundles. -/
theorem openPole_of_baseChanges (hB : IsPerfectArtinStack (P.openBundles Z u))
    (hd : IsDerivedStack Z.obj) (x : DiscretePoint (P.openBundles Z u).proj)
    [Algebra.Smooth k x.R] (hx : IsSmoothPoint (P.openBundles Z u) x.pt)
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
    (IsPerfectArtinStack (P.openPole Z u) ∧ IsSmoothStack (P.openPole Z u)) ∧
      (IsPerfectArtinStack (P.openPolar Z u) ∧ IsSmoothStack (P.openPolar Z u)) ∧
      IsAffineMorphism (Hom.points (P.openForget Z u)) ∧
      IsAffineMorphism (Hom.points (P.openPolarPart Z u ≫ P.openForget Z u)) ∧
      ∃ y : DiscretePoint (P.openPole Z u).proj, Algebra.Smooth k y.R ∧
        IsSmoothAtlas (P.openPole Z u) (fun _ : PUnit.{u + 2} => y.pt) ∧
        ∀ z : (P.openPole Z u).points _⦋0⦌,
          ∃ (z' : (P.openPole Z u).points _⦋0⦌) (c : SSet.Edge z z'),
            (P.openPole Z u).proj.app _ c.edge ∈ etaleCoverings k ∧
              Nonempty (SSet.Edge y.pt z') := by
  obtain ⟨hdW, hdU, hdV⟩ := P.isDerivedStack_openParts u hd
  obtain ⟨q, hq, e, he⟩ := exists_isStronglyInitial_chartBaseChange_coveredPart
    P.forgetPolarHom u x qV hqV eV heV
  have hpolar : IsAffineMorphism (Hom.points (P.openForget Z u)) := fun z =>
    ((isAffineMorphismWith_of_chart _ hdV hdW x q hq e he hcov).exists_initial z).imp
      fun _ hz => hz.1
  obtain ⟨q', hq', e', he'⟩ := exists_isStronglyInitial_chartBaseChange_coveredPart
    P.poleBundleHom u x qU hqU eU heU
  have hpole : IsAffineMorphism (Hom.points (P.openPolarPart Z u ≫ P.openForget Z u)) := by
    rw [P.openPolarPart_openForget]
    exact fun z => ((isAffineMorphismWith_of_chart _ hdU hdW x q' hq' e' he' hcov).exists_initial
      z).imp fun _ hz => hz.1
  obtain ⟨hA, hS, y, hy, hat, hc, -⟩ := P.isArtinStack_openPole hd x hcov hx qU hqU eU heU
  obtain ⟨hA', hS', -⟩ := P.isArtinStack_openPolar hd x hcov hx qV hqV eV heV
  exact ⟨⟨isPerfectArtinStack_of_isAffineMorphism _ hpole hA hB, hS⟩,
    ⟨isPerfectArtinStack_of_isAffineMorphism _ hpolar hA' hB, hS'⟩, hpolar, hpole, y, hy, hat, hc⟩

end

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.Smooth k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- **Bundles with a connection with poles** that meet local systems form a smooth perfect stack,
affine over the bundles, as do the polar parts. -/
theorem exists_poleModel [ConnectedSpace (PrimeSpectrum H)]
    (hG : HopfAlgebra.IsReductive k (A := H))
    {BG : DerivedGeometry.Prestack k} {η : classifyingPoints k H ⟶ BG.obj}
    (hη : IsClassifyingStack k H η) :
    ∃ (P : PoleChart X) (_ : P.IsAdapted) (ι : Type (u + 1))
      (u : ι → (P.bundleStack BG).points _⦋0⦌) (_ : P.MeetsLocalSystems BG u),
      (IsPerfectArtinStack (P.openBundles BG u) ∧ IsSmoothStack (P.openBundles BG u)) ∧
        (IsPerfectArtinStack (P.openPole BG u) ∧ IsSmoothStack (P.openPole BG u)) ∧
        (IsPerfectArtinStack (P.openPolar BG u) ∧ IsSmoothStack (P.openPolar BG u)) ∧
        IsAffineMorphism (Hom.points (P.openForget BG u)) ∧
        IsAffineMorphism (Hom.points (P.openPolarPart BG u ≫ P.openForget BG u)) ∧
        ∃ y : DiscretePoint (P.openPole BG u).proj, Algebra.Smooth k y.R ∧
          IsSmoothAtlas (P.openPole BG u) (fun _ : PUnit.{u + 2} => y.pt) ∧
          ∀ z : (P.openPole BG u).points _⦋0⦌,
            ∃ (z' : (P.openPole BG u).points _⦋0⦌) (c : SSet.Edge z z'),
              (P.openPole BG u).proj.app _ c.edge ∈ etaleCoverings k ∧
                Nonempty (SSet.Edge y.pt z') := by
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
  obtain ⟨x₀, hpt, hR, hx, -, hS, -, hcov⟩ := PoleChart.exists_chart_openBundles K h dvd M₀ hM
    hd hl (fun j => injectiveOnShift_classifyingStack hη (Int.natCast_nonneg j)) f hf
  have : Algebra.Smooth k x₀.R := by rw [hR]; exact hsm
  obtain ⟨W, η', hη'⟩ := exists_isUniversalMapTo_isDerivedStack
    (ClassicalPrestack.quotient Q.action).animatedPoints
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
  obtain ⟨g, hg⟩ := Q.exists_isEquivalence_quotient_openBundles (P := P) f hf hc hμ hd x₀ hpt hx
    hcov (W := ⟨W, hη'.1⟩) hη'
  have hB := isPerfectArtinStack_of_equivalence g hg (Q.isPerfectArtinStack_quotient hc hμ hη')
  exact ⟨P, hP', _, _, hmeet, ⟨hB, hS⟩,
    openPole_of_baseChanges hB hd x₀ hx hcov qV hqV eV heV qU hqU eU heU⟩

/-- **Local systems are the zeros of a section** of an affine map between smooth perfect Artin
stacks: the bundles with a connection with poles whose polar part is zero. -/
theorem exists_zeroLocus_localSystems [ConnectedSpace (PrimeSpectrum H)]
    (hG : HopfAlgebra.IsReductive k (A := H)) {BG : DerivedGeometry.Prestack k}
    {η : classifyingPoints k H ⟶ BG.obj} (hη : IsClassifyingStack k H η) :
    ∃ (Z U V : DerivedGeometry.Prestack k) (f : V ⟶ Z) (z : Z ⟶ V) (s : U ⟶ V),
      (∀ W : DerivedGeometry.Prestack k, W = Z ∨ W = U ∨ W = V →
        IsPerfectArtinStack W ∧ IsSmoothStack W) ∧
      z ≫ f = 𝟙 Z ∧ IsAffineMorphism (Hom.points f) ∧ IsAffineMorphism (Hom.points (s ≫ f)) ∧
      ∃ e : localSystems X BG ⟶ fibreProduct z s,
        InfinityCat.IsEquivalence (Hom.points e) := by
  obtain ⟨P, hP, _, u, h, hB, hU, hV, hpolar, hpole, -⟩ := exists_poleModel (X := X) hG hη
  refine ⟨P.openBundles BG u, P.openPole BG u, P.openPolar BG u, P.openForget BG u,
    P.openZero BG u, P.openPolarPart BG u, ?_, P.openZero_openForget BG u, hpolar, hpole,
    openToZeroLocus h, isEquivalence_openToZeroLocus h (PoleChart.isEquivalence_toZeroLocus hη hP)⟩
  rintro _ (rfl | rfl | rfl)
  exacts [hB, hU, hV]

end SatakeTheory.CoarseFunctor

end
