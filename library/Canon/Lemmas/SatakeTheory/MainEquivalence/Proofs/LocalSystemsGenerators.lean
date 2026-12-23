import Canon.Lemmas.SatakeTheory.MainEquivalence.Proofs.QuotientGenerators
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Proofs.ClassicalTruncation

/-!
# Smooth generators of the stack of local systems

The stack of a scheme has finitely many affine opens as smooth generators.  Local systems for a
connected reductive group are affine over a quotient of a quasi-affine scheme by a general linear
group, so they have smooth generators too.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, Section 10.

## Main results

* `SatakeTheory.hasSmoothGenerators_schemeStack`: schemes.
* `SatakeTheory.hasSmoothGenerators_quotient_unitLocus`: quotients of quasi-affine schemes.
* `SatakeTheory.hasSmoothGenerators_localSystems`: local systems.
-/

universe u

open CategoryTheory CategoryTheory.Limits Opposite Simplicial AlgebraicGeometry SSet InfinityCat
open ClassicalLanglands ClassicalLanglands.BunG LanglandsStatement
open DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.PoleChart
open Module.GeneralLinearBasis (CoordRing)
open SatakeTheory.CoarseFunctor (toOpenPole isAffineMorphism_toOpenPole)

noncomputable section

namespace SatakeTheory

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)}

/-- **The stack of a scheme has smooth generators**, finitely many affine opens. -/
theorem hasSmoothGenerators_schemeStack {U : Prestack k} {W : Over (Spec (CommRingCat.of k))}
    [IsSeparated W.hom] [CompactSpace W.left] {η : (schemeOrdinaryPoints k).obj W ⟶ U.obj}
    (hη : IsUniversalMapTo IsDerivedStack η)
    (hcl : InfinityCat.IsEquivalence (schemeOnClassicalPoints η)) : HasSmoothGenerators hm U := by
  obtain ⟨n, R, j, -, ho, hcov⟩ := exists_affineOpens hη hcl
  have hdiag := hasAffineDiagonal_of_schemeOnClassicalPoints hη hcl
  obtain ⟨y, hy⟩ : ∃ y : Fin n → U.points _⦋0⦌, ∀ i, y i = η.left.app (op ⦋0⦌) (nerveEquiv.symm
    (((Scheme.schemePoints (CommRingCat.of k)).obj W).elementsMk (R i) (j i))) := ⟨_, fun _ => rfl⟩
  simp only [← hy] at ho hcov
  have hs := fun i => isSmoothPoint_of_isAffineOpenPoint (isEquivalence_toAnimated k) hdiag (ho i)
  choose P hP hyP hinit using ho
  have hmem := fun i => (vertex_mem_fullSubcomplex_iff _).1 (hyP i)
  have hg := (isGenerating_openMap (hm := hm) hP hdiag (fun i => ⟨_, hinit i⟩) fun x hx =>
    (hcov x hx).imp fun i ⟨e⟩ => (hP i).mem_of_edge e (hmem i)).toBase hinit
  exact ⟨n, y, hs, hg⟩

/-- **The quotient of a smooth unit locus has smooth generators.** -/
theorem hasSmoothGenerators_quotient_unitLocus {H : Type u} [CommRing H] [HopfAlgebra k H]
    [Algebra.Smooth k H] {A : ActedFunctor (affineGroupFunctor k H)}
    (A₀ : CommAlgCat.{u} k) {ι : Type*} [Finite ι]
    (f : ι → A₀) (hf : ∀ i, Algebra.Smooth k (Localization.Away (f i)))
    (e : ∀ R : CommAlgCat.{u} k,
      A.space.obj R ≃ {x : A₀ ⟶ R // Ideal.span (Set.range fun i => x.hom (f i)) = ⊤})
    (he : ∀ {R S : CommAlgCat.{u} k} (g : R ⟶ S) (x : A.space.obj R),
      (e S (A.space.map g x)).1 = (e R x).1 ≫ g)
    {W : DerivedGeometry.Prestack k} {η' : (ClassicalPrestack.quotient A).animatedPoints ⟶ W.obj}
    (hη' : IsUniversalMapTo IsDerivedStack η') : HasSmoothGenerators hm W := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨X, hsep, hsm, hqa, eX, heX, -⟩ := exists_scheme_unitLocus A₀ f hf
  let α := unitLocusPointsIso f e he eX heX
  obtain ⟨B, η, hη⟩ := exists_isUniversalMapTo_isDerivedStack (classifyingPoints k H)
  obtain ⟨W₁, φ, e', η'', hφ, he', hη'', hfac, -⟩ := exists_quotientModel η η' hη.2.1 hη'
  obtain ⟨P, ηP, q, hηP, hcl, hq⟩ := exists_isQuotientStack_schemeStack (BG := ⟨B, hη.1⟩)
    (W := ⟨W₁, hη''.1⟩) α hη hη'' φ hφ hfac
  obtain ⟨-, g, hg, h₁, h₂⟩ := he'
  have : Quasicategory W.obj.left := quasicategory_of_leftFibrations W.property
  have : Quasicategory W₁.left := quasicategory_of_leftFibrations hη''.1
  exact ((hasSmoothGenerators_schemeStack hηP hcl).of_isQuotientStack hq).of_isEquivalence
    (ObjectProperty.homMk (Over.homMk g hg)) ⟨inferInstance, inferInstance, e'.left,
      h₂.areNaturallyEquivalent.symm, h₁.areNaturallyEquivalent.symm⟩

/-- Local systems have smooth generators if the bundles met by a family do. -/
theorem hasSmoothGenerators_of_openBundles {X : Over (Spec (CommRingCat.of k))}
    {P : PoleChart X} {Z : Prestack k} {ι : Type (u + 1)}
    {u : ι → (P.bundleStack Z).points _⦋0⦌} (h : P.MeetsLocalSystems Z u)
    (hG : InfinityCat.IsEquivalence (P.toZeroLocus Z).left)
    (hB : HasSmoothGenerators hm (P.openBundles Z u))
    (hpolar : IsAffineMorphism (Hom.points (P.openForget Z u)))
    (hpole : IsAffineMorphism (Hom.points (P.openPolarPart Z u ≫ P.openForget Z u))) :
    HasSmoothGenerators hm (localSystems X Z) :=
  have := pointSlice.quasicategory_base (P.openBundles Z u)
  hB.of_isAffineMorphism (toOpenPole h ≫ P.openPolarPart Z u ≫ P.openForget Z u)
    ((isAffineMorphism_toOpenPole h hG hpolar hpole).comp hpole)

/-- **Local systems for a connected reductive group have smooth generators.** -/
theorem hasSmoothGenerators_localSystems [IsAlgClosed k] {H : Type u} [CommRing H]
    [HopfAlgebra k H] [Algebra.Smooth k H] [ConnectedSpace (PrimeSpectrum H)]
    (hG : HopfAlgebra.IsReductive k (A := H)) {X : Over (Spec (CommRingCat.of k))}
    [IsSmoothProjectiveCurve X.hom] {BG : Prestack k} {η : classifyingPoints k H ⟶ BG.obj}
    (hη : IsClassifyingStack k H η) : HasSmoothGenerators hm (localSystems X BG) := by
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
  obtain ⟨hdW, hdU, hdV⟩ := P.isDerivedStack_openParts (Z := BG) _ hd
  obtain ⟨q, hq, e, he⟩ := exists_isStronglyInitial_chartBaseChange_coveredPart
    P.forgetPolarHom _ x₀ qV hqV eV heV
  have hpolar := isAffineMorphismWith_of_chart (P.openForget BG _) hdV hdW x₀ q hq e he hcov
  obtain ⟨q', hq', e', he'⟩ := exists_isStronglyInitial_chartBaseChange_coveredPart
    P.poleBundleHom _ x₀ qU hqU eU heU
  have : Algebra.Smooth k (CoordRing k a) :=
    have := (Module.GeneralLinearBasis.isStandardSmoothOfRelativeDimension k a).isStandardSmooth
    inferInstance
  have hW := hasSmoothGenerators_quotient_unitLocus (hm := hm) (CommAlgCat.of k Q.A) Q.f
    (Q.smooth_away hc hμ) (fun _ => Equiv.refl _) (fun _ _ => rfl) hη' (W := ⟨W, hη'.1⟩)
  exact hasSmoothGenerators_of_openBundles hmeet (PoleChart.isEquivalence_toZeroLocus hη hP)
    (hW.of_isEquivalence g hg) (fun z => (hpolar.exists_initial z).imp fun _ hz => hz.1) (by
      rw [P.openPolarPart_openForget]
      have := isAffineMorphismWith_of_chart _ hdU hdW x₀ q' hq' e' he' hcov
      exact fun z => (this.exists_initial z).imp fun _ hz => hz.1)

end SatakeTheory

end
