import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ConstructedRealisations
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.PushedAction
import Canon.Lemmas.MainEquivalence.HighestParts.LeviCharacters
import Canon.Lemmas.MainEquivalence.HighestParts.Proofs.InducedDegrees
import Canon.Lemmas.MainEquivalence.InducedRoots.ClosedSubgroups
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.LeviCrystals
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.LeviKernel
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.LeviKernelZero
import Canon.Lemmas.MainEquivalence.SatakeUniqueness.Proofs.GivenLines
import Canon.Lemmas.SatakeTheory.PinningPart2.CohomologyEquivalence
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.SatakeColours

/-!
# Satake functors of Levi subgroups

Let `M` be a Levi subgroup of a reductive group `G`, with the sum `2ρ_P` of the roots of the
unipotent part.  For every Satake functor of `G` there is one of `M` such that the kernel of an
irreducible representation of highest weight `μ`, with one label, is related as follows to that of
the representation of the dual group of `M` with the same highest weight.  On the chains of bundles
of `M` that lose the degree `μ (2ρ_P)` they agree up to the shift by this degree.  On those that
lose more the kernel of `G` vanishes.

See more: Gaitsgory and Raskin, *Proof of the geometric Langlands conjecture I*, Section 1.5.

## Main definition and result

* `MainEquivalence.IsLeviSatake`: Satake functors of `G` and of `M` that are related in this way.
* `MainEquivalence.exists_leviSatake`: their existence.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory HopfAlgebra DerivedGeometry
  InfinityCat LanglandsStatement LanglandsSpectral LanglandsTheory SSet SatakeTheory SatakeTheory.OneLabel
  SatakeTheory.MainEquivalence SatakeTheory.HeckeKernel SatakeTheory.Tori SatakeTheory.ModuleFibre
  LanglandsStatement.HeckeActionOperad
open ClassicalLanglands hiding schemePrestack
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack (sheafClass pullbackClass toPoint)
open SatakeTheory.Parabolic (fixedIdeal innerAction)

namespace MainEquivalence

attribute [local instance] CrystalPoint.smooth_of_fullSubcategory
  CrystalPoint.isSeparated_of_fullSubcategory

variable {k H H' Λ A A' : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [CommRing H']
  [HopfAlgebra k H'] [Algebra.FiniteType k H'] [ConnectedSpace (PrimeSpectrum H')]
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] [CommRing A] [HopfAlgebra k A]
  [CommRing A'] [HopfAlgebra k A'] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]

open Simplicial in
/-- **Satake functors of a group and of a Levi subgroup that belong together**: the kernels of
irreducible representations with the same highest weight `μ` agree on the chains of bundles of the
Levi subgroup that lose the degree `μ (2ρ_P)`, up to the shift by this degree, and that of the group
vanishes on those that lose more. -/
structure IsLeviSatake (P : Pinning k H Λ) (P' : Pinning k H' Λ) (l : Λ →+ ℤ) (π : H →ₐc[k] H')
    (Pd : Pinning k A (Module.Dual ℤ Λ)) (Pd' : Pinning k A' (Module.Dual ℤ Λ)) {BG BM : Prestack k}
    (η : classifyingPoints k A ⟶ BG.obj) (η' : classifyingPoints k A' ⟶ BM.obj)
    (θ : X.left.Modules) (S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1}))
    (S' : representationFamily X BM ⟶ (automorphicFamily k H' X : SSet.{u + 1})) : Prop where
  isZero {W : FDComod.{u, u} k H'} (_ : Module.finrank k W = 1)
    (_ : FDComod.weightSpace P'.torus W (P.twoRho - P'.twoRho) = ⊤)
    {hθ : Scheme.Modules.IsLocallyFreeOfRank 1 θ}
    {hπ : ∀ a ∈ fixedIdeal (innerAction P.torus) l, π a = 0}
    {L : StackLine (bunStack X (hopfGroup k H))} {L' : StackLine (bunStack X (hopfGroup k H'))}
    (i : StackLine.Iso (L'.tensor ((radicalLine _ hπ hθ).tensor (radicalLine _ hπ hθ)))
      (L.pullback (bunHopfMap X π)))
    {χ : RatioFamily.{u, u + 1} L} {χ' : RatioFamily.{u, u + 1} L'} {hχ : IsDetRatio χ}
    {hχ' : IsDetRatio χ'} (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
    (_ : leftFibrations (nerveMap (HeckeChain.toBase χ' hχ')))
    {V : FDComod.{u, u} k A} {μ : Module.Dual ℤ Λ} (_ : Simple V) (_ : Pd.IsHighestWeight V μ) {v}
    (_ : IsGivenByRepresentation X η 0 (PowerRepresentation.ofComodule V) v)
    {c : (sectionsInto (LocalHecke.halfTwistedObjects k H X)
      (ComposableArrows.mk₀ (heckeObject 0).points) : SSet.{u + 1}) _⦋0⦌}
    (_ : ((toFullFibre _ _).app _ c).1 = S.app _ v) {s : ℕ} (e : Fin 1 → Fin s) {d : ℤ}
    (_ : μ (P.twoRho - P'.twoRho) < d) :
    IsZero ((crystalPullback ((losesDegreeι L' e W d).comp (inducedFibre i _))).obj
      (hoObj ((chainSheaves hG e).app _ c)))
  pullbackClass_eq {W : FDComod.{u, u} k H'} (_ : Module.finrank k W = 1)
    (_ : FDComod.weightSpace P'.torus W (P.twoRho - P'.twoRho) = ⊤)
    {hθ : Scheme.Modules.IsLocallyFreeOfRank 1 θ}
    {hπ : ∀ a ∈ fixedIdeal (innerAction P.torus) l, π a = 0}
    {L : StackLine (bunStack X (hopfGroup k H))} {L' : StackLine (bunStack X (hopfGroup k H'))}
    (i : StackLine.Iso (L'.tensor ((radicalLine _ hπ hθ).tensor (radicalLine _ hπ hθ)))
      (L.pullback (bunHopfMap X π)))
    {χ : RatioFamily.{u, u + 1} L} {χ' : RatioFamily.{u, u + 1} L'} {hχ : IsDetRatio χ}
    {hχ' : IsDetRatio χ'} (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
    (hG' : leftFibrations (nerveMap (HeckeChain.toBase χ' hχ')))
    {J : Discrete ℕ ⥤ sheafColours (Prestack.point k)}
    (_ : ∀ (Y : Prestack k) (n : ℕ) (M N : Prestack.qcohHo.obj (Opposite.op Y)),
      IsShift (Prestack.QCoh Y : SSet.{u + 1}) n M.as.as N.as.as →
        Nonempty ((toSheafColours Y).obj M ⊗ (colourPullback (toPoint Y)).obj (J.obj ⟨n⟩) ≅
          (toSheafColours Y).obj N))
    {V : FDComod.{u, u} k A} {μ : Module.Dual ℤ Λ} (_ : Simple V) (_ : Pd.IsHighestWeight V μ) {v}
    (_ : IsGivenByRepresentation X η 0 (PowerRepresentation.ofComodule V) v)
    {c : (sectionsInto (LocalHecke.halfTwistedObjects k H X)
      (ComposableArrows.mk₀ (heckeObject 0).points) : SSet.{u + 1}) _⦋0⦌}
    (_ : ((toFullFibre _ _).app _ c).1 = S.app _ v) {s : ℕ} (e : Fin 1 → Fin s)
    {V' : FDComod.{u, u} k A'} {d : ℕ} (_ : Simple V') (_ : Pd'.IsHighestWeight V' μ)
    (_ : (d : ℤ) = μ (P.twoRho - P'.twoRho)) {v'}
    (_ : IsGivenByRepresentation X η' 0 (PowerRepresentation.ofComodule V') v')
    {c' : (sectionsInto (LocalHecke.halfTwistedObjects k H' X)
      (ComposableArrows.mk₀ (heckeObject 0).points) : SSet.{u + 1}) _⦋0⦌}
    (_ : ((toFullFibre _ _).app _ c').1 = S'.app _ v') :
    pullbackClass (deRhamMap ((losesDegreeι L' e W d).comp (inducedFibre i _)))
        (sheafClass ((chainSheaves hG e).app _ c)) *
          pullbackClass (toPoint _) (toSkeleton (J.obj ⟨d⟩)) =
      pullbackClass (deRhamMap (losesDegreeι L' e W d)) (sheafClass ((chainSheaves hG' e).app _ c'))

variable [ConnectedSpace (PrimeSpectrum A)] [ConnectedSpace (PrimeSpectrum A')]
  (hH : IsReductive k H) (hH' : IsReductive k H')
  -- the Levi subgroup
  {P : Pinning k H Λ} {P' : Pinning k H' Λ} {l : Λ →+ ℤ} (hl : P.IsDominant l)
  {π : H →ₐc[k] H'} (hπ : Function.Surjective π)
  (hker : RingHom.ker π = fixedIdeal (innerAction P.torus) l) (hP : P'.torus.comp π = P.torus)
  (hpos : P'.positiveRoots = {α ∈ P.positiveRoots | l α = 0})
  -- the dual groups
  (hA : IsReductive k A) (hA' : IsReductive k A') {Pd : Pinning k A (Module.Dual ℤ Λ)}
  {Pd' : Pinning k A' (Module.Dual ℤ Λ)} (hdual : P.IsDual Pd) (hdual' : P'.IsDual Pd')
  {j : A →ₐc[k] A'} (hj : Function.Surjective j) (hPd : Pd'.torus.comp j = Pd.torus)
  {BG BM : Prestack k} {η : classifyingPoints k A ⟶ BG.obj} {η' : classifyingPoints k A' ⟶ BM.obj}
  (hη : IsClassifyingStack k A η) (hη' : IsClassifyingStack k A' η')
  -- the lines
  {θ : X.left.Modules} (hθ : Scheme.Modules.IsLocallyFreeOfRank 1 θ)
  (hθω : Nonempty (Scheme.Modules.tensorObj θ θ ≅ Scheme.canonicalBundle X.hom))
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S)

include hH hH' hl hπ hker hP hpos hA hA' hdual hdual' hj hPd hη hη' hθ hθω hS

/-- **A Satake functor of `G` gives one of `M`.** -/
theorem exists_leviSatake :
    ∃ S' : representationFamily X BM ⟶ (automorphicFamily k H' X : SSet.{u + 1}),
      IsSatakeMap P'.toBorelTorus Pd'.toBorelTorus η' S' ∧
        IsLeviSatake P P' l π Pd Pd' η η' θ S S' := by
  have : Algebra.Smooth k A := hA.1
  have : Algebra.Smooth k A' := hA'.1
  have : Algebra.Smooth k H := hH.1
  have : Algebra.Smooth k H' := hH'.1
  have hq := isCoCartesianFibration_localHeckeSheaves (X := X) hH
  have hq' := isCoCartesianFibration_localHeckeSheaves (X := X) hH'
  have := hq.1
  have := hq'.1
  have : InnerFibration (automorphicFamily.proj k H X) :=
    (isCoCartesianFibration_fullSubfamily hq (isPushforwardClosed_isHalfTwisted hH)).1
  have : InnerFibration (automorphicFamily.proj k H' X) :=
    (isCoCartesianFibration_fullSubfamily hq' (isPushforwardClosed_isHalfTwisted hH')).1
  have (Y : (smoothSeparatedFiniteType k).FullSubcategory) :
    HasDerivedCategory.{u + 1} (DModule Y.obj) := HasDerivedCategory.standard _
  obtain ⟨E, hE, hloc, hpull, hEc, hE₀, hext, -⟩ := exists_monoidal_isCrystalComparison.{u + 1} k
  have hL := (leftFibrations_chains (X := X) hH).1
  have hL' := (leftFibrations_chains (X := X) hH').1
  have hπ₀ : ∀ a ∈ fixedIdeal (innerAction P.torus) l, π a = 0 := fun a ha =>
    RingHom.mem_ker.1 (hker ▸ ha)
  obtain ⟨𝒜, F, F', star⟩ := exists_leviCrystals_iso hH hH' P.toBorelTorus hπ₀
    (injective_map_of_surjective hπ) (mem_idealLie_iff_of_ker_eq hπ hker) hθ hθω
  obtain ⟨σ, m, hσ, hm⟩ := exists_isSelfDual_place (k := k) (H := H)
  obtain ⟨T, rfl⟩ := exists_constructedSatake_of_place hH 𝒜 F hL hA hE hloc hpull hEc hE₀ hext hdual
    hη hσ hm
  obtain ⟨T', hT⟩ := exists_constructedSatake_of_place hH' 𝒜 F' hL' hA' hE hloc hpull hEc hE₀ hext
    hdual' hη' (isSelfDual_restrict hπ hσ) (j := m) hm
  have hρ (α) (hα : α ∈ P.positiveRoots) (c) (h : P.IsCoroot α c) :=
    apply_twoRho_sub hpos hH hl hα h
  obtain ⟨f, hf, hfS⟩ := T.exists_lines hA hE₀ hE hloc hpull hext.takesExternalFunctors hη hS
  obtain ⟨f', hf', hff⟩ := exists_leviCharacters hA Pd.toBorelTorus Pd'.toBorelTorus hj hPd f hf
  obtain ⟨S', hS', hfS'⟩ := T'.exists_isSatakeMap hA' hη' f' hf'
  refine ⟨S', hS', ⟨fun {W} hW hW' {_ _ L L'} i {χ χ' hχ hχ'} hG hG' {V μ} _ hμ {v} hv {c} hc {s} e
    {d} hd => ?_, fun {W} hW hW' {_ _ L L'} i {χ χ' hχ hχ'} hG hG' {J} hJ {V μ} _ hμ {v} hv {c} hc
    {s} e {V' d} _ hμ' hd {v'} hv' {c'} hc' => ?_⟩⟩
  · obtain ⟨x, hx, hxW⟩ := exists_coact_eq_of_finrank_eq_one hW
    have hxρ := torus_eq_single hW hW' hxW
    obtain ⟨v₀, hv₀, h⟩ := exists_colourSection ((toFullFibre _ _).app _ c)
    have h₁ := hfS V inferInstance v hv v₀ hv₀ ((congrArg Subtype.val hc).symm.trans h)
    have h₂ : (chainSheaves hG e).app _ c = labelsChainSheaf hG e hv₀ :=
      congrArg ((Prestack.underlyingPullback _).app _) (colourSheaves_app_eq hG s hv₀ h)
    have hμ₀ := isDominant_of_isHighestWeight hH hA hdual hμ
    have hT₁ := T.isIntersectionCohomologySystem μ V inferInstance hμ
    rw [h₂]
    exact isZero_losesDegree hH hH' i hL hL' hG hG' e (star i hL hL' hG hG' e _) h₁ hx
      hW hxW (zeroOver_induceDegree_satakeCrystal hH hH' hP hμ₀ (fun α hα c h => (hρ α hα c h).1) hx
        hxρ hE T.crystal_eq hT₁ hd)
  · obtain ⟨x, hx, hxW⟩ := exists_coact_eq_of_finrank_eq_one hW
    have hxρ := torus_eq_single hW hW' hxW
    obtain ⟨v₀, hv₀, h⟩ := exists_colourSection ((toFullFibre _ _).app _ c)
    have h₁ := hfS V inferInstance v hv v₀ hv₀ ((congrArg Subtype.val hc).symm.trans h)
    have h₂ : (chainSheaves hG e).app _ c = labelsChainSheaf hG e hv₀ :=
      congrArg ((Prestack.underlyingPullback _).app _) (colourSheaves_app_eq hG s hv₀ h)
    have hμ₀ := isDominant_of_isHighestWeight hH hA hdual hμ
    have hT₁ := T.isIntersectionCohomologySystem μ V inferInstance hμ
    rw [h₂]
    obtain ⟨v₀', hv₀', h'⟩ := exists_colourSection ((toFullFibre _ _).app _ c')
    have h₁' := hfS' V' inferInstance v' hv' v₀' hv₀' ((congrArg Subtype.val hc').symm.trans h')
    have h₂' : (chainSheaves hG' e).app _ c' = labelsChainSheaf hG' e hv₀' :=
      congrArg ((Prestack.underlyingPullback _).app _) (colourSheaves_app_eq hG' s hv₀' h')
    obtain ⟨Θ, hΘ, ⟨hΘ'⟩⟩ := exists_inducedPart hx d π
    let D := Θ.obj ((satakeCrystal T.crystals).obj (T.system.obj V))
    have hD : IsInducedPart hx d π _ D := ⟨hΘ _, ⟨hΘ'.app _⟩⟩
    have hD' : IsShift (Prestack.QCoh (loopPrestack k H' (Fin 2)).deRham : SSet.{u + 1}) d D.as.as
        ((satakeCrystal T'.crystals).obj (T'.system.obj V')).as.as := by
      have hT₂ := T'.isIntersectionCohomologySystem μ V' inferInstance hμ'
      have hE₁ := T'.crystal_eq
      clear hfS' h₁'
      obtain ⟨σ'⟩ := T'
      obtain rfl : σ' = T.realisation.restrict hπ := hT
      exact isShift_inducedPart hH hl hH' hπ hker hP hpos T.realisation hμ₀ hρ hx hxρ hE hloc hpull
        T.crystal_eq hE₁ hT₁ hT₂ (hd.trans (map_sub μ _ _)) (hd ▸ hD)
    rw [h₂']
    rw [hff V V' μ inferInstance inferInstance hμ hμ'] at h₁'
    exact pullbackClass_losesDegree hH hH' i hL hL' hG hG' e (star i hL hL' hG hG' e _) h₁ h₁' hx hW
      hxW hD hD' hJ

end MainEquivalence

end
