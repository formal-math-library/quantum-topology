import Canon.Lemmas.MainEquivalence.CasselmanShalika.DualWeights
import Canon.Lemmas.MainEquivalence.HighestParts.LinearGroup
import Canon.Lemmas.MainEquivalence.HighestParts.TwistedLabels
import Canon.Lemmas.MainEquivalence.LeviDatum.DualPinning
import Canon.Lemmas.MainEquivalence.LeviDatum.RadicalCoroots
import Canon.Lemmas.MainEquivalence.Parabolic.ReductiveLevi
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.PureWordValues
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.WordTransfers

/-!
# Values at words of pure labels of a Levi subgroup

Let `e` be the left adjoint of a Langlands functor of `G`, and `M` a Levi subgroup of its dual
group.  The values of `e` at the direct images of words of representations of `M` whose labels have
one weight each, with the sum zero, are those of a Langlands functor of `M`.

## Main results

* `SatakeTheory.MainEquivalence.exists_langlandsFunctor_agreeOnWordsIn`
* `SatakeTheory.MainEquivalence.exists_agreeOnPureWords`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack Limits
  Pretriangulated LanglandsStatement LanglandsTheory LanglandsSpectral ClassicalLanglands HopfAlgebra
  SatakeTheory.Parabolic MonoidalCategory SatakeTheory.CoarseFunctor SatakeTheory.Tori FDComod
  _root_.MainEquivalence

namespace SatakeTheory.MainEquivalence

/-- The cocharacter of a maximal parabolic subgroup is dominant. -/
private theorem isDominant_of_maximal {k H Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
    [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (hH : IsReductive k H)
    {T : BorelTorus k H Λ} {l : Λ →+ ℤ} {α : Λ} (h₀ : 0 < l α)
    (h : ∀ β ∈ T.simpleRoots, β ≠ α → l β = 0) : T.IsDominant l :=
  BorelTorus.isDominant_of_forall_simpleRoots hH _ fun β hβ => by
    by_cases hβα : β = α
    · exact hβα ▸ h₀.le
    · exact (h β hβ hβα).ge

/-- A dominant weight of the dual group that is a sum of coroots of a radical and is zero on the
coroots of the Levi subgroup of `l` only. -/
private theorem exists_radicalCoroots_eq {k H A Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    [CommRing H] [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] [CommRing A] [HopfAlgebra k A]
    [Algebra.FiniteType k A] [ConnectedSpace (PrimeSpectrum A)] [AddCommGroup Λ] [Module.Free ℤ Λ]
    [Module.Finite ℤ Λ] (hH : IsReductive k H) (hA : IsReductive k A) {P : Pinning k H Λ}
    {Pd : Pinning k A (Module.Dual ℤ Λ)} (hd : P.IsDual Pd) {l : Module.Dual ℤ Λ →+ ℤ}
    (hl : Pd.IsDominant l) : ∃ μ : Module.Dual ℤ Λ, P.IsDominant μ.toAddMonoidHom ∧
      P.toBorelTorus.radicalCoroots μ.toAddMonoidHom = μ.toAddMonoidHom ∧
      ∀ α ∈ Pd.positiveRoots, ∀ c, Pd.IsCoroot α c → (l α = 0 ↔ c μ = 0) := by
  obtain ⟨μ, hμ, -, -, hlμ⟩ := exists_isDominantWeight_of_isDominant hA Pd.toBorelTorus hl
  replace hμ := (hd.isDominantWeight_iff hH hA).1 hμ
  have h {α : Λ} (hα) := BorelTorus.apply_radicalCoroots hH hμ (α := α) hα
  refine ⟨(P.toBorelTorus.radicalCoroots μ.toAddMonoidHom).toIntLinearMap, fun α hα => (h hα).1,
    BorelTorus.radicalCoroots_radicalCoroots hH hμ, fun α hα c hc => ?_⟩
  have := hH.1
  obtain ⟨J, _, R, b, hev, hR, hRd⟩ := hd
  obtain ⟨_, hpos⟩ := hRd.isReduced_and_positiveRoots_eq hA
  obtain ⟨i, hi, rfl⟩ := hpos.le hα
  obtain rfl := hc.unique Pd.toBorelTorus (hRd.isCoroot i)
  have e (ν : Module.Dual ℤ Λ) : (R.flip.toLinearMap.flip (R.flip.coroot i)).toAddMonoidHom ν =
      ν (R.root i) := hev _ _
  rw [hlμ _ hα _ hc, e, e]
  exact (h ((hR.isReduced_and_positiveRoots_eq hH).2.ge
    (Set.mem_image_of_mem _ (b.flip.flip_isPos hi)))).2.symm

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [Algebra.FiniteType k Hd]
  [ConnectedSpace (PrimeSpectrum Hd)] {BG : Prestack k}
  {η : classifyingPoints k Hd ⟶ BG.obj} {L : StackLine (bunStack X (hopfGroup k H))}
  (hG : HopfAlgebra.IsReductive k H) {P : HopfAlgebra.Pinning k H Λ}
  (hGd : HopfAlgebra.IsReductive k Hd) {Pd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ Λ)}
  (hdual : P.IsDual Pd) (hη : IsClassifyingStack k Hd η)
  {A B : Type u} [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B]
  {l : Module.Dual ℤ Λ →+ ℤ} {π : Hd →ₐc[k] A} {ι : A →ₐc[k] B} {ρ : B →ₐc[k] A}
  {ζ : B →ₐc[k] AddMonoidAlgebra k ℤ} (hD : IsLeviDatum Pd.torus l π ι ρ ζ)
  {BM : Prestack k} {ηM : classifyingPoints k B ⟶ BM.obj} (hηM : IsClassifyingStack k B ηM)
  (D : ParabolicStack π ι ρ η ηM) (x : point k ⟶ schemeDeRham X)
  {e : StableHomotopy (isStableCategory_qcoh (localSystems X BG)) ⥤
    StableHomotopy (isStableCategory_halfTwisted L)}

include hG hGd hdual hη hD hηM

section Twists

variable {θ : X.left.Modules} (hθ : Scheme.Modules.IsLocallyFreeOfRank 1 θ)
  (hθω : Nonempty (Scheme.Modules.tensorObj θ θ ≅ Scheme.canonicalBundle X.hom)) (hL : IsDetLine L)
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S)
  {coeff : (LanglandsStatement.halfTwisted L : SSet.{u + 1}) ⟶ QCoh (point k)}
  (hcoeff : IsVacuumCoefficient P θ coeff)
  {c : (LanglandsStatement.halfTwisted L : SSet.{u + 1}) ⟶ QCoh (localSystems X BG)}
  (hc : SSet.PreservesSmallColimits.{u} c) (hc' : HasLanglandsLaws η S coeff c)
  (adj : e ⊣ StableHomotopy.map (isStableCategory_halfTwisted L)
    (isStableCategory_qcoh (localSystems X BG)) c) (hE : D.HasEdges X x ζ (unitBijective e))
  -- the Levi subgroup of `G`
  {μ : Module.Dual ℤ Λ} (hμ : P.IsDominant μ.toAddMonoidHom)
  (hμr : P.toBorelTorus.radicalCoroots μ.toAddMonoidHom = μ.toAddMonoidHom)
  {Pd' : HopfAlgebra.Pinning k B (Module.Dual ℤ Λ)} (hdual' : (leviPinning hG P hμ).IsDual Pd')
  (hPd' : Pd'.torus.comp (ι.comp π) = Pd.torus)
  (hlr : Pd.toBorelTorus.radicalCoroots l = l) {α : Module.Dual ℤ Λ}
  (hα : α ∈ Pd.toBorelTorus.simpleRoots) (h₀ : 0 < l α)
  (h : ∀ β ∈ Pd.toBorelTorus.simpleRoots, β ≠ α → l β = 0)
  (hlμ : ∀ α ∈ Pd.positiveRoots, ∀ c, Pd.IsCoroot α c → (l α = 0 ↔ c μ = 0))

include hθ hθω hL hS hcoeff hc hc' adj hE hμr hdual' hPd' hlr hα h₀ h hlμ

/-- **Values at words of pure labels**: the values of the left adjoint of a Langlands functor at the
direct images of words of a Levi subgroup are those of a Langlands functor of this subgroup. -/
theorem exists_langlandsFunctor_agreeOnWordsIn :
    ∃ (L' : StackLine (bunStack X (hopfGroup k
        (H ⧸ fixedIdeal (innerAction P.torus) μ.toAddMonoidHom))))
      (S' : representationFamily X BM ⟶ (automorphicFamily k
        (H ⧸ fixedIdeal (innerAction P.torus) μ.toAddMonoidHom) X : SSet.{u + 1}))
      (coeff' : (LanglandsStatement.halfTwisted L' : SSet.{u + 1}) ⟶ QCoh (point k))
      (c' : (LanglandsStatement.halfTwisted L' : SSet.{u + 1}) ⟶ QCoh (localSystems X BM))
      (e' : StableHomotopy (isStableCategory_qcoh (localSystems X BM)) ⥤
        StableHomotopy (isStableCategory_halfTwisted L')),
      (IsDetLine L' ∧ IsSatakeMap (leviPinning hG P hμ).toBorelTorus Pd'.toBorelTorus ηM S' ∧
        IsVacuumCoefficient (leviPinning hG P hμ) θ coeff' ∧ SSet.PreservesSmallColimits.{u} c' ∧
        HasLanglandsLaws ηM S' coeff' c' ∧
        Nonempty (e' ⊣ StableHomotopy.map (isStableCategory_halfTwisted L')
          (isStableCategory_qcoh (localSystems X BM)) c')) ∧
    ∀ (D₀ : HighestPart ((AddMonoidAlgebra.mapDomainBialgHom k l).comp Pd.torus) (ι.comp π))
      {G : _} (hG' : IsRealisation ηM G) {R : _}
      (_ : inverseImage (localSystemsMap X (D.ofLevi ≫ D.toWhole)) ⊣ R) (i : ℤ),
      AgreeOnWordsIn x hG'.sheaves D₀.functor
        (pureLabels (HasWeight ζ) fun a W => HasWeight (degreeCocharacter k Hd) a W.obj)
        (ofSheafColours _ ⋙ R ⋙ vacuumValues e i) (ofSheafColours _ ⋙ vacuumValues e' i) := by
  have := hGd.1
  have := hD.finiteType
  have := hD.connectedSpace
  have hB := hD.isReductive hGd
  have : Algebra.Smooth k B := hB.1
  have hl := isDominant_of_maximal hGd h₀ h
  have hμ' := (hdual.isDominantWeight_iff hG hGd).2 hμ
  obtain ⟨d, g, hd, hdμ, -⟩ :=
    exists_isCellFunction_of_isDominantWeight hGd Pd.toBorelTorus hl hμ' hlμ
  have hg : IsGroupLikeElem k (ι (π d)) := (hd.isGroupLikeElem hD).map ι
  obtain ⟨L', S', coeff', c', e', h₁, h₂, h₃, h₄, h₅, ⟨adj'⟩, hA⟩ :=
    exists_wordValues hG hGd hdual hη hθ hθω hL hS hcoeff hc hc' adj hD hηM D x hE hμ hμr hdual'
      hPd' hlr hα h₀ h hlμ hd hdμ hg
  refine ⟨L', S', coeff', c', e', ⟨h₁, h₂, h₃, h₄, h₅, ⟨adj'⟩⟩, fun D₀ G hG' R a i => ?_⟩
  obtain ⟨V₀, χ, K, κ₀, κ, hV₀, hV, hK, hp⟩ :=
    HighestPart.exists_twists hGd hl hD D₀ hd hdμ hg
  obtain ⟨φ, hφ, hφ'⟩ := hA D₀ hG' a hV₀ hV χ κ₀ κ i
  have := HighestPart.full hGd hD D₀
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  have hBG := isPerfectArtinStack_localSystems (X := X) hGd hη
  have hBM := isPerfectArtinStack_localSystems (X := X) hB hηM
  exact (agreeOnCompactWords_of_twists x hG'.sheaves D₀.functor hK κ hV₀ HasWeight.tensor hp φ hφ
    hφ').agreeOnWordsIn (isHomological_directImage_comp hBM hBG a (isHomological_vacuumValues hBG
      (isCocomplete_halfTwisted L) hc adj i))
        (isHomological_vacuumValues hBM (isCocomplete_halfTwisted L') h₄ adj' i)

end Twists

/-- The values of the left adjoint of a Langlands functor at the direct images of words of the Levi
subgroup of a maximal parabolic subgroup. -/
theorem exists_agreeOnPureWords (he : IsLanglandsAdjoint P Pd η e)
    (hlr : Pd.toBorelTorus.radicalCoroots l = l)
    {α : Module.Dual ℤ Λ} (hα : α ∈ Pd.toBorelTorus.simpleRoots) (h₀ : 0 < l α)
    (h : ∀ β ∈ Pd.toBorelTorus.simpleRoots, β ≠ α → l β = 0)
    (hE : D.HasEdges X x ζ (unitBijective e)) :
    ∃ (H' : Type u) (_ : CommRing H') (_ : HopfAlgebra k H') (_ : Algebra.FiniteType k H')
      (_ : ConnectedSpace (PrimeSpectrum H')) (P' : HopfAlgebra.Pinning k H' Λ)
      (Pd' : HopfAlgebra.Pinning k B (Module.Dual ℤ Λ))
      (L' : StackLine (bunStack X (hopfGroup k H')))
      (e' : StableHomotopy (isStableCategory_qcoh (localSystems X BM)) ⥤
        StableHomotopy (isStableCategory_halfTwisted L')),
      HopfAlgebra.IsReductive k H' ∧ P'.IsDual Pd' ∧
        P'.simpleRoots.ncard < P.simpleRoots.ncard ∧ IsLanglandsAdjoint P' Pd' ηM e' ∧
    ∀ (D₀ : HighestPart ((AddMonoidAlgebra.mapDomainBialgHom k l).comp Pd.torus) (ι.comp π))
      {G : _} (hG : IsRealisation ηM G) {R : _}
      (_ : inverseImage (localSystemsMap X (D.ofLevi ≫ D.toWhole)) ⊣ R) (i : ℤ),
      AgreeOnWordsIn x hG.sheaves D₀.functor
        (pureLabels (HasWeight ζ) fun a W => HasWeight (degreeCocharacter k Hd) a W.obj)
        (ofSheafColours _ ⋙ R ⋙ vacuumValues e i) (ofSheafColours _ ⋙ vacuumValues e' i) := by
  obtain ⟨θ, S, coeff, c, hθ, hθω, hL, hS, hcoeff, hc, hc', ⟨adj⟩⟩ := he
  have hl := isDominant_of_maximal hGd h₀ h
  have hl₀ : ∃ α ∈ Pd.roots, l α ≠ 0 := ⟨α, Pd.positiveRoots_subset (Pd.simpleRoots_subset hα),
    h₀.ne'⟩
  obtain ⟨μ, hμ, hμr, hlμ⟩ := exists_radicalCoroots_eq hG hGd hdual hl
  obtain ⟨hn, Q, hQ, hQt, -⟩ := hD.exists_isDual_of_weight hG hGd hdual hl hl₀ hμ hlμ
  obtain ⟨L', S', coeff', c', e', ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, h'⟩ :=
    exists_langlandsFunctor_agreeOnWordsIn hG hGd hdual hη hD hηM D x hθ hθω hL hS hcoeff hc hc' adj
      hE hμ hμr hQ hQt hlr hα h₀ h hlμ
  have := hGd.1
  have := hD.finiteType
  have := hD.connectedSpace
  exact ⟨_, _, _, inferInstance, inferInstance, _, Q, L', e', isReductive_levi hG _ _, hQ, hn,
    ⟨θ, S', coeff', c', hθ, hθω, h₁, h₂, h₃, h₄, h₅, h₆⟩, h'⟩

end SatakeTheory.MainEquivalence

end
