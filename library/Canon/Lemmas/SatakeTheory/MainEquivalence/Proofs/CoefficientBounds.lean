import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.BoundedArrows
import Canon.Lemmas.LanglandsStatement.Whittaker.SliceDimension
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Charts.Proofs.InverseExponential
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.CrystalDegrees
import Canon.Lemmas.SatakeTheory.HiggsCovectors.Proofs.CoefficientExistence
import Canon.Lemmas.SatakeTheory.MainEquivalence.Proofs.VacuumPair
import Canon.Lemmas.SatakeTheory.TorusTorsors.TwistSections

/-!
# Coefficients of half-twisted crystals are bounded above

The coefficient of a half-twisted crystal for a pair is the de Rham cohomology of its inverse image
on an affine space, which is an atlas of the bundles with the torus bundle of the pair.  So it is in
degrees at most the sum of the bound of the crystal and the dimension of the fibres of the atlas.
This is the number of sections of the lines of the positive roots, which gets smaller if the pair is
twisted by an antidominant divisor.

## Main results

* `SatakeTheory.MainEquivalence.le_of_hasCoefficient`: the bound for one pair.
* `SatakeTheory.MainEquivalence.exists_le_of_hasCoefficient`: one bound for all twists of a pair.
* `SatakeTheory.MainEquivalence.exists_noMaps_representationActions`: one bound for the vacuum
  coefficients of the actions of representations at a point.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Limits MonoidalCategory ClassicalLanglands
  HopfAlgebra LanglandsStatement DerivedGeometry InfinityCat SSet SatakeTheory.CoarseFunctor
  SatakeTheory.Transforms LanglandsSpectral SatakeTheory.Tori Triangulated Module
open DerivedGeometry.ClassicalPrestack (affineLine deRhamMap)
open DerivedGeometry.Prestack (QCoh structureSheaf underlyingPullback isStableCategory_qcoh)
open SatakeTheory.CoarseFunctor.Joint (chartComplex derivedPullback isLE_derivedPullback)
open LanglandsTheory.RanTuples (Labels)

namespace SatakeTheory.MainEquivalence

/-- Dominant cocharacters at one point. -/
private theorem isDominant_single {k H Λ ι : Type u} [Field k] [IsAlgClosed k] [CommRing H]
    [HopfAlgebra k H] [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ}
    {l : Λ →+ ℤ} (hl : P.IsDominant l) (p q : ι) : P.IsDominant (Finsupp.single p l q) := by
  classical
  rw [Finsupp.single_apply]
  split_ifs
  exacts [hl, fun _ _ => le_rfl]

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : Pinning k H Λ} {L : StackLine (bunStack X (hopfGroup k H))}
  (hH : IsReductive k H) {s : TStructure (HoHalfTwisted L)} (hs : IsChartTStructure s)

include hH hs

/-- The complexes of a half-twisted crystal bounded above at all points with smooth algebras. -/
theorem isLE_chartComplex_of_le {M : HoHalfTwisted L} {m : ℤ} (hM : s.le m M)
    (w : (squareRootGerbe L).obj) [Algebra.Smooth k ((squareRootGerbe L).p.obj w)] :
    ((chartComplex w).obj ((onGerbe L).obj M)).IsLE m := by
  obtain ⟨J, a, h, ha⟩ := Vanishing.exists_coordinateAtlas hH L
  have (l : J) := (h l).2.1
  let e (w : (squareRootGerbe L).obj) [Algebra.Smooth k ((squareRootGerbe L).p.obj w)] :=
    (chartComplex w).mapIso ((Crystals.ofStable (squareRootGerbe L)).asEquivalence.unitIso.app
      ((onGerbe L).obj M))
  have hK : ((Crystals.ofStable (squareRootGerbe L)).obj ((onGerbe L).obj M)).IsLE m :=
    .of_isLocallyReached (fun w _ => ha w) fun l => ((DerivedCategory.isLE_iff _ m).2
      fun i hi => ((hs m M).1.1 hM (a l) (h l).1 i hi)).of_iso (e (a l))
  exact (hK w).of_iso (e w).symm

variable {U₀ U₁ : X.left.Opens} {r : Γ(Scheme.canonicalBundle X.hom, U₀ ⊓ U₁) → k}
  {e : (QCoh (affineLine k).deRham : SSet.{u + 1}) _⦋0⦌}

/-- **Coefficients are right exact** up to the number of sections of the lines of the positive roots
of the torus bundle. -/
theorem le_of_hasCoefficient (hr : IsCechTrace U₀ U₁ r) (he : IsExponentialCrystal e)
    (w : CharacterPair P X) {M : HoHalfTwisted L} {m n : ℤ} (hM : s.le m M)
    (hn : w.HasCoefficient r e M n) : n ≤ m + (∑ᶠ β ∈ P.positiveRoots, finrank k
      ((Scheme.Modules.sectionsFunctor X.hom).obj
        (w.torsor.associatedBundle (FDComod.character k β))) : ℕ) := by
  obtain ⟨coeff, hc⟩ := w.exists_isCoefficient L hH hr he
  have h := hn coeff hc
  obtain ⟨χ, d, V, hV, i, -, hd, hc⟩ := hc
  obtain ⟨q, N, a₀, hN, ha₀, hpairs⟩ :=
    BunUnipotentPoint.exists_sectionAtlas (P := P.toBorelTorus) hH w.torsor
  let Φ := rootSection (bunUnipotentToBunGroup P.toBorelTorus X w.torsor) i
  let τ : MvPolynomial (Fin q) k ≃ₐ[k] (bunUnipotentStack P.toBorelTorus X w.torsor).p.obj a₀ :=
    (CommAlgCat.algEquivOfIso (eqToIso ha₀)).symm
  have : Algebra.Smooth k (MvPolynomial (Fin q) k) := {}
  have : Algebra.Smooth k ((bunUnipotentStack P.toBorelTorus X w.torsor).p.obj a₀) := .of_equiv τ
  have := Crystals.smooth_obj Φ a₀
  let c := CoordinateSystem.ofMvPolynomial τ
  obtain ⟨x, hx, h0⟩ := exists_forall_eq_zero_iff hH (deRhamMap Φ) he (deRhamMap χ) hc
    (eqToIso ha₀) hpairs
  obtain ⟨E, g, ⟨δ⟩, hg, hE⟩ := Joint.exists_inverseExponentialModule he χ hx a₀ c
  have hdim : d = q - N := by
    simpa using BunUnipotentPoint.eq_sub_of_isSmoothOfDimension (y := c.coord)
      (MvPolynomial.aeval_unique τ.toAlgHom ▸ τ.bijective) hpairs hd
  by_contra! hlt
  refine h ((h0 M n).2 ((forall_eq_zero_iff_chartRestriction Φ (𝟙 (Φ.obj a₀)) δ (n + d)).2
    (c.differentialFrame.eq_zero_of_isLE_of_lt hg (a := fun j => -c.deriv j (lineValue χ a₀))
      (fun j => ?_) (isLE_derivedPullback _ (isLE_chartComplex_of_le hH hs hM (Φ.obj a₀))) ?_)))
  · rw [map_neg, neg_smul]
    exact hE j
  · rw [← hN] at hlt
    omega

/-- **Coefficients are right exact** up to one bound for all twists of a pair by dominant
cocharacters. -/
theorem exists_le_of_hasCoefficient (hr : IsCechTrace U₀ U₁ r) (he : IsExponentialCrystal e)
    (w : CharacterPair P X) : ∃ N : ℤ, ∀ (p : testScheme (.of k k) ⟶ X) (l : Λ →+ ℤ)
      (w' : CharacterPair P X), P.IsDominant l → w.IsTwist w' (-Finsupp.single p l) →
        ∀ (M : HoHalfTwisted L) (m n : ℤ), s.le m M → w'.HasCoefficient r e M n → n ≤ m + N := by
  let N (w : CharacterPair P X) : ℕ := ∑ᶠ β ∈ P.positiveRoots, finrank k
    ((Scheme.Modules.sectionsFunctor X.hom).obj
      (w.torsor.associatedBundle (FDComod.character k β)))
  refine ⟨N w, fun p l w' hl h M m n hM hn => (le_of_hasCoefficient hH hs hr he w' hM hn).trans
    (add_le_add_right (Int.ofNat_le.2 (show N w' ≤ N w from ?_)) m)⟩
  simp only [N, finsum_mem_eq_finite_toFinset_sum _ P.finite_positiveRoots]
  exact Finset.sum_le_sum fun β hβ => h.finrank_sections_le (isDominant_single hl p)
    ((Set.Finite.mem_toFinset _).1 hβ)

variable {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] {BG : Prestack k}
  {η : classifyingPoints k Hd ⟶ BG.obj}
  {b : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) ⊗
    (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} 0))}

/-- **The vacuum coefficients of the actions of representations** at a point on a half-twisted
crystal bounded above have one bound for all representations that shift coefficients. -/
theorem exists_noMaps_representationActions {θ : X.left.Modules}
    {y : HoHalfTwisted L} (hy : IsVacuumObject P θ y) {J : Set (RepresentationSheaf X η)}
    (hJ : ∀ O ∈ J, ∃ l : Λ →+ ℤ, P.IsDominant l ∧ ∀ {U₀ U₁ : X.left.Opens}
      {r : Γ(Scheme.canonicalBundle X.hom, U₀ ⊓ U₁) → k}
      {e : (QCoh (affineLine k).deRham : SSet.{u + 1}) _⦋0⦌}, IsCechTrace U₀ U₁ r →
      IsExponentialCrystal e → ∀ (p : testScheme (.of k k) ⟶ X) (w w' : CharacterPair P X),
        w.IsRegularAt (p.left (IsLocalRing.closedPoint k)) →
        w.IsTwist w' (-Finsupp.single p l) → ∀ M n, w.HasCoefficient r e
          ((representationActions η b (fun _ => p) O).obj M) n ↔ w'.HasCoefficient r e M n)
    (p : testScheme (.of k k) ⟶ X) : ∃ N : ℤ, ∀ O ∈ J, ∀ (F : HoHalfTwisted L) (m : ℤ), s.le m F →
      ∀ i > m + N, NoMaps y ((representationActions η b (fun _ => p) O).obj F) i := by
  obtain ⟨w₀, U₀, U₁, r, e, hw₀, hr, he, h⟩ := exists_isRegularAt hH hy
  obtain ⟨N, hN⟩ := exists_le_of_hasCoefficient hH hs hr he w₀
  refine ⟨N, fun O hO F m hF i hi => ?_⟩
  obtain ⟨l, hl, hJ⟩ := hJ O hO
  obtain ⟨w', hw'⟩ := w₀.exists_isTwist (isDominant_single hl p)
  by_contra hne
  exact hi.not_ge (hN p l w' hl hw' F m i hF
    ((hJ hr he p w₀ w' (hw₀ _) hw' F i).1 ((h _ i).2 hne)))

end SatakeTheory.MainEquivalence

end
