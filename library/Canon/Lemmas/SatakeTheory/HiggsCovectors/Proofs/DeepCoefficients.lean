import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.BoundedArrows
import Canon.Lemmas.LanglandsStatement.Whittaker.AffineBundles
import Canon.Lemmas.LanglandsStatement.Whittaker.SliceDimension
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Charts.Proofs.InverseExponential
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.CrystalDegrees
import Canon.Lemmas.SatakeTheory.HiggsCovectors.Proofs.CoefficientExistence
import Canon.Lemmas.SatakeTheory.HiggsCovectors.Proofs.GerbeCharts
import Canon.Lemmas.SatakeTheory.VacuumChart.Proofs.CoefficientMaps

/-!
# Coefficients of deep torus bundles are right exact

If the lines of the positive roots of a torus bundle have no sections, the bundles with this torus
bundle form an affine space.  So the coefficients of half-twisted crystals for its characters vanish
above the degrees of the crystals.

## Main result

* `SatakeTheory.MainEquivalence.le_of_hasCoefficient_of_isDeep`
-/

noncomputable section

universe u

open CategoryTheory Triangulated AlgebraicGeometry Simplicial ClassicalLanglands HopfAlgebra
  DerivedGeometry DerivedGeometry.ClassicalPrestack SSet LanglandsStatement SatakeTheory.CoarseFunctor
  SatakeTheory.CoarseFunctor.Joint SatakeTheory.Transforms
open DerivedGeometry.Prestack (QCoh isStableCategory_qcoh structureSheaf underlyingPullback)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {e : (QCoh (ClassicalPrestack.affineLine k).deRham : SSet.{u + 1}) _⦋0⦌}

/-- The inverse of an exponential crystal has no maps to inverse images of crystals above their
degrees and the number of coordinates. -/
theorem eq_zero_of_isLE {X Y : ClassicalPrestack k} (f : X.toBasedCategory ⥤ᵇ Y.toBasedCategory)
    (he : IsExponentialCrystal e) (χ : X.toBasedCategory ⥤ᵇ (affineLine k).toBasedCategory)
    {x : (QCoh X.deRham : SSet.{u + 1}) _⦋0⦌}
    (hx : IsTensorWith x (SSet.const ((underlyingPullback (deRhamMap χ)).app _ e) :
      Δ[0] ⟶ QCoh X.deRham) (SSet.const (structureSheaf X.deRham))) {w : X.obj}
    [Algebra.Smooth k (X.p.obj w)] {N : ℕ} (c : CoordinateSystem k (X.p.obj w) (Fin N))
    {F : StableHomotopy (isStableCategory_qcoh Y.deRham)} {n m : ℤ}
    (hF : ((Crystals.ofStable Y).obj F).IsLE n) (hm : n + N < m)
    (φ : (chartRestriction w).obj (hoObj x) ⟶ ((chartRestriction w).obj
      ((StableHomotopy.map (isStableCategory_qcoh _) (isStableCategory_qcoh _)
        (underlyingPullback (deRhamMap f))).obj F))⟦m⟧) : φ = 0 := by
  have := Crystals.smooth_obj f w
  obtain ⟨E, g, ⟨β⟩, hg, hE⟩ := exists_inverseExponentialModule he χ hx w c
  refine (forall_eq_zero_iff_chartRestriction f (𝟙 (f.obj w)) β m).2 (fun φ => ?_) φ
  have h : ((chartComplex (f.obj w)).obj F).IsLE n := (hF (f.obj w)).of_iso
    ((chartComplex (f.obj w)).mapIso ((Crystals.ofStable Y).asEquivalence.unitIso.app F).symm)
  have := isLE_derivedPullback (ClassicalPrestack.imageMap f (𝟙 (f.obj w))).hom h
  refine c.differentialFrame.eq_zero_of_isLE_of_lt hg (a := fun j => -c.deriv j (lineValue χ w))
    (fun j => (hE j).trans ?_) this hm φ
  rw [map_neg, neg_smul]
  rfl

variable [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {P : Pinning k H Λ} {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {w : CharacterPair P X}
  {L : StackLine (bunStack X (hopfGroup k H))} {U₀ U₁ : X.left.Opens}
  {r : Γ(Scheme.canonicalBundle X.hom, U₀ ⊓ U₁) → k}

/-- Half-twisted crystals in degrees at most `n` are so at all points with smooth algebras. -/
theorem IsChartTStructure.isLE_ofStable {t : TStructure (HoHalfTwisted L)}
    (ht : IsChartTStructure t) (hH : HopfAlgebra.IsReductive k H) {M : HoHalfTwisted L} {n : ℤ}
    (hn : t.IsLE M n) :
    ((Crystals.ofStable (squareRootGerbe L)).obj ((onGerbe L).obj M)).IsLE n := by
  obtain ⟨I, a, hs, ha, hI⟩ := exists_smooth_gerbeCharts hH X L
  refine .of_isLocallyReached (a := a) (fun x _ p =>
    let ⟨i, b, g, hf, hg, hp⟩ := hI x p; ⟨b, g, hg, hp, i, hf⟩) fun i => ?_
  exact ((DerivedCategory.isLE_iff _ n).2 ((ht n M).1.1 hn.le (a i) (ha i))).of_iso
    ((chartComplex (a i)).mapIso ((Crystals.ofStable _).asEquivalence.unitIso.app _))

/-- **The coefficients of deep torus bundles are right exact.** -/
theorem le_of_hasCoefficient_of_isDeep (hH : HopfAlgebra.IsReductive k H) (hr : IsCechTrace U₀ U₁ r)
    (he : IsExponentialCrystal e) {t : TStructure (HoHalfTwisted L)} (ht : IsChartTStructure t)
    (hw : w.IsDeep) {M : HoHalfTwisted L} {n : ℤ} (hn : t.IsLE M n) {m : ℤ}
    (h : w.HasCoefficient r e M m) : m ≤ n := by
  by_contra! hm
  obtain ⟨coeff, χ, d, V, hV, i, hχ, hd, hcoeff⟩ := w.exists_isCoefficient L hH hr he
  refine h coeff ⟨χ, d, V, hV, i, hχ, hd, hcoeff⟩ ?_
  obtain ⟨N, a₀, ha₀, hpairs⟩ :=
    BunUnipotentPoint.exists_atlasPoint_of_sections hH P.toBorelTorus X w.torsor hw
  let i₀ : (bunUnipotentStack P.toBorelTorus X w.torsor).p.obj a₀ ≅
    CommAlgCat.of k (MvPolynomial (Fin N) k) := eqToIso ha₀
  let ε := CommAlgCat.algEquivOfIso i₀.symm
  have : Algebra.Smooth k (MvPolynomial (Fin N) k) := {}
  have : Algebra.Smooth k ((bunUnipotentStack P.toBorelTorus X w.torsor).p.obj a₀) := .of_equiv ε
  obtain rfl : d = N := by
    have h := BunUnipotentPoint.eq_sub_of_isSmoothOfDimension (y := fun i => ε (.X i)) (by
      rw [show MvPolynomial.aeval (fun i => ε (.X i)) = ε.toAlgHom from
        MvPolynomial.algHom_ext fun i => MvPolynomial.aeval_X _ i]
      exact ε.bijective) hpairs hd
    simpa using h
  obtain ⟨x, hx, hx'⟩ := exists_forall_eq_zero_iff hH _ he (deRhamMap χ) hcoeff i₀ hpairs
  exact (hx' M m).2 (eq_zero_of_isLE _ he χ hx (.ofMvPolynomial ε) (ht.isLE_ofStable hH hn)
    (by omega))

end SatakeTheory.MainEquivalence

end
