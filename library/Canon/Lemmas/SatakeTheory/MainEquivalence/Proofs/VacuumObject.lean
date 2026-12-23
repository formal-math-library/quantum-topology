import Canon.Lemmas.SatakeTheory.CoarseFunctor.VacuumData
import Canon.Lemmas.SatakeTheory.HiggsCovectors.Proofs.NilpotentCrystals
import Canon.Lemmas.SatakeTheory.VacuumChart.Proofs.NaturalCoefficients

/-!
# Vacuum coefficients have vacuum objects

The vacuum coefficient is normalised as in the definition of the Langlands functor: it is shifted by
twice the dimension of the bundles with fixed torus bundle. So the object that corepresents it is a
vacuum object after a shift by this dimension.

## Main results

* `SatakeTheory.MainEquivalence.exists_isVacuumObject`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite ClassicalLanglands HopfAlgebra LanglandsStatement
  DerivedGeometry DerivedGeometry.ClassicalPrestack InfinityCat SSet SatakeTheory.CoarseFunctor
open DerivedGeometry.Prestack (QCoh isStableCategory_qcoh structureSheaf underlyingPullback)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {θ : X.left.Modules}
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : Pinning k H Λ}
  {L : StackLine (bunStack X (hopfGroup k H))}

/-- **An object that corepresents a vacuum coefficient is a vacuum object after a shift.** -/
theorem exists_isVacuumObject (hH : IsReductive k H)
    {coeff : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (Prestack.point k)}
    (hv : IsVacuumCoefficient P θ coeff) {y : HoHalfTwisted L}
    (hy : Nonempty (coyoneda.obj (op y) ≅ StableHomotopy.map (isStableCategory_halfTwisted L)
        (isStableCategory_qcoh (Prestack.point k)) coeff ⋙
          coyoneda.obj (op (hoObj (structureSheaf (Prestack.point k)))))) :
    ∃ d : ℤ, IsVacuumObject P θ (y⟦d⟧) := by
  obtain ⟨F, χ, e, d, V, hV, i, hF, hχ, he, hd, hc⟩ := hv
  have hS := fun W : Prestack k => isStableCategory_qcoh W
  have := fun W : Prestack k => (hS W).quasicategory
  let N := bunUnipotentStack P.toBorelTorus X F
  let f := underlyingPullback
    (deRhamMap (rootSection (bunUnipotentToBunGroup P.toBorelTorus X F) i))
  let x₀ := (underlyingPullback (deRhamMap χ)).app _ e
  obtain ⟨c', hc'⟩ : ∃ c', IsTwistedCohomology ((halfTwisted L).ι ≫ f) x₀ d c' := by
    obtain ⟨T, c₀, hT, hc₀, -⟩ := isTwistedCohomology_iff.1 hc
    obtain ⟨z, hz⟩ := exists_isShift_of_isStableCategory (isStableCategory_ihom _ (hS _)) d
      (homVertexEquiv _ _ c₀)
    exact ⟨(homVertexEquiv _ _).symm z,
      isTwistedCohomology_iff.2 ⟨T, c₀, hT, hc₀, by rwa [Equiv.apply_symm_apply]⟩⟩
  refine ⟨d, F, χ, e, d, V, hV, i, c', hF, hχ, he, hd, hc', ?_⟩
  obtain ⟨hN, hpath⟩ := bunUnipotent_points_small_contractible hH P.toBorelTorus X F
  obtain ⟨x, hx⟩ := he.1.exists_isTensorWith_pullback (deRhamMap χ)
  let x' : StableHomotopy (hS N.deRham) := hoObj x
  let K := StableHomotopy.map (isStableCategory_halfTwisted L) (hS N.deRham) ((halfTwisted L).ι ≫ f)
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u}
    (hC := isStableCategory_halfTwisted L) (hD := hS N.deRham) (F := (halfTwisted L).ι ≫ f)
    (PresentableObj.preservesSmallColimits_comp (preservesSmallColimits_halfTwisted_ι L)
      (Prestack.preservesSmallColimits_underlyingPullback_field _))
  have key {m : ℤ} {c : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (Prestack.point k)}
      (hc : IsTwistedCohomology ((halfTwisted L).ι ≫ f) x₀ m c) :
      HaveSameArrows (StableHomotopy.map (isStableCategory_halfTwisted L) (hS (Prestack.point k)) c)
        (unitObject (Prestack.point k)) K (x'⟦-m⟧) := by
    obtain ⟨w, z, hw, hz, h⟩ := exists_haveSameArrows_untwist hN hpath
      (isStableCategory_halfTwisted L) hx hc
    have hxz := (he.1.untwisted_pullback (𝟙 _) (deRhamMap χ) hx hw hz).1
    rw [Prestack.underlyingPullback_id] at hxz
    let _ := suspensionHasShift (hS N.deRham)
    exact h.trans (.of_iso (Iso.refl K)
      ((isShift_iff (suspensionShiftIso (hS _)) (hS _) (-m) _ _).1 hxz).some.symm)
  have h₁ := (HaveSameArrows.shift (𝟭 _) y (neg_add_cancel d)).symm.trans
    (.of_iso ((shiftFunctor _ (-d)).leftUnitor ≪≫ (shiftFunctor _ (-d)).rightUnitor.symm)
      (Iso.refl y))
  have h₂ := ((HaveSameArrows.of_coyoneda hy.some).trans (key hc)).precomp (shiftFunctor _ (-d))
  have h₃ := (HaveSameArrows.of_iso (K.commShiftIso (-d)) (Iso.refl _)).trans
    ((HaveSameArrows.shift K _ (neg_add_cancel d)).trans
      (.of_iso (Iso.refl K) ((shiftFunctorAdd' _ (-(2 * d)) d (-d) (by omega)).app x').symm))
  obtain ⟨σ, hσ⟩ := h₁.trans (h₂.trans (h₃.trans (key hc').symm))
  exact ⟨NatIso.ofComponents (fun M => (σ M).toIso) fun g => by
    ext φ
    exact hσ g φ⟩

end SatakeTheory.MainEquivalence

end
