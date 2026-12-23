import Canon.Lemmas.InfinityCat.UniversalArrowShift
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.PullbackColours
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.AtlasUntwisted
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.ShriekGerbe

/-!
# Universal arrows from exponentials to square roots

On a smooth affine scheme with a square root of a line on bundles, the inverses of the pullbacks of
the exponential crystal and their shifts have universal arrows to pullbacks of crystals on the gerbe
of square roots.

## Main results

* `MainEquivalence.VacuumUnique.exists_isUniversalArrowTo_roots`
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite AlgebraicGeometry ClassicalLanglands SSet LanglandsStatement
  DerivedGeometry InfinityCat
open DerivedGeometry.ClassicalPrestack (deRhamMap affineLine)
open DerivedGeometry.Prestack (QCoh point structureSheaf toPoint underlyingPullback sheafPullback
  isStableCategory_qcoh)
open DerivedGeometry.ReductionPoint (schemePointsPrestack)

namespace MainEquivalence.VacuumUnique

/-- **Universal arrows from exponentials** on smooth affine schemes to square roots. -/
theorem exists_isUniversalArrowTo_roots {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H)
    {C : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve C.hom]
    {L : StackLine (bunStack C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))}
    {R : CommAlgCat.{u} k} [Algebra.Smooth k R]
    (ρ : (schemePointsPrestack ((algSpec (CommRingCat.of k)).obj (op R))).toBasedCategory ⥤ᵇ
      (squareRootGerbe L).toBasedCategory)
    {e : (QCoh (affineLine k).deRham : SSet.{u + 1}) _⦋0⦌} (he : IsExponentialCrystal e)
    (c : (schemePointsPrestack ((algSpec (CommRingCat.of k)).obj (op R))).deRham ⟶
      (affineLine k).deRham) {x y : (QCoh (schemePointsPrestack
        ((algSpec (CommRingCat.of k)).obj (op R))).deRham : SSet.{u + 1}) _⦋0⦌}
    {w : (QCoh (point k) : SSet.{u + 1}) _⦋0⦌} {n : ℤ}
    (hx : IsTensorWith x (SSet.const ((underlyingPullback c).app _ e) : Δ[0] ⟶ QCoh _)
      (SSet.const (structureSheaf _)))
    (hw : IsShift (QCoh (point k) : SSet.{u + 1}) n (structureSheaf (point k)) w)
    (hy : IsTensorWith x (SSet.const ((underlyingPullback (toPoint _)).app _ w) : Δ[0] ⟶ QCoh _)
      (SSet.const y)) :
    ∃ (B : (QCoh (squareRootGerbe L).deRham : SSet.{u + 1}) _⦋0⦌)
      (η : hoObj y ⟶ (sheafPullback (deRhamMap ρ)).obj (hoObj B)),
      (sheafPullback (deRhamMap ρ)).IsUniversalArrowTo η := by
  obtain ⟨I, a, hsm, hlift, ha⟩ := exists_smooth_gerbeCharts hG C L
  have hval := (he.1.untwisted_pullback (𝟙 _) c hx hw hy).2.2.2
  rw [Prestack.underlyingPullback_id] at hval
  obtain ⟨B₀, u, hu⟩ := exists_isUniversalArrow_deRhamMap_of_charts (squareRootGerbe L) a ha hsm
    (fun i b hb => by
      have := hsm i
      obtain ⟨c, m, n', huniv, hn, hc⟩ :=
        exists_smooth_coproduct_squareRootGerbe_bunStack L (hlift i) b
      exact ⟨c, m, n', hc, hn, huniv⟩) (𝟙 _) ρ hval
  have := (isStableCategory_qcoh (squareRootGerbe L).deRham).quasicategory
  have := (isStableCategory_qcoh (schemePointsPrestack
    ((algSpec (CommRingCat.of k)).obj (op R))).deRham).quasicategory
  obtain ⟨B, η, -, hη⟩ := IsUniversalArrow.exists_of_isShift (isStableCategory_qcoh _)
    (isStableCategory_qcoh _) (Prestack.preservesSmallColimits_underlyingPullback_field _) hu
      (isShift_of_isTensorWith hw hy hx)
  refine ⟨B, Truncated.HomotopyCategory.homMk η.toTruncated, fun W => ?_⟩
  obtain ⟨v, rfl⟩ := Truncated.HomotopyCategory.mk_surjective W
  exact hη.bijective_homMk v

end MainEquivalence.VacuumUnique

end
