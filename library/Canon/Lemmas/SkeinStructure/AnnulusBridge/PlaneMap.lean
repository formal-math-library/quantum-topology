/-
The framed skein of a three-manifold placed over a plane region.
-/
import Canon.Lemmas.SkeinStructure.AnnulusBridge.PlaneLinks

/-!
# The map of skeins of a placement

Given the framing and circle relations for placed bands, a placement over a plane region induces
a linear map from the framed skein at `a = v⁻¹` to the framed Homfly skein of the region.

## Main results

* `SkeinStructure.BandBridge.exists_planeMap_of`: the linear map.
-/

noncomputable section

namespace SkeinStructure.BandBridge

open Set Function Homfly Skein
open scoped ContDiff Manifold

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

variable {R : Type*} [CommRing R] {F : Set ℂ} {v : Rˣ} {z δ : R}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {j : M → R3}

/-- The linear map of a placement, given its framing and circle relations. -/
theorem exists_planeMap_of (hj : IsPlacement F o j)
    (htwist : ∀ (n : ℕ) (b : Fin n → ℝ × ℝ → M) (k : Fin n) (c : ℝ × ℝ → M)
      (hb : IsBandFamily I b) (hc : IsBandFamily I (Function.update b k c)),
      IsFramingTwistAt o b k c →
      linkValue hj v z (OrientedLinkClass.mk (Function.update b k c) hc) =
        (↑v⁻¹ : R) • linkValue hj v z (OrientedLinkClass.mk b hb))
    (hcircle : ∀ (n : ℕ) (b : Fin n → ℝ × ℝ → M) (φ : R3 → M)
      (hb : IsBandFamily I b) (hb' : IsBandFamily I (Fin.append b (circleBand φ))),
      IsOrientedBall o φ → Disjoint (φ '' standardBall) (bandSet b) →
      linkValue hj v z (OrientedLinkClass.mk (Fin.append b (circleBand φ)) hb') =
        δ • linkValue hj v z (OrientedLinkClass.mk b hb)) :
    ∃ L : FramedSkein o (↑v⁻¹ : R) z δ →ₗ[R] ClosedSkein F 1 v z,
      ∀ (n : ℕ) (b : Fin n → ℝ × ℝ → M) (hb : IsBandFamily I b),
        L (FramedSkein.mk o _ z δ b hb) =
          bandValue F v z (fun i p => j (b i p)) (hj.isBandsIn hb) :=
  ⟨FramedSkein.lift (linkValue hj v z)
    (fun _ _ _ _ _ hp hm hz h => linkValue_triple hj hp hm hz h) htwist hcircle,
    fun _ b hb => (FramedSkein.lift_mk _ _ _ _ b hb).trans (linkValue_mk hj b hb)⟩

end SkeinStructure.BandBridge
