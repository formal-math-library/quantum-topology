/-
The framed skein of a placed manifold, and of the annulus, in the skein of a plane region.
-/
import Canon.Lemmas.SkeinStructure.AnnulusBridge.Annulus
import Canon.Lemmas.SkeinStructure.AnnulusBridge.Circle
import Canon.Lemmas.SkeinStructure.AnnulusBridge.PlaneMap
import Canon.Lemmas.SkeinStructure.AnnulusBridge.Twist

/-!
# From bands to diagrams over a plane region

A placement over a plane region induces a linear map from the framed skein at `a = v⁻¹` to the
framed Homfly skein of the region when the circle has the value `δ` with `δ z = v⁻¹ - v` and `z`
is invertible.  For the annulus it sends the closure of a word to the closure of its braid.

## Main results

* `SkeinStructure.BandBridge.exists_planeMap`: the map of a placement.
* `SkeinStructure.BandBridge.exists_annulusMap`: the annulus.
-/

noncomputable section

namespace SkeinStructure.BandBridge

open Set Function Homfly Skein
open Braid (BraidGroup)
open scoped ContDiff Manifold

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

variable {R : Type*} [CommRing R] {F : Set ℂ} {v : Rˣ} {z δ : R}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {j : M → R3}

/-- **The map of skeins of a placement.** -/
theorem exists_planeMap (hj : IsPlacement F o j) (hz : IsUnit z)
    (hδ : δ * z = (↑v⁻¹ : R) - v) :
    ∃ L : FramedSkein o (↑v⁻¹ : R) z δ →ₗ[R] ClosedSkein F 1 v z,
      ∀ (n : ℕ) (b : Fin n → ℝ × ℝ → M) (hb : IsBandFamily I b),
        L (FramedSkein.mk o _ z δ b hb) =
          bandValue F v z (fun i p => j (b i p)) (hj.isBandsIn hb) :=
  exists_planeMap_of hj (fun _ _ _ _ hb hc h => linkValue_twist hj hb hc h)
    fun _ _ _ hb hb' hφ hd => linkValue_circle hj hz hδ hb hb' hφ hd

/-- The thickened annulus is placed over the planar annulus. -/
theorem isPlacement_annulusPlane :
    IsPlacement Annulus.region (thickenedOrientation annulusOrientation) annulusPlane :=
  ⟨contMDiff_annulusPlane, injective_annulusPlane, preserves_annulusPlane,
    range_subset_iff.2 annulusPlane_mem_thickening⟩

variable {K : Type*} [Field K]

/-- The value `(v⁻¹ - v) / (s - s⁻¹)` of the circle, cleared of its denominator. -/
theorem circle_value_mul (v : Kˣ) {s : Kˣ} (hs : (s : K) - ↑s⁻¹ ≠ 0) :
    ((↑v⁻¹ : K) - v) / ((s : K) - ↑s⁻¹) * ((s : K) - ↑s⁻¹) = (↑v⁻¹ : K) - v :=
  div_mul_cancel₀ _ hs

/-- **The map of the skein of the annulus** which takes the closure of a word to the closure of
its braid. -/
theorem exists_annulusMap (v : Kˣ) {s : Kˣ} (hs : (s : K) - ↑s⁻¹ ≠ 0) :
    ∃ L : FramedAnnulus.AnnulusAlgebra v s →ₗ[K] ClosedSkein Annulus.region 1 v ((s : K) - ↑s⁻¹),
      ∀ (n : ℕ) (w : List (Fin (n - 1) × Bool)), L (FramedAnnulus.closure _ _ _ w) =
        Annulus.braidClosure 1 v _ (BraidGroup.mk n (FreeGroup.mk w)) := by
  obtain ⟨L, hL⟩ := exists_planeMap isPlacement_annulusPlane (isUnit_iff_ne_zero.2 hs)
    (circle_value_mul v hs)
  exact ⟨L, fun n w =>
    (hL _ _ (FramedAnnulus.isBandFamily_braidBands w)).trans
      (bandValue_annulusPlane_braidBands w _)⟩

end SkeinStructure.BandBridge
