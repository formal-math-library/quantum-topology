/-
The distance of static couplings.
-/
import Canon.Lemmas.FloerAnalysis.SquareStrip.CutNorms
import Canon.Lemmas.SeibergWitten.VortexSurface.BoundedCouplings
import Canon.Lemmas.SeibergWitten.VortexSurface.RestOperators

/-!
# The distance of static couplings

A static coupling is a bounded operator from functions on an interval to fields on a manifold. It is
given by its values on smooth functions on a strip. So two static couplings are near as operators if
these values are near.

## Main results

* `SeibergWitten.VortexSurface.norm_sub_comp_le_of_isPlanePath`: **the distance** of static maps.
* `SeibergWitten.VortexSurface.norm_sub_eq_pathMean`: the distance of their values.
* `SeibergWitten.VortexSurface.WideCurve.IsWide.isPlaneTest_of_isStripTest`: smooth functions on a
  wide strip, after a cutoff.
-/

open FloerAnalysis Manifold MeasureTheory FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot
open SeibergWitten.DiscSurface Set
open scoped ContDiff RealInnerProductSpace
open private norm_le_norm_compLpL from Canon.Lemmas.SeibergWitten.VortexSurface.BoundedCouplings

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface

variable {g : ℕ} {Z : StripSize g}

/-- **Static maps which are near** on the paths of smooth functions on a strip. -/
theorem norm_sub_comp_le_of_isPlanePath {H H' : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] {L : H →L[ℝ] H'}
    {n : IntervalFunctions g Z.α Z.β →L[ℝ] H} {k : IntervalFunctions g Z.α Z.β →L[ℝ] H'} {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ (a : ℂ → EuclideanSpace ℂ (Fin g))
      (x : SquarePaths (IntervalFunctions g Z.α Z.β)), IsStripTest Z.α Z.β a → IsPlanePath a x →
        ‖k.compLpL 2 volume (dilatedPath Z.c_pos x) -
          L.compLpL 2 volume (n.compLpL 2 volume (dilatedPath Z.c_pos x))‖ ≤ C * ‖x‖) :
    ‖k - L ∘L n‖ ≤ C := by
  refine (norm_le_norm_compLpL _).trans (ContinuousLinearMap.opNorm_le_bound _ hC ?_)
  refine ((dilatedPath Z.c_pos).surjective.denseRange.dense_image (dilatedPath Z.c_pos).continuous
    dense_stripPath).induction (P := fun x => ‖(k - L ∘L n).compLpL 2 volume x‖ ≤ C * ‖x‖) ?_
      (isClosed_le (by fun_prop) (by fun_prop))
  rintro _ ⟨x, ⟨a, ha, hx⟩, rfl⟩
  have h1 : L.compLpL 2 volume (n.compLpL 2 volume (dilatedPath Z.c_pos x)) =
      (L ∘L n).compLpL 2 volume (dilatedPath Z.c_pos x) := by
    refine Lp.ext ?_
    filter_upwards [L.coeFn_compLpL (p := 2) (n.compLpL 2 volume (dilatedPath Z.c_pos x)),
      n.coeFn_compLpL (p := 2) (dilatedPath Z.c_pos x),
      (L ∘L n).coeFn_compLpL (p := 2) (dilatedPath Z.c_pos x)] with t h1 h2 h3
    rw [h1, h2, h3]
    rfl
  rw [sub_compLpL, ← h1, LinearIsometryEquiv.norm_map]
  exact h a x ha hx

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- The distance of two test fields, as paths. -/
theorem norm_sub_eq_pathMean [CompactSpace Y]
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ι : (ℝ → Y → SpinorPair) → SquarePaths H}
    (hι : ∀ V W, IsTestField univ V → IsTestField univ W →
      ⟪ι V, ι W⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, W p.1 p.2⟫ ∂(volume.prod (frameVolume e)))
    {V W : ℝ → Y → SpinorPair} (hV : IsTestField univ V) (hW : IsTestField univ W) :
    ‖ι V - ι W‖ = pathMean e fun t y => V t y - W t y := by
  have h1 := map_add_smul_of_inner he hι hV hW (-1)
  simp only [neg_smul, one_smul, ← sub_eq_add_neg] at h1
  rw [← h1, norm_eq_pathMean_of_inner hι (hV.sub hW)]

/-- Smooth functions on a wide strip, after a cutoff behind the edges. -/
theorem WideCurve.IsWide.isPlaneTest_of_isStripTest
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (y : Y) → TangentSpace (𝓡 3) y} {X : WideCurve Y g}
    (hX : X.IsWide he u Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q') {η : Fin g → ℝ → ℝ}
    {τ : ℂ → ℝ} (hη : IsEdgeCutoff Z.p₁ Z.q η) (hτ : ContDiff ℝ ∞ τ)
    (hτ1 : ∀ z, τ z ∈ Icc (0 : ℝ) 1) (hτZ : Disjoint (tsupport τ) X.Z)
    {a : ℂ → EuclideanSpace ℂ (Fin g)} {x : SquarePaths (IntervalFunctions g Z.α Z.β)}
    (ha : IsStripTest Z.α Z.β a) (hx : IsPlanePath a x) :
    (∀ j, IsPlaneTest (stripPart Z.r X.Z Z.q' j) fun z => cutStrip η τ a z j) ∧
      Continuous (cutStrip η τ a) ∧ √(∫ z, ‖cutStrip η τ a z‖ ^ 2) ≤ ‖x‖ := by
  have hr := Z.r_pos
  have h1 (j : Fin g) (s : ℝ) (hs : s ∉ Icc (Z.q' j false - Z.r / 2) (Z.q' j true + Z.r / 2)) :
      η j s = 0 := hη.eq_zero fun h1 => hs ⟨by linarith [(hX.hasBarriers.left j).2.1, h1.1],
        by linarith [(hX.hasBarriers.right j).2.2.1, h1.2]⟩
  have h2 := isPlaneTest_cutStrip (a := a) hr hη.contDiff h1 hτ hτZ ha.contDiff
    ha.hasCompactSupport
  have h3 := (WideCurve.contDiff_of_isPlaneTest h2).continuous
  refine ⟨h2, h3, Real.sqrt_le_left (norm_nonneg x) |>.2 (hx.integral_norm_cutStrip_sq_le
    hη.mem_Icc (fun j s hs => h1 j s fun h => hs ?_) hτ1 h3
      (WideCurve.hasCompactSupport_of_isPlaneTest h2))⟩
  exact ⟨by linarith [(hX.hasBarriers.left j).1, h.1],
    by linarith [(hX.hasBarriers.right j).2.2.2, h.2]⟩

end SeibergWitten.VortexSurface
