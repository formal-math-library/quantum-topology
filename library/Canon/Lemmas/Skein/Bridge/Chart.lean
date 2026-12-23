/-
The chart of the thin ribbons of an oriented coordinate ball.
-/
import Canon.Lemmas.Skein.Bridge.ChartHeight
import Canon.Lemmas.Skein.Bridge.ChartMap
import Canon.Lemmas.Manifold3.FlatCrossing
import Canon.Lemmas.Skein.TwistSurgery
import Canon.Skein.TangleRelations

/-!
# The chart of the thin ribbons

In the box of half-side `5 / 2` of an oriented coordinate ball `φ` the three standard pictures of
upright ribbons of half-width `w / 4` (the crossing and its two smoothings) are the standard
pictures of ribbons of another oriented coordinate ball `ψ`: the composite of `φ` with a self-map
of `ℝ³` which moves the heights towards the middle lines of the ribbons and then squeezes the
standard ball onto the box, coordinate by coordinate.

## Main results

* `Skein.Bridge.exists_thinMap`: the self-map of `ℝ³`.
* `Skein.Bridge.exists_thinRibbonChart`: the chart `ψ`.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein

open KauffmanSphere

namespace Bridge

/-- **The maps of the thin ribbons.**  There is an increasing function `k` of the line, the identity
on `[-2, 2]` and linear near `± 3`, such that for `0 < w ≤ 1` there is a smooth injective self-map
`Θ` of `ℝ³` with positive Jacobian determinant which maps the standard ball into the box of
half-side `5 / 2` and each of the three standard pictures of ribbons in the standard ball onto the
picture of the ribbons of half-width `w / 4` in the box; along the two ribbons of the crossing it
changes the lengthwise coordinate by `k`. -/
theorem exists_thinMap :
    ∃ k : ℝ → ℝ, ContDiff ℝ ∞ k ∧ (∀ x, 0 < deriv k x) ∧ (∀ x, |x| ≤ 2 → k x = x) ∧
      (∀ x, 14 / 5 ≤ |x| → k x = 5 / 6 * x) ∧
      ∀ {w : ℝ}, 0 < w → w ≤ 1 → ∃ Θ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
        ContDiff ℝ ∞ Θ ∧
        (∀ p, 0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
          fun j => fderiv ℝ Θ p (EuclideanSpace.single j (1 : ℝ))) ∧
        Injective Θ ∧ MapsTo Θ standardBall crossBox ∧
        (∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
          Θ (overRibbon (x, s)) = !₂[k x, 0, hill (k x) + w * s / 4]) ∧
        (∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
          Θ (underRibbon (y, s)) = !₂[0, k y, -hill (k y) + w * s / 4]) ∧
        Θ '' (ribbonCrossing ∩ standardBall) = thinCrossing w ∩ crossBox ∧
        Θ '' (ribbonASmoothing ∩ standardBall) = thinRibbon w zeroArcs ∩ crossBox ∧
        Θ '' (ribbonBSmoothing ∩ standardBall) = thinRibbon w inftyArcs ∩ crossBox := by
  obtain ⟨k, hk, hk', h2, h3⟩ := exists_squeeze
  refine ⟨k, hk, hk', h2, h3, fun {w} hw hw1 => ?_⟩
  obtain ⟨ζ, hζ, hζ', hmono, hbd, hover, hunder, hflat⟩ := exists_thinHeight hw hw1
  refine ⟨thinMap k ζ, contDiff_thinMap hk hζ, fun p => ?_,
    injective_thinMap (strictMono_of_deriv_pos hk').injective hmono, mapsTo_thinMap hk' h3 hbd,
    fun x _ s hs => thinMap_overRibbon hk' h2 hw hw1 hover (abs_le.2 hs),
    fun y _ s hs => thinMap_underRibbon hk' h2 hw hw1 hunder (abs_le.2 hs),
    image_thinMap_ribbonCrossing hk' h2 h3 hk.continuous hw hw1 hbd hover hunder,
    image_thinMap_ribbonASmoothing hk' h2 h3 hk.continuous hw hw1 hbd hflat,
    image_thinMap_ribbonBSmoothing hk' h2 h3 hk.continuous hw hw1 hbd hflat⟩
  rw [det_fderiv_thinMap hk hζ]
  exact mul_pos (mul_pos (hk' _) (hk' _)) (mul_pos (hk' _) (hζ' p))

end Bridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M]

/-- The charts of the thin ribbons: in the box of half-side `5 / 2` of an oriented ball `φ`, the
standard pictures of ribbons of half-width `w / 4` are the standard pictures of an oriented ball
`ψ`; along the two axes `ψ` is `φ` with the lengthwise coordinate changed by an increasing function
`k`, which does not depend on `w`, is the identity on `[-2, 2]` and is linear near `± 3`. -/
theorem Bridge.exists_thinRibbonChart {o : Manifold.Orientation J M}
    {φ : EuclideanSpace ℝ (Fin 3) → M} (hφ : IsOrientedBall o φ) :
    ∃ k : ℝ → ℝ, ContDiff ℝ ∞ k ∧ (∀ x, 0 < deriv k x) ∧ (∀ x, |x| ≤ 2 → k x = x) ∧
      (∀ x, 14 / 5 ≤ |x| → k x = 5 / 6 * x) ∧
      ∀ {w : ℝ}, 0 < w → w ≤ 1 → ∃ ψ : EuclideanSpace ℝ (Fin 3) → M, IsOrientedBall o ψ ∧
        (∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
          ψ (overRibbon (x, s)) = φ !₂[k x, 0, hill (k x) + w * s / 4]) ∧
        (∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
          ψ (underRibbon (y, s)) = φ !₂[0, k y, -hill (k y) + w * s / 4]) ∧
        ψ '' standardBall ⊆ φ '' crossBox ∧
        ψ '' (ribbonCrossing ∩ standardBall) = φ '' (thinCrossing w ∩ crossBox) ∧
        ψ '' (ribbonASmoothing ∩ standardBall) = φ '' (thinRibbon w zeroArcs ∩ crossBox) ∧
        ψ '' (ribbonBSmoothing ∩ standardBall) = φ '' (thinRibbon w inftyArcs ∩ crossBox) := by
  obtain ⟨k, hk, hk', h2, h3, h⟩ := Bridge.exists_thinMap
  refine ⟨k, hk, hk', h2, h3, fun {w} hw hw1 => ?_⟩
  obtain ⟨Θ, hΘ, hdet, hinj, hmaps, hover, hunder, hX, hA, hB⟩ := h hw hw1
  have hbox : crossBox ⊆ standardBall := fun p hp i => (hp i).trans (by norm_num)
  have hΘball : IsOrientedBall (Manifold.Orientation.euclidean 3) Θ :=
    ⟨hΘ.contMDiff, fun p => Manifold.Orientation.euclidean_preservesAt_iff_det_pos.2 (hdet p),
      hinj.injOn⟩
  refine ⟨fun p => φ (Θ p), hφ.comp_euclidean hΘball (hmaps.image_subset.trans hbox),
    fun x hx s hs => congrArg φ (hover x hx s hs), fun y hy s hs => congrArg φ (hunder y hy s hs),
    ?_, ?_, ?_, ?_⟩
  · rw [← image_image φ Θ]
    exact image_mono hmaps.image_subset
  · rw [← image_image φ Θ, hX]
  · rw [← image_image φ Θ, hA]
  · rw [← image_image φ Θ, hB]

end Skein
