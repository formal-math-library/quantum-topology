/-
The pushed-in curve `Φ₄` and a loop around the right hole are linked in Euclidean 3-space.
-/
import Canon.Lemmas.Analysis.GaussLinking.TiltedCircle
import Canon.Skein.TwicePuncturedDisc.PhiFour
import Canon.Lemmas.Skein.TwicePuncturedDisc.SideBand
import Canon.Lemmas.Skein.TwicePuncturedDiscSpace

/-!
# The curve `Φ₄` is linked with the loop around the right hole

The curve `Φ₄`, pushed into the thickened twice-punctured disc, is a tilted circle about the
left hole.  Inserted next to a loop around the right hole it passes above the loop on one side
of the horizontal axis and below it on the other side: in Euclidean 3-space the two knots form a
Hopf link.  This file computes the total linking integral of the two bands, `8π`, and from it
the value of the linking functional of `ℝ³` at twelfth roots of unity.

The loop around the right hole is `Skein.TwicePuncturedDisc.sideBand`, over a circle which the
shrinking `Skein.TwicePuncturedDisc.phiFourShrink` moves only vertically.

## Main definitions and results

* `Skein.TwicePuncturedDisc.phiFourPair`, `isBandFamily_phiFourPair`: the shrunk loop together
  with the pushed-in curve.
* `Skein.TwicePuncturedDisc.totalLinkingIntegral_phiFourPair`: the total linking integral `8π`.
* `Skein.TwicePuncturedDisc.linkingFunctional_mk_phiFourPair`: the value of the linking
  functional.
-/

open scoped Manifold ContDiff
open Set Real Function TopologicalSpace GaussLinking

noncomputable section

namespace Skein.TwicePuncturedDisc

/-! ### The shrunk loop and the pushed-in curve -/

/-- The height of a point of the band of the pushed-in curve. -/
theorem phiFourBand_snd (t s : ℝ) : (phiFourBand (t, s)).2 = 2 * sin (2 * π * t) + 1 / 4 * s :=
  rfl

/-- The shrunk band of the loop around the right hole together with the band of the pushed-in
curve `Φ₄`. -/
def phiFourPair : Fin (1 + 1) → ℝ × ℝ → Opens.interior twicePuncturedDisc × ℝ :=
  Fin.append (fun _ : Fin 1 => fun p => phiFourShrink (sideBand p)) fun _ : Fin 1 => phiFourBand

/-- The set swept out by the two bands: the image of the loop under the shrinking, and the
pushed-in curve. -/
theorem bandSet_phiFourPair :
    bandSet phiFourPair = phiFourShrink '' bandSet (fun _ : Fin 1 => sideBand) ∪
      bandSet fun _ : Fin 1 => phiFourBand := by
  rw [phiFourPair, bandSet_append, bandSet_comp]

/-- The shrunk loop and the pushed-in curve form a family of bands. -/
theorem isBandFamily_phiFourPair :
    IsBandFamily (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, ℝ)) phiFourPair := by
  refine (isBandFamily_sideBand.comp_of_preserves contMDiff_phiFourShrink
    injective_phiFourShrink preserves_phiFourShrink).append isBandFamily_phiFourBand ?_
  rw [bandSet_comp]
  exact disjoint_range_phiFourShrink.mono_left (image_subset_range _ _)

/-! ### The two bands in Euclidean 3-space -/

/-- In `ℝ³` the edges of the shrunk band of the loop around the right hole are level circles. -/
theorem edgeCurve_phiFourPair_left (ε : ℝ) :
    edgeCurve (fun i p => toSpace (phiFourPair i p)) (Fin.castAdd 1 0) ε =
      tiltedCircle 2 (7 / 4) 0 (heightSquash (1, 1 / 4 * ε)) := by
  funext s
  simp only [edgeCurve, phiFourPair, Fin.append_left, coords3_toSpace,
    coe_phiFourShrink_sideBand_fst, phiFourShrink_sideBand_snd, tiltedCircle, zero_mul, zero_add]
  rfl

/-- In `ℝ³` the edges of the band of the pushed-in curve are tilted circles. -/
theorem edgeCurve_phiFourPair_right (ε : ℝ) :
    edgeCurve (fun i p => toSpace (phiFourPair i p)) (Fin.natAdd 1 0) ε =
      tiltedCircle (-3 / 2) (39 / 16) 2 (1 / 4 * ε) := by
  funext s
  simp only [edgeCurve, phiFourPair, Fin.append_right, coords3_toSpace, coe_phiFourBand_fst,
    phiFourBand_snd, tiltedCircle]
  rfl

/-- The height of the meeting points of the circle of radius `39 / 16` about `(-3 / 2, 0)` and
the circle of radius `7 / 4` about `(2, 0)`, which meet at `(1185 / 1792, ± crossingHeight)`. -/
def crossingHeight : ℝ := √(4079295 / 3211264)

/-- The square of the height of the meeting points. -/
theorem crossingHeight_sq : crossingHeight ^ 2 = 4079295 / 3211264 :=
  sq_sqrt (by norm_num)

/-- The meeting points lie at a distance larger than `39 / 64` from the horizontal axis. -/
theorem lt_crossingHeight : 39 / 64 < crossingHeight :=
  lt_sqrt_of_sq_lt (by norm_num)

/-- The Gauss linking integral of an edge of the band of the pushed-in curve and an edge of the
shrunk band of the loop around the right hole is `4π`, and the two edges do not meet. -/
theorem gaussLinking_phiFourPair_edges {h₁ h₂ : ℝ} (h : |h₁ - h₂| < 1 / 2) :
    gaussLinking 1 (tiltedCircle (-3 / 2) (39 / 16) 2 h₁) (tiltedCircle 2 (7 / 4) 0 h₂) =
        4 * π ∧
      ∀ s t, tiltedCircle (-3 / 2) (39 / 16) 2 h₁ s ≠ tiltedCircle 2 (7 / 4) 0 h₂ t := by
  have hy := crossingHeight_sq
  have hlt := lt_crossingHeight
  have hA1 : (1291 / 1456 : ℝ) ^ 2 + (16 / 39 * crossingHeight) ^ 2 = 1 := by
    rw [mul_pow, hy]
    norm_num
  have hB1 : (-2399 / 3136 : ℝ) ^ 2 + (4 / 7 * crossingHeight) ^ 2 = 1 := by
    rw [mul_pow, hy]
    norm_num
  have hx : (-3 / 2 : ℝ) + 39 / 16 * (1291 / 1456) = 2 + 7 / 4 * (-2399 / 3136) := by norm_num
  have hy' : (39 / 16 : ℝ) * (16 / 39 * crossingHeight) = 7 / 4 * (4 / 7 * crossingHeight) := by
    ring
  have hk : |h₁ - h₂| < 2 * (16 / 39 * crossingHeight) := by linarith
  exact ⟨gaussLinking_tiltedCircle (by norm_num) (by norm_num) (by norm_num) hA1 hB1
      (by linarith) (by linarith) hx hy' hk,
    tiltedCircle_ne (by norm_num) (by norm_num) (by norm_num) hA1 hB1 hx hy' hk⟩

/-- **The shrunk loop around the right hole and the pushed-in curve `Φ₄` are linked once**: in
`ℝ³` the total linking integral of their two bands is `8π`.  Each band is untwisted, and each
edge of the one has Gauss linking integral `4π` with each edge of the other. -/
theorem totalLinkingIntegral_phiFourPair :
    totalLinkingIntegral (fun i p => toSpace (phiFourPair i p)) = 4 * π * ((2 : ℤ) : ℝ) := by
  obtain ⟨hr0, hr1, hrneg⟩ := heightSquash_one_quarter
  unfold totalLinkingIntegral
  simp only [Fin.sum_univ_add, Fin.sum_univ_one, edgeCurve_phiFourPair_left,
    edgeCurve_phiFourPair_right]
  have e1 : gaussLinking 1 (tiltedCircle 2 (7 / 4) 0 (heightSquash (1, 1 / 4 * 1)))
      (tiltedCircle 2 (7 / 4) 0 (heightSquash (1, 1 / 4 * -1))) = 0 := by
    have e : heightSquash (1, 1 / 4 * 1) =
        heightSquash (1, 1 / 4 * -1) + 2 * heightSquash (1, 1 / 4 * 1) := by rw [hrneg]; ring
    rw [e]
    exact gaussLinking_tiltedCircle_add (by norm_num) (by linarith)
  have e2 : gaussLinking 1 (tiltedCircle 2 (7 / 4) 0 (heightSquash (1, 1 / 4 * 1)))
      (tiltedCircle (-3 / 2) (39 / 16) 2 (1 / 4 * -1)) = 4 * π := by
    obtain ⟨h1, h2⟩ := gaussLinking_phiFourPair_edges (h₁ := 1 / 4 * -1)
      (h₂ := heightSquash (1, 1 / 4 * 1)) (by rw [abs_lt]; constructor <;> linarith)
    rw [← h1]
    exact (gaussLinking_symm zero_le_one ((contDiff_tiltedCircle _ _ _ _).of_le (by norm_num))
      ((contDiff_tiltedCircle _ _ _ _).of_le (by norm_num)) h2).symm
  have e3 : gaussLinking 1 (tiltedCircle (-3 / 2) (39 / 16) 2 (1 / 4 * 1))
      (tiltedCircle 2 (7 / 4) 0 (heightSquash (1, 1 / 4 * -1))) = 4 * π :=
    (gaussLinking_phiFourPair_edges (by rw [hrneg, abs_lt]; constructor <;> linarith)).1
  have e4 : gaussLinking 1 (tiltedCircle (-3 / 2) (39 / 16) 2 (1 / 4 * 1))
      (tiltedCircle (-3 / 2) (39 / 16) 2 (1 / 4 * -1)) = 0 := by
    have e : (1 / 4 * 1 : ℝ) = 1 / 4 * -1 + 1 / 2 := by norm_num
    rw [e]
    exact gaussLinking_tiltedCircle_add (by norm_num) (by norm_num)
  rw [e1, e2, e3, e4]
  push_cast
  ring

/-! ### The linking functional -/

/-- For `A ^ 12 = 1`, the linking functional of `ℝ³` takes the value `(-A² - A⁻²) ^ 2 * A ^ 6` of
a Hopf link of untwisted unknots on the class of the shrunk loop around the right hole together
with the pushed-in curve `Φ₄`. -/
theorem linkingFunctional_mk_phiFourPair (R : Type*) [CommRing R] (A : Rˣ) (hA : A ^ 12 = 1)
    {K : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Opens.interior twicePuncturedDisc × ℝ)}
    (hK : (K : Set (Opens.interior twicePuncturedDisc × ℝ)) = bandSet phiFourPair) :
    linkingFunctional R A hA
        (SkeinModule.map (thickenedOrientation orientation) (Manifold.Orientation.euclidean 3)
          R A toSpace (SkeinModule.mk (thickenedOrientation orientation) R A K)) =
      (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ 2 * (A : R) ^ 6 := by
  have hv : ((2 : ℤ) : ZMod 4).val = 2 := by decide
  have hκ : ((linkingUnit R A 1 : Rˣ) : R) = -(A : R) ^ 3 := by simp [linkingUnit]
  rw [linkingFunctional_map_toSpace_mk R A hA isBandFamily_phiFourPair hK
    totalLinkingIntegral_phiFourPair, hv, hκ]
  ring

end Skein.TwicePuncturedDisc
