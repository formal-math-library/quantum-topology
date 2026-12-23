/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Kauffman.SameSide
import Canon.Lemmas.Skein.BandFamilyMap
import Canon.Lemmas.Skein.GridAnalysis
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# From a plateau crossing to the standard crossing

Let `F` be a framed link of `ℝ³`, given by curves and a normal field, which near a crossing of
its vertical projection consists of two straight horizontal pieces at the heights `z₀ + η₀` and
`z₀ - η₀`, along the two coordinate directions of the plane and with horizontal field: a
*plateau crossing*.  The bands of small half-width `w` along `F` are then two flat strips over a
square around the crossing.  This file moves these thin bands, by an isotopy of bands, into
standard position at the crossing (`Skein.KauffmanSphere.IsStandardCrossing`) for the chart
`boxChart (x₀, z₀) (4 w) η₀`, without changing the vertical projection of the cores.

The isotopy is a family of diffeomorphisms of `ℝ³` which keep every vertical line and are affine
and increasing on it.  In the coordinates `(x, y, z)` of the chart the map of parameter `u` is
`(x, y, z) ↦ (x, y, (1 - u + u m) z + u (T - S) / 2)` with `T = plateauTop x y`,
`S = plateauTop y x` and `m = (T + S) / 2`.  Here `plateauTop x y` is a number of `[0, 1]` equal
to `hill x` for `|y| ≤ 1 / 4`, and `T + S > 0` everywhere.  So the map of parameter `1` sends the
plane `z = 1` to the height `T`, which is the height `hill x` of the upper band of the standard
crossing over the strip `|y| ≤ 1 / 4`, and the plane `z = -1` to the height `-S`, which is the
height `-hill y` of the lower band over the strip `|x| ≤ 1 / 4`.  The slope `1 - u + u m` is
positive for `u` in `[0, 1]`, which gives an explicit smooth inverse.

## Main definitions

* `Skein.KauffmanSphere.plateauTop`: the height function `T`.
* `Skein.KauffmanSphere.plateauMap`, `Skein.KauffmanSphere.plateauInv`: the vertical maps, in
  the coordinates of `ℝ³`, and their inverses.

## Main results

* `Skein.KauffmanSphere.bandOfWidth_flat_of_plateau`: the thin bands are flat over the square.
* `Skein.KauffmanSphere.bandSet_plateauMap_inter_image`: inside the cubes of the chart the moved
  bands are the standard crossing.
* `Skein.KauffmanSphere.exists_pos_isStandardCrossing_plateauMap`: the thin bands of a framed
  link with a plateau crossing are moved by a vertical map to a family of bands in standard
  position at the crossing.
* `Skein.KauffmanSphere.exists_isStandardCrossing_of_plateau`: a framed link with a plateau
  crossing has the class of a family of bands in standard position at the crossing.
-/

open scoped Manifold ContDiff

open Diagram

noncomputable section

namespace Skein

namespace KauffmanSphere

/-- A smooth function with values in `[0, 1]` which vanishes exactly for `|y| ≤ 1 / 4`. -/
def plateauCut (y : ℝ) : ℝ :=
  Real.smoothTransition (y * y - 1 / 16)

/-- The cut-off function is smooth. -/
theorem contDiff_plateauCut : ContDiff ℝ ∞ plateauCut :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.mul contDiff_id).sub contDiff_const)

/-- The cut-off function is nonnegative. -/
theorem plateauCut_nonneg (y : ℝ) : 0 ≤ plateauCut y :=
  Real.smoothTransition.nonneg _

/-- The cut-off function is at most `1`. -/
theorem plateauCut_le_one (y : ℝ) : plateauCut y ≤ 1 :=
  Real.smoothTransition.le_one _

/-- The cut-off function vanishes for `|y| ≤ 1 / 4`. -/
theorem plateauCut_of_abs_le {y : ℝ} (h : |y| ≤ 1 / 4) : plateauCut y = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  have h1 := abs_le.1 h
  nlinarith [h1.1, h1.2]

/-- The cut-off function is positive for `1 / 4 < |y|`. -/
theorem plateauCut_pos {y : ℝ} (h : 1 / 4 < |y|) : 0 < plateauCut y := by
  refine Real.smoothTransition.pos_of_pos ?_
  have h1 : (1 / 4 : ℝ) * (1 / 4) < |y| * |y| := by nlinarith [abs_nonneg y]
  rw [abs_mul_abs_self] at h1
  linarith

/-- The height to which the vertical map carries the plane of chart height `1`: the hill in the
first variable wherever the second has absolute value at most `1 / 4`, and a larger number
elsewhere, positive where the second variable has absolute value more than `1 / 4`. -/
def plateauTop (x y : ℝ) : ℝ :=
  hill x + plateauCut y * (1 - hill x)

/-- The height function is smooth. -/
theorem contDiff_plateauTop : ContDiff ℝ ∞ fun p : ℝ × ℝ => plateauTop p.1 p.2 :=
  (contDiff_hill.comp contDiff_fst).add ((contDiff_plateauCut.comp contDiff_snd).mul
    (contDiff_const.sub (contDiff_hill.comp contDiff_fst)))

/-- Over the strip `|y| ≤ 1 / 4` the height is the hill. -/
theorem plateauTop_of_abs_le (x : ℝ) {y : ℝ} (h : |y| ≤ 1 / 4) : plateauTop x y = hill x := by
  simp [plateauTop, plateauCut_of_abs_le h]

/-- The height is at least the hill. -/
theorem hill_le_plateauTop (x y : ℝ) : hill x ≤ plateauTop x y := by
  have h1 := plateauCut_nonneg y
  have h2 := hill_le_one x
  unfold plateauTop
  nlinarith

/-- The height is at least the cut-off function. -/
theorem plateauCut_le_plateauTop (x y : ℝ) : plateauCut y ≤ plateauTop x y := by
  have h1 := plateauCut_le_one y
  have h2 := hill_nonneg x
  unfold plateauTop
  nlinarith

/-- The two heights are never both zero. -/
theorem plateauTop_add_pos (x y : ℝ) : 0 < plateauTop x y + plateauTop y x := by
  have h1 := hill_le_plateauTop x y
  have h2 := plateauCut_le_plateauTop y x
  have h3 := hill_nonneg x
  have h4 := plateauCut_nonneg x
  rcases lt_or_ge (|x|) 1 with h | h
  · have := hill_pos_iff.2 h
    linarith
  · have := plateauCut_pos (y := x) (by linarith)
    linarith

/-- The slope in the vertical direction of the vertical map over the point `q`, in the chart of
centre `q₀` and horizontal scale `ε`: the half sum of the two heights. -/
def plateauSlope (q₀ : E3) (ε : ℝ) (q : E3) : ℝ :=
  (plateauTop ((q 0 - q₀ 0) / ε) ((q 1 - q₀ 1) / ε) +
    plateauTop ((q 1 - q₀ 1) / ε) ((q 0 - q₀ 0) / ε)) / 2

/-- The shift in the vertical direction of the vertical map over the point `q`, in the chart of
centre `q₀` and horizontal scale `ε`: the half difference of the two heights. -/
def plateauShift (q₀ : E3) (ε : ℝ) (q : E3) : ℝ :=
  (plateauTop ((q 0 - q₀ 0) / ε) ((q 1 - q₀ 1) / ε) -
    plateauTop ((q 1 - q₀ 1) / ε) ((q 0 - q₀ 0) / ε)) / 2

/-- The coordinates of a point of `ℝ³` are smooth functions of it. -/
private theorem contDiff_apply (k : Fin 3) : ContDiff ℝ ∞ fun q : E3 => q k :=
  contDiff_piLp_apply 2

/-- The two chart coordinates of the vertical projection of a point depend smoothly on it. -/
theorem contDiff_plateauCoord (q₀ : E3) (ε : ℝ) (k l : Fin 3) :
    ContDiff ℝ ∞ fun q : E3 => (((q k - q₀ k) / ε, (q l - q₀ l) / ε) : ℝ × ℝ) :=
  (((contDiff_apply k).sub contDiff_const).div_const ε).prodMk
    (((contDiff_apply l).sub contDiff_const).div_const ε)

/-- The slope is a smooth function. -/
theorem contDiff_plateauSlope (q₀ : E3) (ε : ℝ) : ContDiff ℝ ∞ (plateauSlope q₀ ε) :=
  ((contDiff_plateauTop.comp (contDiff_plateauCoord q₀ ε 0 1)).add
    (contDiff_plateauTop.comp (contDiff_plateauCoord q₀ ε 1 0))).div_const 2

/-- The shift is a smooth function. -/
theorem contDiff_plateauShift (q₀ : E3) (ε : ℝ) : ContDiff ℝ ∞ (plateauShift q₀ ε) :=
  ((contDiff_plateauTop.comp (contDiff_plateauCoord q₀ ε 0 1)).sub
    (contDiff_plateauTop.comp (contDiff_plateauCoord q₀ ε 1 0))).div_const 2

/-- The slope is positive. -/
theorem plateauSlope_pos (q₀ : E3) (ε : ℝ) (q : E3) : 0 < plateauSlope q₀ ε q :=
  half_pos (plateauTop_add_pos _ _)

/-- The slope of the maps of the family is positive for parameters in `[0, 1]`. -/
theorem plateauSlope_family_pos (q₀ : E3) (ε : ℝ) (q : E3) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    0 < 1 - u + u * plateauSlope q₀ ε q := by
  have h := plateauSlope_pos q₀ ε q
  rcases hu.2.eq_or_lt with h1 | h1
  · rw [h1]
    linarith
  · have := mul_nonneg hu.1 h.le
    linarith

/-- The vertical map of parameter `u`, in the chart of centre `q₀`, horizontal scale `ε` and
vertical scale `η`: it keeps the first two coordinates of a point, and on each vertical line it
is the affine map which for `u = 1` sends the chart heights `1` and `-1` to the two heights
`plateauTop`, with the sign `-` for the second; for `u = 0` it is the identity. -/
def plateauMap (q₀ : E3) (ε η u : ℝ) (q : E3) : E3 :=
  !₂[q 0, q 1, q₀ 2 + (1 - u + u * plateauSlope q₀ ε q) * (q 2 - q₀ 2) +
    u * η * plateauShift q₀ ε q]

/-- The inverse of the vertical map of parameter `u`, for `u` in `[0, 1]`. -/
def plateauInv (q₀ : E3) (ε η u : ℝ) (q : E3) : E3 :=
  !₂[q 0, q 1, q₀ 2 + (q 2 - q₀ 2 - u * η * plateauShift q₀ ε q) /
    (1 - u + u * plateauSlope q₀ ε q)]

/-- The third coordinate of the image of a point under a vertical map. -/
theorem plateauMap_apply_two (q₀ : E3) (ε η u : ℝ) (q : E3) :
    plateauMap q₀ ε η u q 2 = q₀ 2 + (1 - u + u * plateauSlope q₀ ε q) * (q 2 - q₀ 2) +
      u * η * plateauShift q₀ ε q :=
  rfl

/-- The slope is the same over a point and over its image under a vertical map. -/
@[simp]
theorem plateauSlope_plateauMap (q₀ : E3) (ε η u : ℝ) (q : E3) :
    plateauSlope q₀ ε (plateauMap q₀ ε η u q) = plateauSlope q₀ ε q :=
  rfl

/-- The shift is the same over a point and over its image under a vertical map. -/
@[simp]
theorem plateauShift_plateauMap (q₀ : E3) (ε η u : ℝ) (q : E3) :
    plateauShift q₀ ε (plateauMap q₀ ε η u q) = plateauShift q₀ ε q :=
  rfl

/-- The vertical map of parameter `0` is the identity. -/
theorem plateauMap_zero (q₀ : E3) (ε η : ℝ) (q : E3) : plateauMap q₀ ε η 0 q = q := by
  ext k
  fin_cases k
  · rfl
  · rfl
  · simp [plateauMap_apply_two]

/-- The vertical maps depend smoothly on the parameter and the point. -/
theorem contDiff_plateauMap (q₀ : E3) (ε η : ℝ) :
    ContDiff ℝ ∞ fun p : ℝ × E3 => plateauMap q₀ ε η p.1 p.2 := by
  rw [contDiff_euclidean]
  intro k
  fin_cases k
  · have h : ContDiff ℝ ∞ fun p : ℝ × E3 => p.2 0 := (contDiff_apply 0).comp contDiff_snd
    exact h
  · have h : ContDiff ℝ ∞ fun p : ℝ × E3 => p.2 1 := (contDiff_apply 1).comp contDiff_snd
    exact h
  · have h1 : ContDiff ℝ ∞ fun p : ℝ × E3 => plateauSlope q₀ ε p.2 :=
      (contDiff_plateauSlope q₀ ε).comp contDiff_snd
    have h2 : ContDiff ℝ ∞ fun p : ℝ × E3 => plateauShift q₀ ε p.2 :=
      (contDiff_plateauShift q₀ ε).comp contDiff_snd
    have h3 : ContDiff ℝ ∞ fun p : ℝ × E3 => p.2 2 := (contDiff_apply 2).comp contDiff_snd
    exact (contDiff_const.add (((contDiff_const.sub contDiff_fst).add (contDiff_fst.mul h1)).mul
      (h3.sub contDiff_const))).add ((contDiff_fst.mul contDiff_const).mul h2)

/-- The inverse of a vertical map of parameter in `[0, 1]` is smooth. -/
theorem contDiff_plateauInv (q₀ : E3) (ε η : ℝ) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    ContDiff ℝ ∞ (plateauInv q₀ ε η u) := by
  rw [contDiff_euclidean]
  intro k
  fin_cases k
  · exact contDiff_apply 0
  · exact contDiff_apply 1
  · have h1 : ContDiff ℝ ∞ fun q : E3 => 1 - u + u * plateauSlope q₀ ε q :=
      contDiff_const.add (contDiff_const.mul (contDiff_plateauSlope q₀ ε))
    have h2 : ContDiff ℝ ∞ fun q : E3 => q 2 - q₀ 2 - u * η * plateauShift q₀ ε q :=
      ((contDiff_apply 2).sub contDiff_const).sub
        (contDiff_const.mul (contDiff_plateauShift q₀ ε))
    exact contDiff_const.add (h2.div h1 fun q => (plateauSlope_family_pos q₀ ε q hu).ne')

/-- The inverse of a vertical map undoes it. -/
theorem plateauInv_plateauMap (q₀ : E3) (ε η : ℝ) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (q : E3) :
    plateauInv q₀ ε η u (plateauMap q₀ ε η u q) = q := by
  have h := (plateauSlope_family_pos q₀ ε q hu).ne'
  ext k
  fin_cases k
  · rfl
  · rfl
  · show q₀ 2 + (plateauMap q₀ ε η u q 2 - q₀ 2 -
        u * η * plateauShift q₀ ε (plateauMap q₀ ε η u q)) /
          (1 - u + u * plateauSlope q₀ ε (plateauMap q₀ ε η u q)) = q 2
    rw [plateauSlope_plateauMap, plateauShift_plateauMap, plateauMap_apply_two]
    field_simp
    ring

/-- A vertical map undoes its inverse. -/
theorem plateauMap_plateauInv (q₀ : E3) (ε η : ℝ) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (q : E3) :
    plateauMap q₀ ε η u (plateauInv q₀ ε η u q) = q := by
  have h := (plateauSlope_family_pos q₀ ε q hu).ne'
  ext k
  fin_cases k
  · rfl
  · rfl
  · show q₀ 2 + (1 - u + u * plateauSlope q₀ ε (plateauInv q₀ ε η u q)) *
        (plateauInv q₀ ε η u q 2 - q₀ 2) +
          u * η * plateauShift q₀ ε (plateauInv q₀ ε η u q) = q 2
    have h1 : plateauSlope q₀ ε (plateauInv q₀ ε η u q) = plateauSlope q₀ ε q := rfl
    have h2 : plateauShift q₀ ε (plateauInv q₀ ε η u q) = plateauShift q₀ ε q := rfl
    have h3 : plateauInv q₀ ε η u q 2 = q₀ 2 + (q 2 - q₀ 2 - u * η * plateauShift q₀ ε q) /
        (1 - u + u * plateauSlope q₀ ε q) := rfl
    rw [h1, h2, h3]
    field_simp
    ring

/-- A vertical map of parameter in `[0, 1]` keeps the order of the points of a vertical line. -/
theorem plateauMap_lt_iff (q₀ : E3) (ε η : ℝ) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) {q q' : E3}
    (h0 : q 0 = q' 0) (h1 : q 1 = q' 1) :
    plateauMap q₀ ε η u q 2 < plateauMap q₀ ε η u q' 2 ↔ q 2 < q' 2 := by
  have h := plateauSlope_family_pos q₀ ε q hu
  have h2 : plateauSlope q₀ ε q' = plateauSlope q₀ ε q := by
    unfold plateauSlope
    rw [h0, h1]
  have h3 : plateauShift q₀ ε q' = plateauShift q₀ ε q := by
    unfold plateauShift
    rw [h0, h1]
  rw [plateauMap_apply_two, plateauMap_apply_two, h2, h3]
  constructor <;> intro h4 <;> nlinarith

/-- The vertical map of parameter `1` carries the points of chart height `1` over the strip of
half-width `1 / 4` around the first axis to the height of the hill. -/
theorem plateauMap_one_of_over (q₀ : E3) {ε : ℝ} (hε : 0 < ε) (η : ℝ) {q : E3}
    (h1 : |q 1 - q₀ 1| ≤ ε / 4) (h2 : q 2 = q₀ 2 + η) :
    plateauMap q₀ ε η 1 q = !₂[q 0, q 1, q₀ 2 + η * hill ((q 0 - q₀ 0) / ε)] := by
  have h3 : |(q 1 - q₀ 1) / ε| ≤ 1 / 4 := by
    rw [abs_div, abs_of_pos hε, div_le_iff₀ hε]
    linarith
  ext k
  fin_cases k
  · rfl
  · rfl
  · show plateauMap q₀ ε η 1 q 2 = q₀ 2 + η * hill ((q 0 - q₀ 0) / ε)
    rw [plateauMap_apply_two, plateauSlope, plateauShift, plateauTop_of_abs_le _ h3, h2]
    ring

/-- The vertical map of parameter `1` carries the points of chart height `-1` over the strip of
half-width `1 / 4` around the second axis to the depth of the hill. -/
theorem plateauMap_one_of_under (q₀ : E3) {ε : ℝ} (hε : 0 < ε) (η : ℝ) {q : E3}
    (h0 : |q 0 - q₀ 0| ≤ ε / 4) (h2 : q 2 = q₀ 2 - η) :
    plateauMap q₀ ε η 1 q = !₂[q 0, q 1, q₀ 2 - η * hill ((q 1 - q₀ 1) / ε)] := by
  have h3 : |(q 0 - q₀ 0) / ε| ≤ 1 / 4 := by
    rw [abs_div, abs_of_pos hε, div_le_iff₀ hε]
    linarith
  ext k
  fin_cases k
  · rfl
  · rfl
  · show plateauMap q₀ ε η 1 q 2 = q₀ 2 - η * hill ((q 1 - q₀ 1) / ε)
    rw [plateauMap_apply_two, plateauSlope, plateauShift, plateauTop_of_abs_le _ h3, h2]
    ring

/-- The field of a framed link is bounded. -/
theorem exists_norm_framing_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}
    (F : Knot.FramedLink V n) : ∃ M : ℝ, 0 ≤ M ∧ ∀ i θ, ‖F.framing i θ‖ ≤ M := by
  have h : ∀ i, ∃ C : ℝ, ∀ θ, ‖F.framing i θ‖ ≤ C := fun i => by
    obtain ⟨C, hC⟩ := (Function.Periodic.isBounded_of_continuous (F.periodic_framing i)
      Real.two_pi_pos.ne' (F.contDiff_framing i).continuous).exists_norm_le
    exact ⟨C, fun θ => hC _ (Set.mem_range_self θ)⟩
  choose C hC using h
  exact ⟨∑ i, |C i|, Finset.sum_nonneg fun i _ => abs_nonneg _, fun i θ => (hC i θ).trans
    ((le_abs_self _).trans
      (Finset.single_le_sum (fun j _ => abs_nonneg (C j)) (Finset.mem_univ i)))⟩

/-- The thin bands of a framed link with a plateau crossing are flat over the square of the
crossing: a point of the bands of half-width `w` whose vertical projection lies in the square of
half-side `w * R` lies on the upper plateau, at distance at most `w` from the first axis, or on
the lower plateau, at distance at most `w` from the second axis. -/
theorem bandOfWidth_flat_of_plateau {n : ℕ} (F : Knot.FramedLink E3 n) {D₁ : PlaneDiagram n}
    (hD₁ : D₁.IsProjectionOf F.toLink) {i₁ i₂ : Fin n} {θ₁ θ₂ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 2)} {z₀ η₀ ρ v₁ v₂ σ r₀ : ℝ} (hσ : |σ| = 1)
    (hover : ∀ ϑ, |ϑ| ≤ ρ → F.toFun i₁ (θ₁ + ϑ) = !₂[x₀ 0 + v₁ * ϑ, x₀ 1, z₀ + η₀] ∧
      F.framing i₁ (θ₁ + ϑ) = !₂[0, 1, 0])
    (hunder : ∀ ϑ, |ϑ| ≤ ρ → F.toFun i₂ (θ₂ + ϑ) = !₂[x₀ 0, x₀ 1 + σ * v₂ * ϑ, z₀ - η₀] ∧
      F.framing i₂ (θ₂ + ϑ) = !₂[-σ, 0, 0])
    (hsep : ∀ i θ, |D₁ i θ 0 - x₀ 0| ≤ r₀ → |D₁ i θ 1 - x₀ 1| ≤ r₀ →
      ∃ (ϑ : ℝ) (k : ℤ), |ϑ| ≤ ρ ∧ ((i = i₁ ∧ θ = θ₁ + ϑ + k * (2 * Real.pi)) ∨
        (i = i₂ ∧ θ = θ₂ + ϑ + k * (2 * Real.pi))))
    {M w R : ℝ} (hM : ∀ i θ, ‖F.framing i θ‖ ≤ M) (hw : 0 ≤ w) (hwR : w * (R + M) ≤ r₀)
    {i : Fin n} {s t : ℝ} (ht : |t| ≤ 1)
    (h0 : |F.bandOfWidth w i (s, t) 0 - x₀ 0| ≤ w * R)
    (h1 : |F.bandOfWidth w i (s, t) 1 - x₀ 1| ≤ w * R) :
    ∃ t' : ℝ, |t'| ≤ 1 ∧
      ((F.bandOfWidth w i (s, t) 1 = x₀ 1 + w * t' ∧ F.bandOfWidth w i (s, t) 2 = z₀ + η₀) ∨
        (F.bandOfWidth w i (s, t) 0 = x₀ 0 + w * t' ∧
          F.bandOfWidth w i (s, t) 2 = z₀ - η₀)) := by
  have hq : ∀ k, F.bandOfWidth w i (s, t) k =
      F.toFun i (2 * Real.pi * s) k + w * t * F.framing i (2 * Real.pi * s) k := fun k => rfl
  have hbound : ∀ k, |w * t * F.framing i (2 * Real.pi * s) k| ≤ w * M := fun k => by
    have h2 : |F.framing i (2 * Real.pi * s) k| ≤ M :=
      (PiLp.norm_apply_le (F.framing i (2 * Real.pi * s)) k).trans (hM i _)
    rw [abs_mul, abs_mul, abs_of_nonneg hw]
    have h3 : |t| * |F.framing i (2 * Real.pi * s) k| ≤ 1 * M :=
      mul_le_mul ht h2 (abs_nonneg _) zero_le_one
    nlinarith
  have hP0 : D₁ i (2 * Real.pi * s) 0 = F.toFun i (2 * Real.pi * s) 0 := by
    rw [hD₁.1]
    rfl
  have hP1 : D₁ i (2 * Real.pi * s) 1 = F.toFun i (2 * Real.pi * s) 1 := by
    rw [hD₁.1]
    rfl
  have hr0 : |D₁ i (2 * Real.pi * s) 0 - x₀ 0| ≤ r₀ := by
    have h2 := hbound 0
    rw [hq 0] at h0
    rw [hP0, abs_le] at *
    constructor <;> nlinarith [h0.1, h0.2, h2.1, h2.2]
  have hr1 : |D₁ i (2 * Real.pi * s) 1 - x₀ 1| ≤ r₀ := by
    have h2 := hbound 1
    rw [hq 1] at h1
    rw [hP1, abs_le] at *
    constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]
  obtain ⟨ϑ, k, hϑ, ⟨rfl, hθ⟩ | ⟨rfl, hθ⟩⟩ := hsep i _ hr0 hr1
  · refine ⟨t, ht, Or.inl ?_⟩
    have e1 : F.toFun i (2 * Real.pi * s) = F.toFun i (θ₁ + ϑ) := by
      rw [hθ]
      exact (F.toLink.periodic i).int_mul k (θ₁ + ϑ)
    have e2 : F.framing i (2 * Real.pi * s) = F.framing i (θ₁ + ϑ) := by
      rw [hθ]
      exact (F.periodic_framing i).int_mul k (θ₁ + ϑ)
    rw [hq 1, hq 2, e1, e2, (hover ϑ hϑ).1, (hover ϑ hϑ).2]
    simp
  · refine ⟨-σ * t, by rw [abs_mul, abs_neg, hσ, one_mul]; exact ht, Or.inr ?_⟩
    have e1 : F.toFun i (2 * Real.pi * s) = F.toFun i (θ₂ + ϑ) := by
      rw [hθ]
      exact (F.toLink.periodic i).int_mul k (θ₂ + ϑ)
    have e2 : F.framing i (2 * Real.pi * s) = F.framing i (θ₂ + ϑ) := by
      rw [hθ]
      exact (F.periodic_framing i).int_mul k (θ₂ + ϑ)
    rw [hq 0, hq 2, e1, e2, (hunder ϑ hϑ).1, (hunder ϑ hϑ).2]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val, mul_zero, add_zero]
    exact ⟨by ring, trivial⟩

/-- The affine chart in coordinates. -/
private theorem boxChart_eq (q₀ : E3) (ε η : ℝ) (p : E3) :
    boxChart q₀ ε η p = !₂[q₀ 0 + ε * p 0, q₀ 1 + ε * p 1, q₀ 2 + η * p 2] := by
  ext k
  fin_cases k <;> simp [boxChart]

/-- The vertical map of parameter `1` carries the upper plateau of the thin bands to the upper
band of the standard crossing, in the chart `boxChart (x₀, z₀) (4 w) η₀`. -/
theorem plateauMap_bandOfWidth_over {n : ℕ} (F : Knot.FramedLink E3 n) {i₁ : Fin n} {θ₁ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 2)} {z₀ η₀ ρ v₁ w : ℝ} (hv₁ : 0 < v₁) (hw : 0 < w)
    (hwρ : 12 * w ≤ v₁ * ρ)
    (hover : ∀ ϑ, |ϑ| ≤ ρ → F.toFun i₁ (θ₁ + ϑ) = !₂[x₀ 0 + v₁ * ϑ, x₀ 1, z₀ + η₀] ∧
      F.framing i₁ (θ₁ + ϑ) = !₂[0, 1, 0])
    {t s : ℝ} (ht : t ∈ Set.Icc (-3 : ℝ) 3) (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    plateauMap !₂[x₀ 0, x₀ 1, z₀] (4 * w) η₀ 1 (F.bandOfWidth w i₁
      (θ₁ / (2 * Real.pi) + 4 * w / (2 * Real.pi * v₁) * t, 1 * s)) =
      boxChart !₂[x₀ 0, x₀ 1, z₀] (4 * w) η₀ (overStrip (t, s)) := by
  have h4w : (0 : ℝ) < 4 * w := by linarith
  have hϑ : |4 * w * t / v₁| ≤ ρ := by
    rw [abs_div, abs_of_pos hv₁, div_le_iff₀ hv₁, abs_mul, abs_of_pos h4w]
    have h3 : |t| ≤ 3 := abs_le.2 ht
    nlinarith
  have e : 2 * Real.pi * (θ₁ / (2 * Real.pi) + 4 * w / (2 * Real.pi * v₁) * t) =
      θ₁ + 4 * w * t / v₁ := by
    field_simp
  have hq : F.bandOfWidth w i₁ (θ₁ / (2 * Real.pi) + 4 * w / (2 * Real.pi * v₁) * t, 1 * s) =
      !₂[x₀ 0 + 4 * w * t, x₀ 1 + w * s, z₀ + η₀] := by
    unfold Knot.FramedLink.bandOfWidth
    simp only [e]
    rw [(hover _ hϑ).1, (hover _ hϑ).2]
    ext k
    fin_cases k <;> simp
    field_simp
  have hs' : |s| ≤ 1 := abs_le.2 hs
  rw [hq, plateauMap_one_of_over _ h4w η₀ (by simp [abs_mul, abs_of_pos hw]; nlinarith)
    (by simp), boxChart_eq]
  ext k
  fin_cases k <;> simp [overStrip]
  · ring
  · left
    congr 1
    field_simp

/-- The vertical map of parameter `1` carries the lower plateau of the thin bands to the lower
band of the standard crossing, in the chart `boxChart (x₀, z₀) (4 w) η₀`. -/
theorem plateauMap_bandOfWidth_under {n : ℕ} (F : Knot.FramedLink E3 n) {i₂ : Fin n} {θ₂ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 2)} {z₀ η₀ ρ v₂ σ w : ℝ} (hv₂ : 0 < v₂) (hσ : |σ| = 1)
    (hw : 0 < w) (hwρ : 12 * w ≤ v₂ * ρ)
    (hunder : ∀ ϑ, |ϑ| ≤ ρ → F.toFun i₂ (θ₂ + ϑ) = !₂[x₀ 0, x₀ 1 + σ * v₂ * ϑ, z₀ - η₀] ∧
      F.framing i₂ (θ₂ + ϑ) = !₂[-σ, 0, 0])
    {t s : ℝ} (ht : t ∈ Set.Icc (-3 : ℝ) 3) (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    plateauMap !₂[x₀ 0, x₀ 1, z₀] (4 * w) η₀ 1 (F.bandOfWidth w i₂
      (θ₂ / (2 * Real.pi) + σ * (4 * w / (2 * Real.pi * v₂)) * t, -σ * s)) =
      boxChart !₂[x₀ 0, x₀ 1, z₀] (4 * w) η₀ (underStrip (t, s)) := by
  have h4w : (0 : ℝ) < 4 * w := by linarith
  have hσ2 : σ * σ = 1 := by
    rw [← abs_mul_abs_self, hσ, mul_one]
  have hϑ : |σ * (4 * w * t / v₂)| ≤ ρ := by
    rw [abs_mul, hσ, one_mul, abs_div, abs_of_pos hv₂, div_le_iff₀ hv₂, abs_mul,
      abs_of_pos h4w]
    have h3 : |t| ≤ 3 := abs_le.2 ht
    nlinarith
  have e : 2 * Real.pi * (θ₂ / (2 * Real.pi) + σ * (4 * w / (2 * Real.pi * v₂)) * t) =
      θ₂ + σ * (4 * w * t / v₂) := by
    field_simp
  have e' : σ * v₂ * (σ * (4 * w * t / v₂)) = 4 * w * t := by
    have h3 : σ * v₂ * (σ * (4 * w * t / v₂)) = σ * σ * (4 * w * t) := by
      field_simp
    rw [h3, hσ2, one_mul]
  have hq : F.bandOfWidth w i₂
      (θ₂ / (2 * Real.pi) + σ * (4 * w / (2 * Real.pi * v₂)) * t, -σ * s) =
      !₂[x₀ 0 + w * s, x₀ 1 + 4 * w * t, z₀ - η₀] := by
    unfold Knot.FramedLink.bandOfWidth
    simp only [e]
    rw [(hunder _ hϑ).1, (hunder _ hϑ).2, e']
    have e'' : w * (σ * s) * σ = w * s := by
      have h3 : w * (σ * s) * σ = σ * σ * (w * s) := by ring
      rw [h3, hσ2, one_mul]
    ext k
    fin_cases k <;> simp [e'']
  have hs' : |s| ≤ 1 := abs_le.2 hs
  rw [hq, plateauMap_one_of_under _ h4w η₀ (by simp [abs_mul, abs_of_pos hw]; nlinarith)
    (by simp), boxChart_eq]
  ext k
  fin_cases k <;> simp [underStrip]
  · ring
  · have h3 : 4 * w * t / (4 * w) = t := by
      field_simp
    rw [h3]
    ring

/-- A point of a plateau of the thin bands whose image under the vertical map of parameter `1`
is the point of chart coordinates `p` has `p` on the standard crossing. -/
theorem mem_crossingTangle_of_plateauMap {x₀ : EuclideanSpace ℝ (Fin 2)} {z₀ η₀ w t : ℝ}
    (hη₀ : 0 < η₀) (hw : 0 < w) (ht : |t| ≤ 1) {q p : E3}
    (hfl : (q 1 = x₀ 1 + w * t ∧ q 2 = z₀ + η₀) ∨ (q 0 = x₀ 0 + w * t ∧ q 2 = z₀ - η₀))
    (hp : plateauMap !₂[x₀ 0, x₀ 1, z₀] (4 * w) η₀ 1 q =
      boxChart !₂[x₀ 0, x₀ 1, z₀] (4 * w) η₀ p) : p ∈ crossingTangle := by
  have h4w : (0 : ℝ) < 4 * w := by linarith
  generalize hq₀ : (!₂[x₀ 0, x₀ 1, z₀] : E3) = q₀ at hp
  have hq0 : q₀ 0 = x₀ 0 := by rw [← hq₀]; rfl
  have hq1 : q₀ 1 = x₀ 1 := by rw [← hq₀]; rfl
  have hq2 : q₀ 2 = z₀ := by rw [← hq₀]; rfl
  rw [boxChart_eq] at hp
  have e0 : q 0 = q₀ 0 + 4 * w * p 0 := congrArg (fun v : E3 => v 0) hp
  have e1 : q 1 = q₀ 1 + 4 * w * p 1 := congrArg (fun v : E3 => v 1) hp
  have d0 : (q 0 - q₀ 0) / (4 * w) = p 0 := by
    rw [e0, add_sub_cancel_left]
    field_simp
  have d1 : (q 1 - q₀ 1) / (4 * w) = p 1 := by
    rw [e1, add_sub_cancel_left]
    field_simp
  have h4 : (0 : ℝ) < 4 := by norm_num
  rcases hfl with ⟨f1, f2⟩ | ⟨f1, f2⟩
  · rw [plateauMap_one_of_over q₀ h4w η₀ (by
      rw [hq1, f1, add_sub_cancel_left, abs_mul, abs_of_pos hw]
      nlinarith) (by rw [hq2, f2]), d0] at hp
    have e2 : q₀ 2 + η₀ * hill (p 0) = q₀ 2 + η₀ * p 2 := congrArg (fun v : E3 => v 2) hp
    have e3 : hill (p 0) = p 2 := mul_left_cancel₀ hη₀.ne' (add_left_cancel e2)
    refine Or.inl ⟨?_, e3.symm⟩
    have e4 : p 1 = t / 4 := by
      have h3 : w * (4 * p 1 - t) = 0 := by linarith
      have h5 := (mul_eq_zero.1 h3).resolve_left hw.ne'
      linarith
    rw [e4, abs_div, abs_of_pos h4]
    linarith
  · rw [plateauMap_one_of_under q₀ h4w η₀ (by
      rw [hq0, f1, add_sub_cancel_left, abs_mul, abs_of_pos hw]
      nlinarith) (by rw [hq2, f2]), d1] at hp
    have e2 : q₀ 2 - η₀ * hill (p 1) = q₀ 2 + η₀ * p 2 := congrArg (fun v : E3 => v 2) hp
    have e3 : -hill (p 1) = p 2 := by
      refine mul_left_cancel₀ hη₀.ne' ?_
      linarith
    refine Or.inr ⟨?_, e3.symm⟩
    have e4 : p 0 = t / 4 := by
      have h3 : w * (4 * p 0 - t) = 0 := by linarith
      have h5 := (mul_eq_zero.1 h3).resolve_left hw.ne'
      linarith
    rw [e4, abs_div, abs_of_pos h4]
    linarith

/-- The image under the vertical map of parameter `1` of a point of a plateau of the thin bands
over the square of half-side `R` of the chart, `R ≥ 1`, lies in the cube of half-side `R` of the
chart. -/
theorem plateauMap_mem_image_box {x₀ : EuclideanSpace ℝ (Fin 2)} {z₀ η₀ w t R : ℝ}
    (hw : 0 < w) (ht : |t| ≤ 1) (hR : 1 ≤ R) {q : E3}
    (hfl : (q 1 = x₀ 1 + w * t ∧ q 2 = z₀ + η₀) ∨ (q 0 = x₀ 0 + w * t ∧ q 2 = z₀ - η₀))
    (h0 : |q 0 - x₀ 0| ≤ R * (4 * w)) (h1 : |q 1 - x₀ 1| ≤ R * (4 * w)) :
    plateauMap !₂[x₀ 0, x₀ 1, z₀] (4 * w) η₀ 1 q ∈
      boxChart !₂[x₀ 0, x₀ 1, z₀] (4 * w) η₀ '' {p : E3 | ∀ k, |p k| ≤ R} := by
  have h4w : (0 : ℝ) < 4 * w := by linarith
  generalize hq₀ : (!₂[x₀ 0, x₀ 1, z₀] : E3) = q₀
  have hq0 : q₀ 0 = x₀ 0 := by rw [← hq₀]; rfl
  have hq1 : q₀ 1 = x₀ 1 := by rw [← hq₀]; rfl
  have hq2 : q₀ 2 = z₀ := by rw [← hq₀]; rfl
  rw [← hq0] at h0
  rw [← hq1] at h1
  have hh : ∀ x : ℝ, |hill x| ≤ 1 := fun x => by
    rw [abs_of_nonneg (hill_nonneg x)]
    exact hill_le_one x
  have hz : ∃ c : ℝ, |c| ≤ 1 ∧ plateauMap q₀ (4 * w) η₀ 1 q =
      !₂[q 0, q 1, q₀ 2 + η₀ * c] := by
    rcases hfl with ⟨f1, f2⟩ | ⟨f1, f2⟩
    · exact ⟨hill ((q 0 - q₀ 0) / (4 * w)), hh _,
        plateauMap_one_of_over q₀ h4w η₀ (by
          rw [hq1, f1, add_sub_cancel_left, abs_mul, abs_of_pos hw]
          nlinarith) (by rw [hq2, f2])⟩
    · refine ⟨-hill ((q 1 - q₀ 1) / (4 * w)), by rw [abs_neg]; exact hh _, ?_⟩
      rw [plateauMap_one_of_under q₀ h4w η₀ (by
          rw [hq0, f1, add_sub_cancel_left, abs_mul, abs_of_pos hw]
          nlinarith) (by rw [hq2, f2]), mul_neg, ← sub_eq_add_neg]
  obtain ⟨c, hc, hz⟩ := hz
  refine ⟨!₂[(q 0 - q₀ 0) / (4 * w), (q 1 - q₀ 1) / (4 * w), c], fun k => ?_, ?_⟩
  · fin_cases k
    · show |(q 0 - q₀ 0) / (4 * w)| ≤ R
      rwa [abs_div, abs_of_pos h4w, div_le_iff₀ h4w]
    · show |(q 1 - q₀ 1) / (4 * w)| ≤ R
      rwa [abs_div, abs_of_pos h4w, div_le_iff₀ h4w]
    · exact hc.trans hR
  · rw [hz, boxChart_eq]
    ext k
    fin_cases k
    · show q₀ 0 + 4 * w * ((q 0 - q₀ 0) / (4 * w)) = q 0
      field_simp
      ring
    · show q₀ 1 + 4 * w * ((q 1 - q₀ 1) / (4 * w)) = q 1
      field_simp
      ring
    · rfl

/-- Inside a cube of the chart of half-side at most `3`, the images of the thin bands under the
vertical map of parameter `1` are the standard crossing. -/
theorem bandSet_plateauMap_inter_image {n : ℕ} {b : Fin n → ℝ × ℝ → E3}
    {x₀ : EuclideanSpace ℝ (Fin 2)} {z₀ η₀ w : ℝ} (hη₀ : 0 < η₀) (hw : 0 < w)
    {i₁ i₂ : Fin n} {t₁ c₁ e₁ t₂ c₂ e₂ : ℝ} (he₁ : |e₁| = 1) (he₂ : |e₂| = 1)
    (hover : ∀ t ∈ Set.Icc (-3 : ℝ) 3, ∀ s ∈ Set.Icc (-1 : ℝ) 1,
      plateauMap !₂[x₀ 0, x₀ 1, z₀] (4 * w) η₀ 1 (b i₁ (t₁ + c₁ * t, e₁ * s)) =
        boxChart !₂[x₀ 0, x₀ 1, z₀] (4 * w) η₀ (overStrip (t, s)))
    (hunder : ∀ t ∈ Set.Icc (-3 : ℝ) 3, ∀ s ∈ Set.Icc (-1 : ℝ) 1,
      plateauMap !₂[x₀ 0, x₀ 1, z₀] (4 * w) η₀ 1 (b i₂ (t₂ + c₂ * t, e₂ * s)) =
        boxChart !₂[x₀ 0, x₀ 1, z₀] (4 * w) η₀ (underStrip (t, s)))
    (hflat : ∀ i s t, |t| ≤ 1 → |b i (s, t) 0 - x₀ 0| ≤ w * 12 → |b i (s, t) 1 - x₀ 1| ≤ w * 12 →
      ∃ t' : ℝ, |t'| ≤ 1 ∧ ((b i (s, t) 1 = x₀ 1 + w * t' ∧ b i (s, t) 2 = z₀ + η₀) ∨
        (b i (s, t) 0 = x₀ 0 + w * t' ∧ b i (s, t) 2 = z₀ - η₀)))
    {R : ℝ} (hR : R ≤ 3) :
    bandSet (fun i p => plateauMap !₂[x₀ 0, x₀ 1, z₀] (4 * w) η₀ 1 (b i p)) ∩
        boxChart !₂[x₀ 0, x₀ 1, z₀] (4 * w) η₀ '' {p : E3 | ∀ k, |p k| ≤ R} =
      boxChart !₂[x₀ 0, x₀ 1, z₀] (4 * w) η₀ '' (crossingTangle ∩ {p : E3 | ∀ k, |p k| ≤ R}) := by
  have h4w : (0 : ℝ) < 4 * w := by linarith
  have h4 : (0 : ℝ) < 4 := by norm_num
  apply Set.Subset.antisymm
  · rintro x ⟨⟨i, s, t, ht, rfl⟩, p, hp, hxp⟩
    have hc : ∀ k : Fin 3, k = 0 ∨ k = 1 →
        |b i (s, t) k - (!₂[x₀ 0, x₀ 1, z₀] : E3) k| ≤ w * 12 := by
      intro k hk
      have e : b i (s, t) k = (!₂[x₀ 0, x₀ 1, z₀] : E3) k + 4 * w * p k := by
        have h := congrArg (fun v : E3 => v k) hxp
        rw [boxChart_eq] at h
        rcases hk with rfl | rfl
        · exact h.symm
        · exact h.symm
      rw [e, add_sub_cancel_left, abs_mul, abs_of_pos h4w]
      have h3 := mul_le_mul_of_nonneg_left ((hp k).trans hR) h4w.le
      linarith
    obtain ⟨t', ht', hfl⟩ := hflat i s t ht (hc 0 (Or.inl rfl)) (hc 1 (Or.inr rfl))
    exact ⟨p, ⟨mem_crossingTangle_of_plateauMap hη₀ hw ht' hfl hxp.symm, hp⟩, hxp⟩
  · rintro x ⟨p, ⟨hp | hp, hpR⟩, rfl⟩
    · have h1 : |4 * p 1| ≤ 1 := by
        rw [abs_mul, abs_of_pos h4]
        linarith [hp.1]
      refine ⟨⟨i₁, t₁ + c₁ * p 0, e₁ * (4 * p 1), by rwa [abs_mul, he₁, one_mul], ?_⟩,
        p, hpR, rfl⟩
      show plateauMap _ _ _ 1 (b i₁ _) = _
      rw [hover (p 0) (abs_le.1 ((hpR 0).trans hR)) (4 * p 1) (abs_le.1 h1)]
      congr 1
      ext k
      fin_cases k <;> simp [overStrip, hp.2]
    · have h1 : |4 * p 0| ≤ 1 := by
        rw [abs_mul, abs_of_pos h4]
        linarith [hp.1]
      refine ⟨⟨i₂, t₂ + c₂ * p 1, e₂ * (4 * p 0), by rwa [abs_mul, he₂, one_mul], ?_⟩,
        p, hpR, rfl⟩
      show plateauMap _ _ _ 1 (b i₂ _) = _
      rw [hunder (p 1) (abs_le.1 ((hpR 1).trans hR)) (4 * p 0) (abs_le.1 h1)]
      congr 1
      ext k
      fin_cases k <;> simp [underStrip, hp.2]

/-- **The thin bands of a plateau crossing, moved to standard position.**  Let the framed link
`F` of `ℝ³`, with vertical projection `D₁`, run for `|ϑ| ≤ ρ` along the first axis at the height
`z₀ + η₀` with field `(0, 1, 0)` and along the second axis, in the direction of the sign `σ`, at
the height `z₀ - η₀` with field `(-σ, 0, 0)`, and let nothing else of `D₁` enter the square of
half-side `r₀` about the crossing `x₀`.  Then for some admissible half-width `w > 0` the images
of the bands of half-width `w` of `F` under the vertical map of parameter `1` for the chart
`boxChart (x₀, z₀) (4 w) η₀` form a family of bands which is in standard position at the
crossing for this chart and the same projection `D₁`, and which meets the image of the standard
ball in the image of the standard crossing.  The upper band of the standard crossing is the
image of a window of the band `i₁` of `F`, and the lower band that of a window of the band
`i₂`. -/
theorem exists_pos_isStandardCrossing_plateauMap {n : ℕ} (F : Knot.FramedLink E3 n)
    {D₁ : PlaneDiagram n} (hD₁ : D₁.IsProjectionOf F.toLink) {i₁ i₂ : Fin n} {θ₁ θ₂ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 2)} {z₀ η₀ ρ v₁ v₂ σ r₀ : ℝ} (hη₀ : 0 < η₀)
    (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) (hσ : |σ| = 1) (hr₀ : 0 < r₀)
    (hr₁ : r₀ ≤ v₁ * ρ) (hr₂ : r₀ ≤ v₂ * ρ)
    (hover : ∀ ϑ, |ϑ| ≤ ρ → F.toFun i₁ (θ₁ + ϑ) = !₂[x₀ 0 + v₁ * ϑ, x₀ 1, z₀ + η₀] ∧
      F.framing i₁ (θ₁ + ϑ) = !₂[0, 1, 0])
    (hunder : ∀ ϑ, |ϑ| ≤ ρ → F.toFun i₂ (θ₂ + ϑ) = !₂[x₀ 0, x₀ 1 + σ * v₂ * ϑ, z₀ - η₀] ∧
      F.framing i₂ (θ₂ + ϑ) = !₂[-σ, 0, 0])
    (hsep : ∀ i θ, |D₁ i θ 0 - x₀ 0| ≤ r₀ → |D₁ i θ 1 - x₀ 1| ≤ r₀ →
      ∃ (ϑ : ℝ) (k : ℤ), |ϑ| ≤ ρ ∧ ((i = i₁ ∧ θ = θ₁ + ϑ + k * (2 * Real.pi)) ∨
        (i = i₂ ∧ θ = θ₂ + ϑ + k * (2 * Real.pi)))) :
    ∃ w : ℝ, 0 < w ∧ IsBandFamily 𝓘(ℝ, E3) (F.bandOfWidth w) ∧
      ∃ hb₁ : IsBandFamily 𝓘(ℝ, E3) fun i p =>
          plateauMap !₂[x₀ 0, x₀ 1, z₀] (4 * w) η₀ 1 (F.bandOfWidth w i p),
        IsStandardCrossing _ hb₁ D₁ !₂[x₀ 0, x₀ 1, z₀] (4 * w) η₀ ∧
        bandSet (fun i p => plateauMap !₂[x₀ 0, x₀ 1, z₀] (4 * w) η₀ 1 (F.bandOfWidth w i p)) ∩
            boxChart !₂[x₀ 0, x₀ 1, z₀] (4 * w) η₀ '' standardBall =
          boxChart !₂[x₀ 0, x₀ 1, z₀] (4 * w) η₀ '' (crossingTangle ∩ standardBall) ∧
        (∀ t ∈ Set.Icc (-3 : ℝ) 3, ∀ s ∈ Set.Icc (-1 : ℝ) 1,
          plateauMap !₂[x₀ 0, x₀ 1, z₀] (4 * w) η₀ 1 (F.bandOfWidth w i₁
            (θ₁ / (2 * Real.pi) + 4 * w / (2 * Real.pi * v₁) * t, 1 * s)) =
          boxChart !₂[x₀ 0, x₀ 1, z₀] (4 * w) η₀ (overStrip (t, s))) ∧
        ∀ t ∈ Set.Icc (-3 : ℝ) 3, ∀ s ∈ Set.Icc (-1 : ℝ) 1,
          plateauMap !₂[x₀ 0, x₀ 1, z₀] (4 * w) η₀ 1 (F.bandOfWidth w i₂
            (θ₂ / (2 * Real.pi) + σ * (4 * w / (2 * Real.pi * v₂)) * t, -σ * s)) =
          boxChart !₂[x₀ 0, x₀ 1, z₀] (4 * w) η₀ (underStrip (t, s)) := by
  obtain ⟨M, hM0, hM⟩ := exists_norm_framing_le F
  obtain ⟨ε₁, hε₁, hband⟩ := F.exists_pos_isBandFamily
  have hM12 : 0 < 12 + M := by linarith
  obtain ⟨w, hw, hwε, hwr⟩ : ∃ w : ℝ, 0 < w ∧ w ≤ ε₁ ∧ w * (12 + M) ≤ r₀ := by
    refine ⟨min ε₁ (r₀ / (12 + M)), lt_min hε₁ (div_pos hr₀ hM12), min_le_left _ _, ?_⟩
    have h := min_le_right ε₁ (r₀ / (12 + M))
    rwa [le_div_iff₀ hM12] at h
  have hw12 : 12 * w ≤ r₀ := by
    have h := mul_nonneg hw.le hM0
    linarith
  have h4w : (0 : ℝ) < 4 * w := by linarith
  have hb : IsBandFamily 𝓘(ℝ, E3) (F.bandOfWidth w) := hband w hw hwε
  have h01 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hσ' : |-σ| = 1 := by rw [abs_neg, hσ]
  have hover' : ∀ t ∈ Set.Icc (-3 : ℝ) 3, ∀ s ∈ Set.Icc (-1 : ℝ) 1,
      plateauMap !₂[x₀ 0, x₀ 1, z₀] (4 * w) η₀ 1 (F.bandOfWidth w i₁
        (θ₁ / (2 * Real.pi) + 4 * w / (2 * Real.pi * v₁) * t, 1 * s)) =
        boxChart !₂[x₀ 0, x₀ 1, z₀] (4 * w) η₀ (overStrip (t, s)) := fun t ht s hs =>
    plateauMap_bandOfWidth_over F hv₁ hw (hw12.trans hr₁) hover ht hs
  have hunder' : ∀ t ∈ Set.Icc (-3 : ℝ) 3, ∀ s ∈ Set.Icc (-1 : ℝ) 1,
      plateauMap !₂[x₀ 0, x₀ 1, z₀] (4 * w) η₀ 1 (F.bandOfWidth w i₂
        (θ₂ / (2 * Real.pi) + σ * (4 * w / (2 * Real.pi * v₂)) * t, -σ * s)) =
        boxChart !₂[x₀ 0, x₀ 1, z₀] (4 * w) η₀ (underStrip (t, s)) := fun t ht s hs =>
    plateauMap_bandOfWidth_under F hv₂ hσ hw (hw12.trans hr₂) hunder ht hs
  have hflat : ∀ i s t, |t| ≤ 1 →
      |F.bandOfWidth w i (s, t) 0 - x₀ 0| ≤ w * 12 →
      |F.bandOfWidth w i (s, t) 1 - x₀ 1| ≤ w * 12 →
      ∃ t' : ℝ, |t'| ≤ 1 ∧
        ((F.bandOfWidth w i (s, t) 1 = x₀ 1 + w * t' ∧ F.bandOfWidth w i (s, t) 2 = z₀ + η₀) ∨
          (F.bandOfWidth w i (s, t) 0 = x₀ 0 + w * t' ∧
            F.bandOfWidth w i (s, t) 2 = z₀ - η₀)) :=
    fun i s t ht h0 h1 =>
      bandOfWidth_flat_of_plateau F hD₁ hσ hover hunder hsep hM hw.le hwr ht h0 h1
  have key : ∀ R : ℝ, R ≤ 3 →
      bandSet (fun i p => plateauMap !₂[x₀ 0, x₀ 1, z₀] (4 * w) η₀ 1 (F.bandOfWidth w i p)) ∩
          boxChart !₂[x₀ 0, x₀ 1, z₀] (4 * w) η₀ '' {p : E3 | ∀ k, |p k| ≤ R} =
        boxChart !₂[x₀ 0, x₀ 1, z₀] (4 * w) η₀ '' (crossingTangle ∩ {p : E3 | ∀ k, |p k| ≤ R}) :=
    fun R hR => bandSet_plateauMap_inter_image hη₀ hw abs_one hσ' hover' hunder' hflat hR
  have hΦ : ContDiff ℝ ∞ (plateauMap !₂[x₀ 0, x₀ 1, z₀] (4 * w) η₀ 1) :=
    (contDiff_plateauMap _ (4 * w) η₀).comp (contDiff_const.prodMk contDiff_id)
  have hΨ : ContDiff ℝ ∞ (plateauInv !₂[x₀ 0, x₀ 1, z₀] (4 * w) η₀ 1) :=
    contDiff_plateauInv _ (4 * w) η₀ h01
  have hΨΦ : ∀ q, plateauInv !₂[x₀ 0, x₀ 1, z₀] (4 * w) η₀ 1
      (plateauMap !₂[x₀ 0, x₀ 1, z₀] (4 * w) η₀ 1 q) = q :=
    plateauInv_plateauMap _ (4 * w) η₀ h01
  have hb₁ : IsBandFamily 𝓘(ℝ, E3) fun i p =>
      plateauMap !₂[x₀ 0, x₀ 1, z₀] (4 * w) η₀ 1 (F.bandOfWidth w i p) :=
    hb.comp_of_injOn hΦ.contMDiff (Function.LeftInverse.injective hΨΦ).injOn
      (fun x _ => injective_mfderiv_of_leftInverse (hΦ.contMDiff.mdifferentiableAt (by simp))
        (hΨ.contMDiff.mdifferentiableAt (by simp)) hΨΦ)
      (fun x _ => BoundarylessManifold.isInteriorPoint)
  have hcore : ∀ i θ, coreLink _ hb₁ i θ =
      plateauMap !₂[x₀ 0, x₀ 1, z₀] (4 * w) η₀ 1 (F.toFun i θ) := by
    intro i θ
    have e : 2 * Real.pi * (θ / (2 * Real.pi)) = θ := by
      field_simp
    show plateauMap !₂[x₀ 0, x₀ 1, z₀] (4 * w) η₀ 1
      (F.bandOfWidth w i (θ / (2 * Real.pi), 0)) = _
    rw [Knot.FramedLink.bandOfWidth_zero_right, e]
  have hσ0 : σ ≠ 0 := by
    intro h
    rw [h, abs_zero] at hσ
    exact zero_ne_one hσ
  have hc₁ : 0 < 4 * w / (2 * Real.pi * v₁) := div_pos h4w (mul_pos Real.two_pi_pos hv₁)
  have hc₂ : 0 < 4 * w / (2 * Real.pi * v₂) := div_pos h4w (mul_pos Real.two_pi_pos hv₂)
  refine ⟨w, hw, hb, hb₁, ?_, key 3 le_rfl, hover', hunder'⟩
  exact
    { pos_fst := h4w
      pos_snd := hη₀
      cross_over := ⟨i₁, θ₁ / (2 * Real.pi), 4 * w / (2 * Real.pi * v₁), 1, hc₁.ne', abs_one,
        hover'⟩
      cross_under := ⟨i₂, θ₂ / (2 * Real.pi), σ * (4 * w / (2 * Real.pi * v₂)), -σ,
        mul_ne_zero hσ0 hc₂.ne', hσ', hunder'⟩
      inter := key (5 / 2) (by norm_num)
      proj := by
        refine ⟨fun i t => ?_, fun i j s t hst hns => ?_⟩
        · rw [hcore, hD₁.1]
          rfl
        · rw [hD₁.2 i j s t hst hns, hcore, hcore]
          have h := hst
          rw [hD₁.1, hD₁.1] at h
          have h0 : F.toFun j t 0 = F.toFun i s 0 :=
            (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h).symm
          have h1 : F.toFun j t 1 = F.toFun i s 1 :=
            (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h).symm
          exact (plateauMap_lt_iff _ (4 * w) η₀ h01 h0 h1).symm
      column := by
        intro i s h0 h1
        have h0' : |F.bandOfWidth w i (s, 0) 0 - x₀ 0| ≤ 5 / 2 * (4 * w) := h0
        have h1' : |F.bandOfWidth w i (s, 0) 1 - x₀ 1| ≤ 5 / 2 * (4 * w) := h1
        obtain ⟨t', ht', hfl⟩ := hflat i s 0 (by simp) (h0'.trans (by linarith))
          (h1'.trans (by linarith))
        exact plateauMap_mem_image_box hw ht' (by norm_num) hfl h0' h1' }

/-- **From a plateau crossing to the standard crossing.**  Let the framed link `F` of `ℝ³`, with
vertical projection `D₁`, run for `|ϑ| ≤ ρ` along the first axis at the height `z₀ + η₀` with
field `(0, 1, 0)` and along the second axis, in the direction of the sign `σ`, at the height
`z₀ - η₀` with field `(-σ, 0, 0)`, and let nothing else of `D₁` enter the square of half-side
`r₀` about the crossing `x₀`.  Then for some `w > 0` the class of `F` is the class of a family of
bands `b₁` which is in standard position at the crossing for the chart
`boxChart (x₀, z₀) (4 w) η₀` and the same projection `D₁`, has the same side up on both strands,
and meets the image of the standard ball in the image of the standard crossing.  Moreover the
cores of `b₁` run through the two arcs of the standard crossing with the speeds `4 w / v₁` and
`σ (4 w / v₂)`, in the parameters of `F`. -/
theorem exists_isStandardCrossing_of_plateau_cores {n : ℕ} (F : Knot.FramedLink E3 n)
    {D₁ : PlaneDiagram n} (hD₁ : D₁.IsProjectionOf F.toLink) {i₁ i₂ : Fin n} {θ₁ θ₂ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 2)} {z₀ η₀ ρ v₁ v₂ σ r₀ : ℝ} (hη₀ : 0 < η₀)
    (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) (hσ : |σ| = 1) (hr₀ : 0 < r₀)
    (hr₁ : r₀ ≤ v₁ * ρ) (hr₂ : r₀ ≤ v₂ * ρ)
    (hover : ∀ ϑ, |ϑ| ≤ ρ → F.toFun i₁ (θ₁ + ϑ) = !₂[x₀ 0 + v₁ * ϑ, x₀ 1, z₀ + η₀] ∧
      F.framing i₁ (θ₁ + ϑ) = !₂[0, 1, 0])
    (hunder : ∀ ϑ, |ϑ| ≤ ρ → F.toFun i₂ (θ₂ + ϑ) = !₂[x₀ 0, x₀ 1 + σ * v₂ * ϑ, z₀ - η₀] ∧
      F.framing i₂ (θ₂ + ϑ) = !₂[-σ, 0, 0])
    (hsep : ∀ i θ, |D₁ i θ 0 - x₀ 0| ≤ r₀ → |D₁ i θ 1 - x₀ 1| ≤ r₀ →
      ∃ (ϑ : ℝ) (k : ℤ), |ϑ| ≤ ρ ∧ ((i = i₁ ∧ θ = θ₁ + ϑ + k * (2 * Real.pi)) ∨
        (i = i₂ ∧ θ = θ₂ + ϑ + k * (2 * Real.pi)))) :
    ∃ (w : ℝ) (b₁ : Fin n → ℝ × ℝ → E3) (hb₁ : IsBandFamily 𝓘(ℝ, E3) b₁)
      (L₁ : FramedLink 𝓘(ℝ, E3) E3), 0 < w ∧ (L₁ : Set E3) = bandSet b₁ ∧
      Quotient.mk (FramedLink.isotopySetoid 𝓘(ℝ, E3) E3) L₁ = F.skeinClass ∧
      IsStandardCrossing b₁ hb₁ D₁ !₂[x₀ 0, x₀ 1, z₀] (4 * w) η₀ ∧
      SameSideUp b₁ (boxChart !₂[x₀ 0, x₀ 1, z₀] (4 * w) η₀) ∧
      bandSet b₁ ∩ boxChart !₂[x₀ 0, x₀ 1, z₀] (4 * w) η₀ '' standardBall =
        boxChart !₂[x₀ 0, x₀ 1, z₀] (4 * w) η₀ '' (crossingTangle ∩ standardBall) ∧
      (∀ t ∈ Set.Icc (-3 : ℝ) 3, coreLink b₁ hb₁ i₁ (θ₁ + 4 * w / v₁ * t) =
        boxChart !₂[x₀ 0, x₀ 1, z₀] (4 * w) η₀ !₂[t, 0, hill t]) ∧
      ∀ t ∈ Set.Icc (-3 : ℝ) 3, coreLink b₁ hb₁ i₂ (θ₂ + σ * (4 * w / v₂) * t) =
        boxChart !₂[x₀ 0, x₀ 1, z₀] (4 * w) η₀ !₂[0, t, -hill t] := by
  obtain ⟨w, hw, hb, hb₁, hs, hball, hover', hunder'⟩ :=
    exists_pos_isStandardCrossing_plateauMap F hD₁ hη₀ hv₁ hv₂ hσ hr₀ hr₁ hr₂ hover hunder hsep
  have h4w : (0 : ℝ) < 4 * w := by linarith
  have hσ' : |-σ| = 1 := by rw [abs_neg, hσ]
  have hσ2 : σ * σ = 1 := by
    rw [← abs_mul_abs_self, hσ, mul_one]
  have hc₁ : 0 < 4 * w / (2 * Real.pi * v₁) := div_pos h4w (mul_pos Real.two_pi_pos hv₁)
  have hc₂ : 0 < 4 * w / (2 * Real.pi * v₂) := div_pos h4w (mul_pos Real.two_pi_pos hv₂)
  have hpi : (2 * Real.pi) ≠ 0 := Real.two_pi_pos.ne'
  have z1 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨w, _, hb₁, ⟨bandSet _, n, _, hb₁, rfl⟩, hw, rfl, ?_, hs, ?_, hball,
    fun t ht => ?_, fun t ht => ?_⟩
  · rw [F.skeinClass_eq hw hb]
    refine Quotient.sound (Relation.EqvGen.symm _ _ (FramedLink.BandIsotopic.isotopic ?_))
    refine FramedLink.bandIsotopic_of_inverse_families (L := F.bandLink w hb)
      (plateauMap !₂[x₀ 0, x₀ 1, z₀] (4 * w) η₀) (plateauInv !₂[x₀ 0, x₀ 1, z₀] (4 * w) η₀) ?_
      (fun u hu => (contDiff_plateauInv _ (4 * w) η₀ hu).contMDiff)
      (fun u hu => plateauInv_plateauMap _ (4 * w) η₀ hu)
      (fun u hu => plateauMap_plateauInv _ (4 * w) η₀ hu) ?_ ?_
    · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact (contDiff_plateauMap _ (4 * w) η₀).contMDiff
    · have h0 : plateauMap !₂[x₀ 0, x₀ 1, z₀] (4 * w) η₀ 0 = id :=
        funext (plateauMap_zero _ (4 * w) η₀)
      rw [h0, Set.image_id]
    · exact bandSet_comp _ _
  · refine sameSideUp_of_witness hb₁ abs_one hσ' hover' hunder' fun _ => ?_
    have h3 : 4 * w / (2 * Real.pi * v₁) * 1 * (σ * (4 * w / (2 * Real.pi * v₂)) * -σ) =
        -(σ * σ) * (4 * w / (2 * Real.pi * v₁) * (4 * w / (2 * Real.pi * v₂))) := by ring
    rw [h3, hσ2]
    have h5 := mul_pos hc₁ hc₂
    linarith
  · have h := hover' t ht 0 z1
    have e : (θ₁ + 4 * w / v₁ * t) / (2 * Real.pi) =
        θ₁ / (2 * Real.pi) + 4 * w / (2 * Real.pi * v₁) * t := by
      field_simp
    show plateauMap !₂[x₀ 0, x₀ 1, z₀] (4 * w) η₀ 1
      (F.bandOfWidth w i₁ ((θ₁ + 4 * w / v₁ * t) / (2 * Real.pi), 0)) = _
    rw [mul_zero] at h
    rw [e, h, overStrip]
    simp
  · have h := hunder' t ht 0 z1
    have e : (θ₂ + σ * (4 * w / v₂) * t) / (2 * Real.pi) =
        θ₂ / (2 * Real.pi) + σ * (4 * w / (2 * Real.pi * v₂)) * t := by
      field_simp
    show plateauMap !₂[x₀ 0, x₀ 1, z₀] (4 * w) η₀ 1
      (F.bandOfWidth w i₂ ((θ₂ + σ * (4 * w / v₂) * t) / (2 * Real.pi), 0)) = _
    rw [mul_zero] at h
    rw [e, h, underStrip]
    simp

/-- **From a plateau crossing to the standard crossing.**  Let the framed link `F` of `ℝ³`, with
vertical projection `D₁`, run for `|ϑ| ≤ ρ` along the first axis at the height `z₀ + η₀` with
field `(0, 1, 0)` and along the second axis, in the direction of the sign `σ`, at the height
`z₀ - η₀` with field `(-σ, 0, 0)`, and let nothing else of `D₁` enter the square of half-side
`r₀` about the crossing `x₀`.  Then for some `w > 0` the class of `F` is the class of a family of
bands `b₁` which is in standard position at the crossing for the chart
`boxChart (x₀, z₀) (4 w) η₀` and the same projection `D₁`, has the same side up on both strands,
and meets the image of the standard ball in the image of the standard crossing. -/
theorem exists_isStandardCrossing_of_plateau {n : ℕ} (F : Knot.FramedLink E3 n)
    {D₁ : PlaneDiagram n} (hD₁ : D₁.IsProjectionOf F.toLink) {i₁ i₂ : Fin n} {θ₁ θ₂ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 2)} {z₀ η₀ ρ v₁ v₂ σ r₀ : ℝ} (hη₀ : 0 < η₀)
    (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) (hσ : |σ| = 1) (hr₀ : 0 < r₀)
    (hr₁ : r₀ ≤ v₁ * ρ) (hr₂ : r₀ ≤ v₂ * ρ)
    (hover : ∀ ϑ, |ϑ| ≤ ρ → F.toFun i₁ (θ₁ + ϑ) = !₂[x₀ 0 + v₁ * ϑ, x₀ 1, z₀ + η₀] ∧
      F.framing i₁ (θ₁ + ϑ) = !₂[0, 1, 0])
    (hunder : ∀ ϑ, |ϑ| ≤ ρ → F.toFun i₂ (θ₂ + ϑ) = !₂[x₀ 0, x₀ 1 + σ * v₂ * ϑ, z₀ - η₀] ∧
      F.framing i₂ (θ₂ + ϑ) = !₂[-σ, 0, 0])
    (hsep : ∀ i θ, |D₁ i θ 0 - x₀ 0| ≤ r₀ → |D₁ i θ 1 - x₀ 1| ≤ r₀ →
      ∃ (ϑ : ℝ) (k : ℤ), |ϑ| ≤ ρ ∧ ((i = i₁ ∧ θ = θ₁ + ϑ + k * (2 * Real.pi)) ∨
        (i = i₂ ∧ θ = θ₂ + ϑ + k * (2 * Real.pi)))) :
    ∃ (w : ℝ) (b₁ : Fin n → ℝ × ℝ → E3) (hb₁ : IsBandFamily 𝓘(ℝ, E3) b₁)
      (L₁ : FramedLink 𝓘(ℝ, E3) E3), 0 < w ∧ (L₁ : Set E3) = bandSet b₁ ∧
      Quotient.mk (FramedLink.isotopySetoid 𝓘(ℝ, E3) E3) L₁ = F.skeinClass ∧
      IsStandardCrossing b₁ hb₁ D₁ !₂[x₀ 0, x₀ 1, z₀] (4 * w) η₀ ∧
      SameSideUp b₁ (boxChart !₂[x₀ 0, x₀ 1, z₀] (4 * w) η₀) ∧
      bandSet b₁ ∩ boxChart !₂[x₀ 0, x₀ 1, z₀] (4 * w) η₀ '' standardBall =
        boxChart !₂[x₀ 0, x₀ 1, z₀] (4 * w) η₀ '' (crossingTangle ∩ standardBall) := by
  obtain ⟨w, b₁, hb₁, L₁, h1, h2, h3, h4, h5, h6, -, -⟩ :=
    exists_isStandardCrossing_of_plateau_cores F hD₁ hη₀ hv₁ hv₂ hσ hr₀ hr₁ hr₂ hover hunder hsep
  exact ⟨w, b₁, hb₁, L₁, h1, h2, h3, h4, h5, h6⟩

end KauffmanSphere

end Skein
