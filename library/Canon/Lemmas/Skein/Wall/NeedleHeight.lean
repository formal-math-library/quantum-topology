/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.NeedleBox

/-!
# Distinct heights after a needle

The needle of size `μ` at the point `(xa, y₀, h y₀)` of a wall chart pushes a finger of the
vertical ribbon along the curve `z = h y` of the plane `x = xa` through the wall.  The two new
wall points of the ribbon lie at the two parameters `y` with `(2 (h y - h y₀) / μ)² = 1 / 2`:
their heights differ, and they are within `μ` of `h y₀`.  So a set whose points over one
component of the wall have distinct heights, which meets the box of the needle in the ribbon
only and has no point over the component of the wall through the chart with height within `μ`
of `h y₀`, keeps this property when the needle is applied.

## Main results

* `Skein.KRel.IsWallChart.exists_ribbon_of_needle_mem_wall`: a point of the ribbon which the
  needle pushes onto the wall, in the coordinates of the chart.
* `Skein.KRel.IsWallChart.needle_height_injective`: distinct heights after the needle.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S} {W : Set S}
  {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
  {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ}

/-- **A point of the ribbon which the needle pushes onto the wall.**  Let `Ξ` be the needle of
size `μ` at the point `(xa, y₀, h y₀)` of a wall chart and `B` a set which meets the image of
the box of the needle only in the vertical ribbon of half-width `μ / 4` along the curve
`z = h y` of the plane `x = xa`.  A point of `B` in the image of the box which `Ξ` maps over the
wall is the point `(xa, y, z)` of the chart, its image is the point `(0, y, z)`, and
`κ² = 1 / 2` for `κ = 2 (h y - h y₀) / μ`. -/
theorem IsWallChart.exists_ribbon_of_needle_mem_wall (hψ : IsWallChart o W e ψ) {xa : ℝ}
    (hxa : xa ≠ 0) {h χ : ℝ → ℝ} {y₀ μ : ℝ} (hμ : 0 < μ)
    (hχ1 : ∀ y, |h y - h y₀| < μ / 2 → χ y = 1) {Ξ : S × ℝ → S × ℝ}
    (hΞ : ∀ q, Ξ (ψ q) = ψ (xShear (needleProfile xa (fun y => 2 * (h y - h y₀) / μ) χ
      fun z => heightCut ((z - h y₀) / μ)) q))
    {B : Set (S × ℝ)}
    (hB : B ∩ ψ '' needleBox xa h (h y₀) μ ⊆
      ψ '' {q | q 0 = xa ∧ |q 2 - h (q 1)| ≤ μ / 4})
    {x : S × ℝ} (hx : x ∈ B) (hbox : x ∈ ψ '' needleBox xa h (h y₀) μ) (hW : (Ξ x).1 ∈ W) :
    ∃ y z : ℝ, x = ψ !₂[xa, y, z] ∧ Ξ x = ψ !₂[0, y, z] ∧
      2 * (h y - h y₀) / μ * (2 * (h y - h y₀) / μ) = 1 / 2 ∧ |z - h y| ≤ μ / 4 := by
  obtain ⟨q₀, ⟨hq0, hq2⟩, rfl⟩ := hB ⟨hx, hbox⟩
  have hq : q₀ = !₂[xa, q₀ 1, q₀ 2] := by
    ext i
    fin_cases i <;> simp [hq0]
  have hz : |q₀ 2 - h (q₀ 1)| ≤ μ / 2 := hq2.trans (by linarith)
  have hrib := needle_ribbon hxa hμ hΞ (hχ1 (q₀ 1)) hz
  rw [← hq] at hrib
  -- the image lies over the wall: its first coordinate vanishes
  have hwall : (1 - 2 * hill (2 * (h (q₀ 1) - h y₀) / μ)) * xa = 0 := by
    have h1 : (Ξ (ψ q₀)).1 =
        e.symm !₂[(1 - 2 * hill (2 * (h (q₀ 1) - h y₀) / μ)) * xa, q₀ 1] := by
      rw [hrib, hψ.apply_eq]
      simp
    rw [h1, hψ.symm_mem_wall_iff] at hW
    simpa using hW
  have hhill : hill (2 * (h (q₀ 1) - h y₀) / μ) = 1 / 2 := by
    have := (mul_eq_zero.1 hwall).resolve_right hxa
    linarith
  refine ⟨q₀ 1, q₀ 2, congrArg ψ hq, ?_, hill_eq_half_iff.1 hhill, hq2⟩
  rw [hrib, hwall]

/-- **Distinct heights after a needle.**  Let `Ξ` be the needle of size `μ` at the point
`(xa, y₀, h y₀)` of a wall chart, `h` injective, and `B` a set which meets the image of the box
of the needle only in the vertical ribbon of half-width `μ / 4` along the curve `z = h y` of the
plane `x = xa`, has no point over the component of the wall through the chart with height in
`[h y₀ - μ, h y₀ + μ]`, and whose points over one component of the wall have distinct heights.
Then the points of `Ξ '' B` over one component of the wall have distinct heights. -/
theorem IsWallChart.needle_height_injective (hψ : IsWallChart o W e ψ) {xa : ℝ} (hxa : xa ≠ 0)
    {h χ : ℝ → ℝ} (hinj : Injective h) {y₀ μ : ℝ} (hμ : 0 < μ)
    (hχ1 : ∀ y, |h y - h y₀| < μ / 2 → χ y = 1) {Ξ : S × ℝ → S × ℝ}
    (hΞ : ∀ q, Ξ (ψ q) = ψ (xShear (needleProfile xa (fun y => 2 * (h y - h y₀) / μ) χ
      fun z => heightCut ((z - h y₀) / μ)) q))
    (hΞ' : ∀ x, x ∉ range ψ → Ξ x = x) {B : Set (S × ℝ)}
    (hB : B ∩ ψ '' needleBox xa h (h y₀) μ ⊆
      ψ '' {q | q 0 = xa ∧ |q 2 - h (q 1)| ≤ μ / 4})
    (hgap : ∀ p ∈ B, p.1 ∈ connectedComponentIn W (e.symm 0) →
      p.2 ∉ Icc (h y₀ - μ) (h y₀ + μ))
    (hdist : ∀ p ∈ B, ∀ q ∈ B, p.1 ∈ W → q.1 ∈ W →
      connectedComponentIn W p.1 = connectedComponentIn W q.1 → p.2 = q.2 → p = q) :
    ∀ p ∈ Ξ '' B, ∀ q ∈ Ξ '' B, p.1 ∈ W → q.1 ∈ W →
      connectedComponentIn W p.1 = connectedComponentIn W q.1 → p.2 = q.2 → p = q := by
  -- the square of the distance of `h y` to `h y₀` at a new wall point
  have hsq : ∀ y : ℝ, 2 * (h y - h y₀) / μ * (2 * (h y - h y₀) / μ) = 1 / 2 →
      (h y - h y₀) * (h y - h y₀) = μ * μ / 8 := by
    intro y hκ
    have h1 : 2 * (h y - h y₀) / μ * (2 * (h y - h y₀) / μ) =
        4 * ((h y - h y₀) * (h y - h y₀)) / (μ * μ) := by
      field_simp
      ring
    rw [h1, div_eq_iff (mul_pos hμ hμ).ne'] at hκ
    linarith
  -- the height of a new wall point is within `μ` of `h y₀`
  have hnear : ∀ y z : ℝ, 2 * (h y - h y₀) / μ * (2 * (h y - h y₀) / μ) = 1 / 2 →
      |z - h y| ≤ μ / 4 → z ∈ Icc (h y₀ - μ) (h y₀ + μ) := by
    intro y z hκ hz
    have hd := hsq y hκ
    have hd' : |h y - h y₀| < μ / 2 := abs_lt.2 ⟨by nlinarith, by nlinarith⟩
    have h1 := abs_le.1 hz
    have h2 := abs_lt.1 hd'
    exact ⟨by linarith, by linarith⟩
  -- a new wall point and a point outside the box have different heights over one component
  have hmixed : ∀ x ∈ B, ∀ x' ∈ B, x ∈ ψ '' needleBox xa h (h y₀) μ →
      x' ∉ ψ '' needleBox xa h (h y₀) μ → (Ξ x).1 ∈ W → (Ξ x').1 ∈ W →
      connectedComponentIn W (Ξ x).1 = connectedComponentIn W (Ξ x').1 →
      (Ξ x).2 = (Ξ x').2 → False := by
    intro x hx x' hx' hbox hbox' hW hW' hc hh
    obtain ⟨y, z, -, hΞx, hκ, hz⟩ :=
      hψ.exists_ribbon_of_needle_mem_wall hxa hμ hχ1 hΞ hB hx hbox hW
    rw [needle_of_notMem hxa hμ hΞ hΞ' hbox'] at hW' hc hh
    have h1 : (ψ !₂[0, y, z]).1 = e.symm !₂[0, y] := by
      rw [hψ.apply_eq]
      simp
    have h2 : (ψ !₂[0, y, z]).2 = z := by
      rw [hψ.height]
      simp
    rw [hΞx, h1, hψ.connectedComponentIn_symm_eq (by simp)] at hc
    rw [hΞx, h2] at hh
    have hmem : x'.1 ∈ connectedComponentIn W (e.symm 0) := by
      rw [hc]
      exact mem_connectedComponentIn hW'
    exact hgap x' hx' hmem (hh ▸ hnear y z hκ hz)
  rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩ hpW hqW hcomp hheight
  by_cases hbox : x ∈ ψ '' needleBox xa h (h y₀) μ <;>
    by_cases hbox' : x' ∈ ψ '' needleBox xa h (h y₀) μ
  · -- two new wall points
    obtain ⟨y, z, -, hΞx, hκ, hz⟩ :=
      hψ.exists_ribbon_of_needle_mem_wall hxa hμ hχ1 hΞ hB hx hbox hpW
    obtain ⟨y', z', -, hΞx', hκ', hz'⟩ :=
      hψ.exists_ribbon_of_needle_mem_wall hxa hμ hχ1 hΞ hB hx' hbox' hqW
    rw [hΞx, hΞx', hψ.height, hψ.height] at hheight
    have hzz : z = z' := by simpa using hheight
    subst hzz
    have hd := hsq y hκ
    have hd' := hsq y' hκ'
    have h1 := abs_le.1 hz
    have h2 := abs_le.1 hz'
    have hyy : h y = h y' := by
      by_contra hne
      have h3 : (h y - h y') * (h y + h y' - 2 * h y₀) = 0 := by linarith
      have h4 : h y + h y' - 2 * h y₀ = 0 :=
        (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 hne)
      have h5 : (h y - h y') * (h y - h y') = μ * μ / 2 := by nlinarith
      have h6 : 0 ≤ (μ / 2 - (h y - h y')) * (μ / 2 + (h y - h y')) :=
        mul_nonneg (by linarith) (by linarith)
      nlinarith
    rw [hΞx, hΞx', hinj hyy]
  · exact (hmixed x hx x' hx' hbox hbox' hpW hqW hcomp hheight).elim
  · exact (hmixed x' hx' x hx hbox' hbox hqW hpW hcomp.symm hheight.symm).elim
  · rw [needle_of_notMem hxa hμ hΞ hΞ' hbox, needle_of_notMem hxa hμ hΞ hΞ' hbox'] at *
    exact hdist x hx x' hx' hpW hqW hcomp hheight

end Skein.KRel
