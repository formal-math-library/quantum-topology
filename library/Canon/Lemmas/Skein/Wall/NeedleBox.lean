/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.WallDisc
import Canon.Lemmas.Skein.Wall.CupDefs
import Canon.Lemmas.Skein.Wall.CoreCrossing
import Canon.Lemmas.Skein.Wall.WallComponents

/-!
# The needle in a wall chart

The needle of size `μ` (`Skein.KRel.needleProfile` with the profiles `κ y = 2 (h y - zc) / μ` and
`ζ z = heightCut ((z - zc) / μ)`) pushes a finger of the plane `x = xa` of a wall chart through
the wall along the curve `z = h y`.  This file collects what the cup move needs of it.

## Main definitions

* `Skein.KRel.needleBox xa h zc μ`: the box `|x| ≤ 3 |xa|`, `|h y - zc| ≤ 3 μ / 2`,
  `|z - zc| ≤ 3 μ` of the chart, outside of which the needle is the identity.

## Main results

* `Skein.KRel.needle_of_notMem`, `Skein.KRel.needle_mem_iff`: a map which is the needle in the
  chart and the identity off the chart fixes the points outside the image of the box and maps
  the image of the box onto itself.
* `Skein.KRel.needle_ribbon`: the needle on the vertical ribbon along the curve `z = h y` of the
  plane `x = xa`.
* `Skein.KRel.IsWallChart.image_wallBall_boxChart`: the image of the box is the image of the
  standard box of the cup move under the chart `(x₀, x₁, z) ↦ (-xa x₀, h⁻¹ (zc + μ ε x₁ / 2),
  zc + μ z)`.
* `Skein.IsVerticalCrossing.congr`, `Skein.KRel.IsWallChart.isVerticalCrossing_ribbon`: vertical
  crossings of bands which are vertical ribbons in a wall chart.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.KRel

/-! ### The box of the needle -/

/-- The box of the needle of size `μ` in the coordinates of the wall chart: the points with
`|x| ≤ 3 |xa|`, `|h y - zc| ≤ 3 μ / 2` and `|z - zc| ≤ 3 μ`. -/
def needleBox (xa : ℝ) (h : ℝ → ℝ) (zc μ : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {q | |q 0| ≤ 3 * |xa| ∧ |h (q 1) - zc| ≤ 3 * μ / 2 ∧ |q 2 - zc| ≤ 3 * μ}

variable {xa zc μ : ℝ} {h χ : ℝ → ℝ}

/-- Outside its box the needle is the identity. -/
theorem needleProfile_of_notMem_needleBox (hxa : xa ≠ 0) (hμ : 0 < μ)
    {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∉ needleBox xa h zc μ) :
    needleProfile xa (fun y => 2 * (h y - zc) / μ) χ (fun z => heightCut ((z - zc) / μ)) q =
      q 0 := by
  by_cases h0 : |q 0| ≤ 3 * |xa|
  · by_cases h1 : |h (q 1) - zc| ≤ 3 * μ / 2
    · have h2 : 3 * μ < |q 2 - zc| := by
        by_contra h2
        exact hq ⟨h0, h1, not_lt.1 h2⟩
      refine needleProfile_of_amplitude_eq_zero xa ?_
      have h3 : 3 ≤ |(q 2 - zc) / μ| := by
        rw [abs_div, abs_of_pos hμ, le_div_iff₀ hμ]
        exact h2.le
      rw [heightCut_of_three_le_abs h3, mul_zero]
    · refine needleProfile_of_amplitude_eq_zero xa ?_
      have h3 : 1 ≤ |2 * (h (q 1) - zc) / μ| := by
        rw [abs_div, abs_of_pos hμ, le_div_iff₀ hμ, abs_mul, abs_two]
        linarith [not_le.1 h1]
      rw [hill_of_one_le_abs h3, zero_mul, zero_mul]
  · exact needleProfile_of_le_abs hxa _ _ _ (not_le.1 h0).le

/-- The needle maps its box into itself. -/
theorem xShear_needleProfile_mem_needleBox (hxa : xa ≠ 0) (hχ01 : ∀ y, χ y ∈ Icc (0 : ℝ) 1)
    {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ needleBox xa h zc μ) :
    xShear (needleProfile xa (fun y => 2 * (h y - zc) / μ) χ
      (fun z => heightCut ((z - zc) / μ))) q ∈ needleBox xa h zc μ := by
  refine ⟨?_, hq.2.1, hq.2.2⟩
  rw [xShear_apply_zero, needleProfile]
  set A : ℝ := hill (2 * (h (q 1) - zc) / μ) * χ (q 1) * heightCut ((q 2 - zc) / μ) with hA
  have hA0 : 0 ≤ A :=
    mul_nonneg (mul_nonneg (hill_nonneg _) (hχ01 _).1) (heightCut_nonneg _)
  have hA1 : A ≤ 1 := by
    have h1 : hill (2 * (h (q 1) - zc) / μ) * χ (q 1) ≤ 1 :=
      mul_le_one₀ (hill_le_one _) (hχ01 _).1 (hχ01 _).2
    exact mul_le_one₀ h1 (heightCut_nonneg _) (heightCut_le_one _)
  have hxa' : 0 < |xa| := abs_pos.2 hxa
  have h3 : |q 0 / -xa| ≤ 3 := by
    rw [abs_div, abs_neg, div_le_iff₀ hxa']
    exact hq.1
  have h4 : |fingerPush (q 0 / -xa)| ≤ 3 := by
    rcases h3.lt_or_eq with h | h
    · exact (abs_fingerPush_lt h).le
    · rw [fingerPush_of_three_le_abs h.ge]
      exact h3
  have h5 : |-xa * fingerPush (q 0 / -xa)| ≤ 3 * |xa| := by
    rw [abs_mul, abs_neg, mul_comm]
    exact mul_le_mul_of_nonneg_right h4 hxa'.le
  calc |(1 - A) * q 0 + A * (-xa * fingerPush (q 0 / -xa))|
      ≤ |(1 - A) * q 0| + |A * (-xa * fingerPush (q 0 / -xa))| := abs_add_le _ _
    _ = (1 - A) * |q 0| + A * |-xa * fingerPush (q 0 / -xa)| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hA0, abs_of_nonneg (sub_nonneg.2 hA1)]
    _ ≤ (1 - A) * (3 * |xa|) + A * (3 * |xa|) :=
        add_le_add (mul_le_mul_of_nonneg_left hq.1 (sub_nonneg.2 hA1))
          (mul_le_mul_of_nonneg_left h5 hA0)
    _ = 3 * |xa| := by ring

/-- On the vertical ribbon of half-width `μ / 2` along the curve `z = h y` of the plane
`x = xa`, where the cut-off `χ` is `1` on the part `|h y - zc| < μ / 2`, the needle pushes the
point over `y` to the plane `x = (1 - 2 hill (2 (h y - zc) / μ)) xa`. -/
theorem needleProfile_ribbon (hxa : xa ≠ 0) (hμ : 0 < μ) {y z : ℝ}
    (hχ : |h y - zc| < μ / 2 → χ y = 1) (hz : |z - h y| ≤ μ / 2) :
    needleProfile xa (fun y => 2 * (h y - zc) / μ) χ (fun z => heightCut ((z - zc) / μ))
      !₂[xa, y, z] = (1 - 2 * hill (2 * (h y - zc) / μ)) * xa := by
  rw [needleProfile_plane hxa _ _ _ (by simp)]
  have e1 : (!₂[xa, y, z] : EuclideanSpace ℝ (Fin 3)) 1 = y := by simp
  have e2 : (!₂[xa, y, z] : EuclideanSpace ℝ (Fin 3)) 2 = z := by simp
  rw [e1, e2]
  by_cases h1 : 1 ≤ |2 * (h y - zc) / μ|
  · rw [hill_of_one_le_abs h1, zero_mul, zero_mul]
  · have h2 : |h y - zc| < μ / 2 := by
      have h3 := not_le.1 h1
      rw [abs_div, abs_of_pos hμ, div_lt_iff₀ hμ, abs_mul, abs_two] at h3
      linarith
    have h4 : |(z - zc) / μ| ≤ 1 := by
      rw [abs_div, abs_of_pos hμ, div_le_iff₀ hμ]
      have h5 : |z - zc| ≤ |z - h y| + |h y - zc| := by
        have := abs_add_le (z - h y) (h y - zc)
        rwa [sub_add_sub_cancel] at this
      linarith
    rw [hχ h2, heightCut_of_abs_le_one h4, mul_one, mul_one]

/-! ### The needle in a chart -/

section Needle

variable {M : Type*} {ψ : EuclideanSpace ℝ (Fin 3) → M} {Ξ : M → M}

/-- A map which is the needle in a chart and the identity off the chart fixes the points outside
the image of the box of the needle. -/
theorem needle_of_notMem (hxa : xa ≠ 0) (hμ : 0 < μ)
    (hΞ : ∀ q, Ξ (ψ q) = ψ (xShear (needleProfile xa (fun y => 2 * (h y - zc) / μ) χ
      fun z => heightCut ((z - zc) / μ)) q))
    (hΞ' : ∀ x, x ∉ range ψ → Ξ x = x) {x : M} (hx : x ∉ ψ '' needleBox xa h zc μ) :
    Ξ x = x := by
  by_cases hr : x ∈ range ψ
  · obtain ⟨q, rfl⟩ := hr
    have hq : q ∉ needleBox xa h zc μ := fun hq => hx (mem_image_of_mem ψ hq)
    rw [hΞ, xShear_of_eq (needleProfile_of_notMem_needleBox hxa hμ hq)]
  · exact hΞ' x hr

/-- A map which is the needle in a chart and the identity off the chart maps a point into the
image of the box of the needle exactly when the point lies in it. -/
theorem needle_mem_iff (hxa : xa ≠ 0) (hμ : 0 < μ) (hχ01 : ∀ y, χ y ∈ Icc (0 : ℝ) 1)
    (hΞ : ∀ q, Ξ (ψ q) = ψ (xShear (needleProfile xa (fun y => 2 * (h y - zc) / μ) χ
      fun z => heightCut ((z - zc) / μ)) q))
    (hΞ' : ∀ x, x ∉ range ψ → Ξ x = x) {x : M} :
    Ξ x ∈ ψ '' needleBox xa h zc μ ↔ x ∈ ψ '' needleBox xa h zc μ := by
  constructor
  · intro hx
    by_contra hx'
    rw [needle_of_notMem hxa hμ hΞ hΞ' hx'] at hx
    exact hx' hx
  · rintro ⟨q, hq, rfl⟩
    rw [hΞ]
    exact mem_image_of_mem ψ (xShear_needleProfile_mem_needleBox hxa hχ01 hq)

/-- A map which is the needle in a chart pushes the points of the vertical ribbon of half-width
`μ / 2` along the curve `z = h y` of the plane `x = xa` to the vertical ribbon along the
finger. -/
theorem needle_ribbon (hxa : xa ≠ 0) (hμ : 0 < μ)
    (hΞ : ∀ q, Ξ (ψ q) = ψ (xShear (needleProfile xa (fun y => 2 * (h y - zc) / μ) χ
      fun z => heightCut ((z - zc) / μ)) q)) {y z : ℝ}
    (hχ : |h y - zc| < μ / 2 → χ y = 1) (hz : |z - h y| ≤ μ / 2) :
    Ξ (ψ !₂[xa, y, z]) = ψ !₂[(1 - 2 * hill (2 * (h y - zc) / μ)) * xa, y, z] := by
  rw [hΞ, xShear, needleProfile_ribbon hxa hμ hχ hz]
  simp

end Needle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-! ### Vertical crossings -/

/-- A band which coincides with a band crossing the wall vertically and transversally, on the
transversal of the crossing and, for the shadows, near it along the band, crosses the wall
vertically and transversally. -/
theorem _root_.Skein.IsVerticalCrossing.congr {W : Set S} {b b' : ℝ × ℝ → S × ℝ} {p : ℝ × ℝ}
    (h : IsVerticalCrossing I W b p) (hp : p.2 ∈ Icc (-1 : ℝ) 1)
    (h1 : ∀ s ∈ Icc (-1 : ℝ) 1, b' (p.1, s) = b (p.1, s))
    (h2 : ∀ᶠ t in 𝓝 p.1, (b' (t, p.2)).1 = (b (t, p.2)).1) : IsVerticalCrossing I W b' p := by
  obtain ⟨ha, hb, U, hU, φ, hφ, hWU, d, hd, hder⟩ := h
  have hpp : b' p = b p := h1 p.2 hp
  refine ⟨fun s hs => ?_, hb.congr fun s hs => by rw [h1 s hs], U, ?_, φ, hφ, hWU, d, hd, ?_⟩
  · rw [h1 s hs, hpp]
    exact ha s hs
  · show U ∈ 𝓝 (b' (p.1, p.2)).1
    rw [h1 p.2 hp]
    exact hU
  · refine hder.congr_of_eventuallyEq ?_
    filter_upwards [h2] with t ht
    simp only [comp_apply, ht]

variable [FiniteDimensional ℝ E] [IsManifold I ∞ S] {o : Manifold.Orientation I S} {W : Set S}
  {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
  {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ}

/-! ### The chart of the box -/

/-- The product of the inverse of the base chart of a wall chart, composed with a map of the
plane, and a change of heights, in the coordinates of the wall chart. -/
theorem IsWallChart.prodMap_symm_comp (hψ : IsWallChart o W e ψ)
    (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (f : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    Prod.map (e.symm ∘ g) f (x, z) = ψ !₂[g x 0, g x 1, f z] := by
  rw [hψ.apply_eq]
  have : (!₂[g x 0, g x 1] : EuclideanSpace ℝ (Fin 2)) = g x := by
    ext i
    fin_cases i <;> rfl
  simp [this]

/-- The image of the standard box under the chart of the box of a cup move is the image under
the wall chart of the box of the needle. -/
theorem IsWallChart.image_wallBall_boxChart (hψ : IsWallChart o W e ψ) (hxa : xa ≠ 0)
    (hμ : 0 < μ) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {hinv : ℝ → ℝ} (h1 : ∀ z, h (hinv z) = z)
    (h2 : ∀ y, hinv (h y) = y) :
    Prod.map (e.symm ∘ fun x : EuclideanSpace ℝ (Fin 2) =>
        !₂[-xa * x 0, hinv (zc + μ * ε * x 1 / 2)]) (fun z => zc + μ * z) '' wallBall =
      ψ '' needleBox xa h zc μ := by
  have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hεabs : |ε| = 1 := by rcases hε with rfl | rfl <;> simp
  have hxa' : 0 < |xa| := abs_pos.2 hxa
  ext p
  constructor
  · rintro ⟨⟨x, z⟩, ⟨hx, hz⟩, rfl⟩
    rw [hψ.prodMap_symm_comp]
    refine mem_image_of_mem ψ ⟨?_, ?_, ?_⟩
    · have : |-xa * x 0| = |xa| * |x 0| := by rw [abs_mul, abs_neg]
      simp only [Matrix.cons_val_zero]
      rw [this]
      nlinarith [hx 0]
    · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, h1]
      rw [add_sub_cancel_left, abs_div, abs_mul, abs_mul, abs_of_pos hμ, hεabs, mul_one, abs_two]
      have := hx 1
      nlinarith
    · simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      rw [add_sub_cancel_left, abs_mul, abs_of_pos hμ]
      have : |z| ≤ 3 := abs_le.2 hz
      nlinarith
  · rintro ⟨q, ⟨hq0, hq1, hq2⟩, rfl⟩
    refine ⟨(!₂[q 0 / -xa, 2 * ε * (h (q 1) - zc) / μ], (q 2 - zc) / μ), ⟨?_, ?_⟩, ?_⟩
    · intro k
      fin_cases k
      · simp only [Fin.zero_eta, Matrix.cons_val_zero]
        rw [abs_div, abs_neg, div_le_iff₀ hxa']
        exact hq0
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [abs_div, abs_of_pos hμ, div_le_iff₀ hμ, abs_mul, abs_mul, abs_two, hεabs]
        linarith
    · rw [mem_Icc, ← abs_le, abs_div, abs_of_pos hμ, div_le_iff₀ hμ]
      exact hq2
    · rw [hψ.prodMap_symm_comp]
      congr 1
      have e0 : -xa * (q 0 / -xa) = q 0 := by field_simp
      have e1 : zc + μ * ε * (2 * ε * (h (q 1) - zc) / μ) / 2 = h (q 1) := by
        have : μ * ε * (2 * ε * (h (q 1) - zc) / μ) / 2 = ε * ε * (h (q 1) - zc) := by
          field_simp
        rw [this, hεε]
        ring
      have e2 : zc + μ * ((q 2 - zc) / μ) = q 2 := by
        have : μ * ((q 2 - zc) / μ) = q 2 - zc := by field_simp
        rw [this]
        ring
      ext i
      fin_cases i
      · simpa using e0
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [e1, h2]
      · simpa using e2

/-! ### Vertical ribbons in a wall chart -/

/-- The points of the wall in the domain of a wall chart lie over one component of the wall. -/
theorem IsWallChart.connectedComponentIn_symm_eq (hψ : IsWallChart o W e ψ)
    {v : EuclideanSpace ℝ (Fin 2)} (hv : v 0 = 0) :
    connectedComponentIn W (e.symm v) = connectedComponentIn W (e.symm 0) := by
  have h0 : e.symm 0 ∈ W := (hψ.symm_mem_wall_iff 0).2 (by simp)
  have hsub := inter_source_subset_connectedComponentIn hψ.isFibreChart.target_eq
    hψ.mem_wall_iff h0 (hψ.symm_mem_source 0)
  exact (connectedComponentIn_eq
    (hsub ⟨(hψ.symm_mem_wall_iff v).2 hv, hψ.symm_mem_source v⟩)).symm

/-- **A vertical ribbon along a curve which crosses the wall.**  A band which, near a
parameter, is in a wall chart the vertical ribbon of half-width `w` along the curve
`s ↦ (Xf s, Yf s, Hf s)`, with `Xf` of nonzero derivative at the parameter, crosses the wall
vertically and transversally there. -/
theorem IsWallChart.isVerticalCrossing_ribbon (hψ : IsWallChart o W e ψ)
    {b : ℝ × ℝ → S × ℝ} {p : ℝ × ℝ} (hp : p.2 ∈ Icc (-1 : ℝ) 1) {Xf Yf Hf : ℝ → ℝ} {w : ℝ}
    (hw : 0 < w)
    (hb : ∀ᶠ s in 𝓝 p.1, ∀ t ∈ Icc (-1 : ℝ) 1, b (s, t) = ψ !₂[Xf s, Yf s, Hf s + w * t])
    {d : ℝ} (hd : d ≠ 0) (hX : HasDerivAt Xf d p.1) : IsVerticalCrossing I W b p := by
  have hb0 : ∀ t ∈ Icc (-1 : ℝ) 1, b (p.1, t) = ψ !₂[Xf p.1, Yf p.1, Hf p.1 + w * t] :=
    hb.self_of_nhds
  have hbp : b p = ψ !₂[Xf p.1, Yf p.1, Hf p.1 + w * p.2] := hb0 p.2 hp
  have hfst : ∀ x y z : ℝ, (ψ !₂[x, y, z]).1 = e.symm !₂[x, y] := fun x y z => by
    rw [hψ.apply_eq]
    simp
  refine ⟨fun s hs => ?_, fun s hs s' hs' hlt => ?_, e.source, ?_, fun z => e z 0,
    hψ.contMDiffOn_chart_zero, ?_, d, hd, ?_⟩
  · rw [hb0 s hs, hbp, hfst, hfst]
  · simp only
    rw [hb0 s hs, hb0 s' hs', hψ.height, hψ.height]
    simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    have := mul_lt_mul_of_pos_left hlt hw
    linarith
  · refine e.open_source.mem_nhds ?_
    show (b (p.1, p.2)).1 ∈ e.source
    rw [hb0 p.2 hp, hfst]
    exact hψ.symm_mem_source _
  · ext z
    exact ⟨fun hz => ⟨hz.2, (hψ.mem_wall_iff z hz.2).1 hz.1⟩,
      fun hz => ⟨(hψ.mem_wall_iff z hz.1).2 hz.2, hz.1⟩⟩
  · refine hX.congr_of_eventuallyEq ?_
    filter_upwards [hb] with s hs
    simp only [comp_apply]
    rw [hs p.2 hp, hfst, hψ.apply_symm]
    simp

end Skein.KRel
