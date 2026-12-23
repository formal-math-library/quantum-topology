/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.ExchangeProfile
import Canon.Lemmas.Skein.Wall.HeightTangle
import Canon.Lemmas.Skein.Wall.HeightVertical
import Canon.Lemmas.Skein.Wall.ThinIsolation
import Canon.Lemmas.Skein.Wall.WallComponents

/-!
# The pictures of a height exchange

Two strands of a tangle cross a wall near each other, the first above the second, in an exchange
chart (`Skein.KRel.IsExchangeChart`): their shadows are the lines `x₁ = 1` and `x₁ = -1` of the
chart and the wall is the line `x₀ = 0`.  This file makes the two pictures of the move
`Skein.StatedTangle.IsWallHeightExchange` out of them: two changes of heights `Φ₁`, `Φ₂` of the
thickened surface, vertical shears `z ↦ z + aᵢ x` near the common height of the two strands,
which carry the thin bands of the tangle over the chart to the two standard strands and to the
standard strands with their heights exchanged on the wall.

## Main results

* `Skein.KRel.exists_shearFamily`: a smooth family of functions of the height which are shifts
  in a window of heights and the identity far from it.
* `Skein.KRel.IsExchangeSetup`: the data of the pictures; `Skein.KRel.IsExchangeProfile`: the
  profile of a shear.
* `Skein.KRel.IsExchangeSetup.mem_image_thin_and_box_iff`: the picture in the standard box.
* `Skein.KRel.IsExchangeSetup.fst_eq_of_shear_eq`, `Skein.KRel.IsExchangeSetup.shear_core_lt`:
  the heights on the wall after a shear are distinct, and in the same order, up to the exchange.
* `Skein.KRel.exists_isWallHeightExchange_of_isExchangeChart`: the two changes of heights, the
  vertical realisations of the two sheared germs, and the height exchange between them.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {n m : ℕ}

/-! ### The family of shears -/

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] [TopologicalSpace S] [ChartedSpace H S] in
/-- **The shears of a window of heights.**  There is a smooth family `F α` of functions of the
height, with positive derivative for `4 |α| ≤ L`, which is the shift `z ↦ z + α` on the heights
within `L / 2` of `h` and does not change the heights at distance at least `L` from `h`;
`F 0` is the identity. -/
theorem exists_shearFamily (h : ℝ) {L : ℝ} (hL : 0 < L) :
    ∃ F : ℝ → ℝ → ℝ, ContDiff ℝ ∞ (fun p : ℝ × ℝ => F p.1 p.2) ∧
      (∀ α, 4 * |α| ≤ L → ∀ z, 0 < deriv (F α) z) ∧
      (∀ α z, 4 * |α| ≤ L → |z - h| ≤ L / 2 → F α z = z + α) ∧
      (∀ α z, L ≤ |z - h| → F α z = z) ∧ ∀ z, F 0 z = z := by
  let χ : ContDiffBump h := ⟨3 * L / 4, L, by positivity, by linarith⟩
  have hχ : ContDiff ℝ ∞ χ := χ.contDiff
  have hone : ∀ y, |y - h| ≤ 3 * L / 4 → χ y = 1 := fun y hy =>
    χ.one_of_mem_closedBall (by rw [Metric.mem_closedBall, Real.dist_eq]; exact hy)
  have hzero : ∀ y, L ≤ |y - h| → χ y = 0 := fun y hy =>
    χ.zero_of_le_dist (by rw [Real.dist_eq]; exact hy)
  obtain ⟨M, hMb⟩ := (hχ.continuous_deriv (by simp)).bounded_above_of_compact_support
    χ.hasCompactSupport.deriv
  have hMb' : ∀ z, |deriv χ z| ≤ M := fun z => by simpa using hMb z
  obtain ⟨N, hN⟩ := exists_nat_gt (L / 4 * M)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hMb' 0)
  have hN0 : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
  refine ⟨fun α z => shearIter χ N N α z, contDiff_shearIter hχ N N, fun α hα z => ?_,
    fun α z hα hz => ?_, fun α z hz => ?_, fun z => ?_⟩
  · exact deriv_shearIter_pos hχ hMb'
      (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith) hM0) hN) N z
  · show shearIter χ N N α z = z + α
    rw [shearIter_of_eq_one (r := 3 * L / 4) hone le_rfl (by linarith),
      mul_div_cancel₀ _ hN0.ne']
  · exact shearIter_of_eq_zero N N α (hzero z hz)
  · exact shearIter_zero_left χ N N z

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- A family of shears of the heights, applied over each point of the surface with a parameter
which is a smooth function on the surface vanishing on the boundary, is a change of heights. -/
theorem isFibreHeightChange_of_shearFamily {F : ℝ → ℝ → ℝ} {L : ℝ}
    (hF : ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 p.2)
    (hpos : ∀ α, 4 * |α| ≤ L → ∀ z, 0 < deriv (F α) z) (h0 : ∀ z, F 0 z = z)
    {a : S → ℝ} (ha : ContMDiff I 𝓘(ℝ) ∞ a) (hbd : ∀ x ∈ I.boundary S, a x = 0)
    (hM : ∀ x, 4 * |a x| ≤ L) : IsFibreHeightChange I fun x z => F (a x) z := by
  refine ⟨?_, fun x z => hpos (a x) (hM x) z, fun x hx z => ?_⟩
  · have h1 : ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞ fun q : S × ℝ => (a q.1, q.2) :=
      (ha.comp contMDiff_fst).prodMk_space contMDiff_snd
    exact hF.contMDiff.comp h1
  · rw [hbd x hx, h0]

/-! ### The standard box and the standard strands in a wall chart -/

section Coordinates

variable {o : Manifold.Orientation I S} {W : Set S}
  {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ}

/-- The image of a set of the thickened plane under the inverse of the base chart of a wall chart
and the change of heights `ζ ↦ hc + 4 w ζ`, in the coordinates of the chart. -/
theorem IsWallChart.mem_image_prodMap_symm_iff (hψ : IsWallChart o W e ψ) {hc w : ℝ}
    (hw : 0 < w) (A : Set (EuclideanSpace ℝ (Fin 2) × ℝ)) {p : S × ℝ} :
    p ∈ Prod.map e.symm (fun ζ : ℝ => hc + 4 * w * ζ) '' A ↔
      p.1 ∈ e.source ∧ (e p.1, (p.2 - hc) / (4 * w)) ∈ A := by
  constructor
  · rintro ⟨⟨v, ζ⟩, hA, rfl⟩
    refine ⟨hψ.symm_mem_source v, ?_⟩
    have h1 : (hc + 4 * w * ζ - hc) / (4 * w) = ζ := by field_simp; ring
    simp only [Prod.map_apply]
    rw [hψ.apply_symm, h1]
    exact hA
  · rintro ⟨hsrc, hA⟩
    refine ⟨_, hA, Prod.ext (e.left_inv hsrc) ?_⟩
    simp only [Prod.map_apply]
    field_simp
    ring

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] [TopologicalSpace S] [ChartedSpace H S] in
/-- A height `hc + 4 w ζ` is within `w` of `hc + 4 w ζ₀` exactly when `ζ` is within `1/4` of
`ζ₀`. -/
theorem abs_rescaled_sub_le_iff {w : ℝ} (hw : 0 < w) (hc ζ ζ₀ : ℝ) :
    |hc + 4 * w * ζ - (hc + 4 * w * ζ₀)| ≤ w ↔ |ζ - ζ₀| ≤ 1 / 4 := by
  have h1 : hc + 4 * w * ζ - (hc + 4 * w * ζ₀) = 4 * w * (ζ - ζ₀) := by ring
  rw [h1, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 * w)]
  constructor <;> intro h <;> nlinarith [abs_nonneg (ζ - ζ₀)]

/-- The image of the standard box in the coordinates of a wall chart. -/
theorem IsWallChart.mem_image_wallBall_iff (hψ : IsWallChart o W e ψ) {hc w : ℝ} (hw : 0 < w)
    {p : S × ℝ} :
    p ∈ Prod.map e.symm (fun ζ : ℝ => hc + 4 * w * ζ) '' wallBall ↔
      p.1 ∈ e.source ∧ |e p.1 0| ≤ 3 ∧ |e p.1 1| ≤ 3 ∧ |p.2 - hc| ≤ 12 * w := by
  rw [hψ.mem_image_prodMap_symm_iff hw]
  obtain ⟨ζ, hζ⟩ : ∃ ζ, p.2 = hc + 4 * w * ζ := ⟨(p.2 - hc) / (4 * w), by field_simp; ring⟩
  have h1 : (p.2 - hc) / (4 * w) = ζ := by rw [hζ]; field_simp; ring
  have h2 : |p.2 - hc| ≤ 12 * w ↔ |ζ| ≤ 3 := by
    have h3 : p.2 - hc = 4 * w * ζ := by rw [hζ]; ring
    rw [h3, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 * w)]
    constructor <;> intro h <;> nlinarith [abs_nonneg ζ]
  rw [h1, h2]
  have h3 : ((e p.1, ζ) ∈ wallBall) ↔ (∀ k, |e p.1 k| ≤ 3) ∧ ζ ∈ Icc (-3 : ℝ) 3 := Iff.rfl
  rw [h3, Fin.forall_fin_two, mem_Icc, abs_le (a := ζ)]
  tauto

/-- The image of the two standard strands in the coordinates of a wall chart. -/
theorem IsWallChart.mem_image_wallStrands_iff (hψ : IsWallChart o W e ψ) {hc w : ℝ} (hw : 0 < w)
    {p : S × ℝ} :
    p ∈ Prod.map e.symm (fun ζ : ℝ => hc + 4 * w * ζ) '' (wallStrands ∩ wallBall) ↔
      p.1 ∈ e.source ∧ |e p.1 0| ≤ 3 ∧
        ((e p.1 1 = 1 ∧ |p.2 - (hc + 2 * w)| ≤ w) ∨
          (e p.1 1 = -1 ∧ |p.2 - (hc - 2 * w)| ≤ w)) := by
  rw [hψ.mem_image_prodMap_symm_iff hw]
  obtain ⟨ζ, hζ⟩ : ∃ ζ, p.2 = hc + 4 * w * ζ := ⟨(p.2 - hc) / (4 * w), by field_simp; ring⟩
  have h1 : (p.2 - hc) / (4 * w) = ζ := by rw [hζ]; field_simp; ring
  have e1 : |p.2 - (hc + 2 * w)| ≤ w ↔ |ζ - 1 / 2| ≤ 1 / 4 := by
    rw [hζ, ← abs_rescaled_sub_le_iff hw hc ζ (1 / 2)]
    ring_nf
  have e2 : |p.2 - (hc - 2 * w)| ≤ w ↔ |ζ + 1 / 2| ≤ 1 / 4 := by
    rw [hζ, show ζ + 1 / 2 = ζ - (-1 / 2) by ring, ← abs_rescaled_sub_le_iff hw hc ζ (-1 / 2)]
    ring_nf
  rw [h1, e1, e2]
  have h3 : ((e p.1, ζ) ∈ wallStrands ∩ wallBall) ↔
      ((e p.1 1 = 1 ∧ |ζ - 1 / 2| ≤ 1 / 4) ∨ (e p.1 1 = -1 ∧ |ζ + 1 / 2| ≤ 1 / 4)) ∧
        (∀ k, |e p.1 k| ≤ 3) ∧ ζ ∈ Icc (-3 : ℝ) 3 := Iff.rfl
  rw [h3, Fin.forall_fin_two, mem_Icc]
  constructor
  · rintro ⟨hs, h, ⟨h0, -⟩, -⟩
    exact ⟨hs, h0, h⟩
  · rintro ⟨hs, h0, h⟩
    refine ⟨hs, h, ⟨h0, ?_⟩, ?_⟩
    · rcases h with h | h <;> rw [h.1] <;> norm_num
    · rcases h with h | h <;> constructor <;> linarith [(abs_le.1 h.2).1, (abs_le.1 h.2).2]

/-- The image of the two standard strands with their heights exchanged on the wall, in the
coordinates of a wall chart. -/
theorem IsWallChart.mem_image_wallStrandsExchanged_iff (hψ : IsWallChart o W e ψ) {hc w : ℝ}
    (hw : 0 < w) {p : S × ℝ} :
    p ∈ Prod.map e.symm (fun ζ : ℝ => hc + 4 * w * ζ) '' (wallStrandsExchanged ∩ wallBall) ↔
      p.1 ∈ e.source ∧ |e p.1 0| ≤ 3 ∧
        ((e p.1 1 = 1 ∧ |p.2 - (hc + 4 * w *
            (1 / 2 - Real.smoothTransition (1 - e p.1 0 * e p.1 0)))| ≤ w) ∨
          (e p.1 1 = -1 ∧ |p.2 - (hc - 4 * w *
            (1 / 2 - Real.smoothTransition (1 - e p.1 0 * e p.1 0)))| ≤ w)) := by
  rw [hψ.mem_image_prodMap_symm_iff hw]
  obtain ⟨ζ, hζ⟩ : ∃ ζ, p.2 = hc + 4 * w * ζ := ⟨(p.2 - hc) / (4 * w), by field_simp; ring⟩
  have h1 : (p.2 - hc) / (4 * w) = ζ := by rw [hζ]; field_simp; ring
  set r := 1 / 2 - Real.smoothTransition (1 - e p.1 0 * e p.1 0) with hr
  have hr1 : |r| ≤ 1 / 2 := by
    rw [abs_le]
    constructor <;>
      linarith [Real.smoothTransition.nonneg (1 - e p.1 0 * e p.1 0),
        Real.smoothTransition.le_one (1 - e p.1 0 * e p.1 0)]
  have e1 : |p.2 - (hc + 4 * w * r)| ≤ w ↔ |ζ - r| ≤ 1 / 4 := by
    rw [hζ, abs_rescaled_sub_le_iff hw hc ζ r]
  have e2 : |p.2 - (hc - 4 * w * r)| ≤ w ↔ |ζ + r| ≤ 1 / 4 := by
    rw [hζ, show ζ + r = ζ - (-r) by ring, ← abs_rescaled_sub_le_iff hw hc ζ (-r)]
    ring_nf
  rw [h1, e1, e2]
  have h3 : ((e p.1, ζ) ∈ wallStrandsExchanged ∩ wallBall) ↔
      ((e p.1 1 = 1 ∧ |ζ - r| ≤ 1 / 4) ∨ (e p.1 1 = -1 ∧ |ζ + r| ≤ 1 / 4)) ∧
        (∀ k, |e p.1 k| ≤ 3) ∧ ζ ∈ Icc (-3 : ℝ) 3 := Iff.rfl
  rw [h3, Fin.forall_fin_two, mem_Icc]
  constructor
  · rintro ⟨hs, h, ⟨h0, -⟩, -⟩
    exact ⟨hs, h0, h⟩
  · rintro ⟨hs, h0, h⟩
    refine ⟨hs, h, ⟨h0, ?_⟩, ?_⟩
    · rcases h with h | h <;> rw [h.1] <;> norm_num
    · rcases h with h | h <;> constructor <;>
        linarith [(abs_le.1 h.2).1, (abs_le.1 h.2).2, (abs_le.1 hr1).1, (abs_le.1 hr1).2]

end Coordinates

/-! ### Thin bands -/

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] [TopologicalSpace S] [ChartedSpace H S] in
/-- The points of the thin bands of width `w`: the points of the bands at distance at most `w`
from the cores across the bands. -/
theorem mem_bandSystemSet_thinBand_iff {c' : Fin n → ℝ × ℝ → S × ℝ}
    {a' : Fin m → ℝ × ℝ → S × ℝ} {w : ℝ} (hw : 0 < w) {q : S × ℝ} :
    q ∈ bandSystemSet (thinBand w c') (thinBand w a') ↔
      ∃ k, ∃ s ∈ coreDom (n := n) (m := m) k, ∃ t, |t| ≤ w ∧ Sum.elim c' a' k (s, t) = q := by
  constructor
  · rintro (⟨i, s, t, ht, rfl⟩ | hq)
    · refine ⟨Sum.inl i, s, mem_univ _, w * t, ?_, (thinBand_apply w c' i s t).symm⟩
      rw [abs_mul, abs_of_pos hw]
      exact mul_le_of_le_one_right hw.le ht
    · obtain ⟨j, ⟨s, t⟩, ⟨hs, ht⟩, rfl⟩ := mem_iUnion.1 hq
      refine ⟨Sum.inr j, s, hs, w * t, ?_, (thinBand_apply w a' j s t).symm⟩
      rw [abs_mul, abs_of_pos hw]
      exact mul_le_of_le_one_right hw.le (abs_le.2 ht)
  · rintro ⟨k, s, hs, t, ht, rfl⟩
    have ht' : |t / w| ≤ 1 := by
      rw [abs_div, abs_of_pos hw, div_le_one hw]
      exact ht
    have hwt : w * (t / w) = t := by field_simp
    rcases k with i | j
    · refine Or.inl ⟨i, s, t / w, ht', ?_⟩
      rw [thinBand_apply, hwt]
      rfl
    · refine Or.inr (mem_iUnion.2 ⟨j, (s, t / w), ⟨hs, abs_le.1 ht'⟩, ?_⟩)
      rw [thinBand_apply, hwt]
      rfl

/-! ### The data of the pictures -/

/-- The profile of a shear of an exchange chart: the function `a` on the surface vanishes off the
chart, is bounded by `L / 16`, and over the segments `|x₀| ≤ 4` of the lines `x₁ = 1`, `x₁ = -1`
it is the difference between the heights `hc ± 4 w ρ(x₀)` and the heights `ζ₁`, `ζ₂` of the two
arcs; `ρ` is bounded by `1/2` and is `± 1/2` on the wall. -/
structure IsExchangeProfile [TopologicalSpace S]
    (e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))) (ζ₁ ζ₂ : ℝ → ℝ) (hc L w : ℝ)
    (a : S → ℝ) (ρ : ℝ → ℝ) : Prop where
  /-- The profile vanishes off the chart. -/
  off : ∀ x, x ∉ e.source → a x = 0
  /-- The profile is small. -/
  bound : ∀ x, 16 * |a x| ≤ L
  /-- The profile over the line `x₁ = 1`. -/
  line₁ : ∀ x ∈ e.source, |e x 0| ≤ 4 → e x 1 = 1 → a x = hc + 4 * w * ρ (e x 0) - ζ₁ (e x 0)
  /-- The profile over the line `x₁ = -1`. -/
  line₂ : ∀ x ∈ e.source, |e x 0| ≤ 4 → e x 1 = -1 → a x = hc - 4 * w * ρ (e x 0) - ζ₂ (e x 0)
  /-- The standard heights stay in the standard box. -/
  abs_le : ∀ x, |ρ x| ≤ 1 / 2
  /-- On the wall the two standard heights are `1/2` and `-1/2`, in one of the two orders. -/
  zero : ρ 0 = 1 / 2 ∨ ρ 0 = -1 / 2

/-- The data of the pictures of a height exchange: an exchange chart for two wall points `p₁`
above `p₂` of a germ `(c, a)`, close in height and isolated in height on their component of the
wall; a framing `(c', a')` of the cores and a width `w` such that the band is the vertical band
with unit speed over the two arcs, the points of the thin bands over the chart near the height of
the two points lie on the two arcs, the heights of the thin bands are close to those of the
cores, and the thin bands meet the wall in vertical segments through the wall points of the
cores; and a family `F` of shears of the heights in the window of size `L / 2` around `z₂`. -/
structure IsExchangeSetup [TopologicalSpace S] (W : Set S)
    (e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2)))
    (c c' : Fin n → ℝ × ℝ → S × ℝ) (a a' : Fin m → ℝ × ℝ → S × ℝ) (k₁ k₂ : Fin n ⊕ Fin m)
    (s₁ s₂ α₁ β₁ α₂ β₂ : ℝ) (ζ₁ ζ₂ : ℝ → ℝ) (z₁ z₂ hc L w : ℝ) (F : ℝ → ℝ → ℝ) : Prop where
  /-- The exchange chart. -/
  chart : IsExchangeChart e c a k₁ k₂ α₁ β₁ α₂ β₂ ζ₁ ζ₂ z₂ L
  /-- The first wall point lies on the first arc. -/
  mem₁ : s₁ ∈ Icc α₁ β₁
  /-- The second wall point lies on the second arc. -/
  mem₂ : s₂ ∈ Icc α₂ β₂
  /-- The first point is a wall point. -/
  wall₁ : (core c a k₁ s₁).1 ∈ W
  /-- The second point is a wall point. -/
  wall₂ : (core c a k₂ s₂).1 ∈ W
  /-- The height of the first wall point. -/
  height_eq₁ : (core c a k₁ s₁).2 = z₁
  /-- The height of the second wall point. -/
  height_eq₂ : (core c a k₂ s₂).2 = z₂
  /-- The middle height. -/
  center : 2 * hc = z₁ + z₂
  /-- The first wall point is above the second. -/
  lt : z₂ < z₁
  /-- The two wall points are close in height. -/
  close : 32 * (z₁ - z₂) ≤ L
  /-- The heights of the first arc are close to the height of the first wall point. -/
  height₁ : ∀ x ∈ Icc (-5 : ℝ) 5, |ζ₁ x - z₁| ≤ L / 32
  /-- The heights of the second arc are close to the height of the second wall point. -/
  height₂ : ∀ x ∈ Icc (-5 : ℝ) 5, |ζ₂ x - z₂| ≤ L / 32
  /-- The two wall points are isolated in height on their component of the wall. -/
  iso : ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, (core c a k s).1 ∈ W →
    connectedComponentIn W (core c a k s).1 = connectedComponentIn W (core c a k₂ s₂).1 →
    |(core c a k s).2 - z₂| ≤ L → SameParam k k₁ s s₁ ∨ SameParam k k₂ s s₂
  /-- The width is positive. -/
  width_pos : 0 < w
  /-- The width is small. -/
  width_le : 128 * w ≤ L
  /-- The framing has the cores of the germ. -/
  core_eq : ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, Sum.elim c' a' k (s, 0) = core c a k s
  /-- The band is vertical with unit speed over the first arc. -/
  arc₁ : ∀ s ∈ Icc α₁ β₁, ∀ t : ℝ, |t| ≤ w →
    Sum.elim c' a' k₁ (s, t) = ((core c a k₁ s).1, (core c a k₁ s).2 + t)
  /-- The band is vertical with unit speed over the second arc. -/
  arc₂ : ∀ s ∈ Icc α₂ β₂, ∀ t : ℝ, |t| ≤ w →
    Sum.elim c' a' k₂ (s, t) = ((core c a k₂ s).1, (core c a k₂ s).2 + t)
  /-- The closed bands are periodic. -/
  periodic : ∀ k k' s s' t, SameParam k k' s s' →
    Sum.elim c' a' k (s, t) = Sum.elim c' a' k' (s', t)
  /-- The points of the thin bands over the chart near the height `z₂` lie on the two arcs. -/
  thin_iso : ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, ∀ t : ℝ, |t| ≤ w →
    (Sum.elim c' a' k (s, t)).1 ∈ e.source → |e (Sum.elim c' a' k (s, t)).1 0| ≤ 4 →
    |e (Sum.elim c' a' k (s, t)).1 1| ≤ 4 → 2 * |(Sum.elim c' a' k (s, t)).2 - z₂| ≤ L →
    (∃ s' ∈ Icc α₁ β₁, SameParam k k₁ s s') ∨ ∃ s' ∈ Icc α₂ β₂, SameParam k k₂ s s'
  /-- The heights of the thin bands are close to the heights of the cores. -/
  thin_height : ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, ∀ t : ℝ, |t| ≤ w →
    4 * |(Sum.elim c' a' k (s, t)).2 - (core c a k s).2| ≤ L
  /-- The thin bands over two different wall points of one component of the wall have no common
  height. -/
  thin_gap : ∀ k k', ∀ s ∈ coreDom (n := n) (m := m) k, ∀ s' ∈ coreDom (n := n) (m := m) k',
    ∀ t t' : ℝ, |t| ≤ w → |t'| ≤ w → (core c a k s).1 ∈ W → (core c a k' s').1 ∈ W →
    connectedComponentIn W (core c a k s).1 = connectedComponentIn W (core c a k' s').1 →
    ¬SameParam k k' s s' →
    (Sum.elim c' a' k (s, t)).2 ≠ (Sum.elim c' a' k' (s', t')).2
  /-- The thin bands meet the wall in vertical segments through the wall points of the cores. -/
  crossing : ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, ∀ t : ℝ, |t| ≤ w →
    (Sum.elim c' a' k (s, t)).1 ∈ W → (core c a k s).1 = (Sum.elim c' a' k (s, t)).1
  /-- The shears are increasing. -/
  shear_mono : ∀ α, 16 * |α| ≤ L → StrictMono (F α)
  /-- The shears are shifts in the window. -/
  shear_shift : ∀ α z, 16 * |α| ≤ L → 4 * |z - z₂| ≤ L → F α z = z + α
  /-- The shears fix the heights off the window. -/
  shear_fix : ∀ α z, L ≤ 2 * |z - z₂| → F α z = z
  /-- The shear of parameter `0` is the identity. -/
  shear_zero : ∀ z, F 0 z = z

namespace IsExchangeSetup

variable {o : Manifold.Orientation I S} {W : Set S}
  {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ}
  {c c' : Fin n → ℝ × ℝ → S × ℝ} {a a' : Fin m → ℝ × ℝ → S × ℝ} {k₁ k₂ : Fin n ⊕ Fin m}
  {s₁ s₂ α₁ β₁ α₂ β₂ : ℝ} {ζ₁ ζ₂ : ℝ → ℝ} {z₁ z₂ hc L w : ℝ} {F : ℝ → ℝ → ℝ}
  {a₀ : S → ℝ} {ρ : ℝ → ℝ}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] [ChartedSpace H S] in
/-- The shear over a point of the first arc. -/
theorem apply_arc₁ (h : IsExchangeSetup W e c c' a a' k₁ k₂ s₁ s₂ α₁ β₁ α₂ β₂ ζ₁ ζ₂ z₁ z₂ hc L w F)
    (hp : IsExchangeProfile e ζ₁ ζ₂ hc L w a₀ ρ) {s : ℝ} (hs : s ∈ Icc α₁ β₁)
    (h4 : |e (core c a k₁ s).1 0| ≤ 4) {t : ℝ} (ht : |t| ≤ w) :
    F (a₀ (core c a k₁ s).1) ((core c a k₁ s).2 + t) =
      hc + 4 * w * ρ (e (core c a k₁ s).1 0) + t := by
  obtain ⟨hsrc, h5, hx1, hZ⟩ := h.chart.arc₁ s hs
  have hh := h.height₁ _ (abs_le.1 h5)
  rw [← hZ] at hh
  have h1 := abs_le.1 hh
  have h2 := abs_le.1 ht
  have h3 := h.lt
  have h5' := h.close
  have h6 := h.width_le
  rw [h.shear_shift _ _ (hp.bound _) (by
    rw [← abs_of_pos (by norm_num : (0 : ℝ) < 4), ← abs_mul, abs_le]
    constructor <;> linarith), hp.line₁ _ hsrc h4 hx1, hZ]
  ring

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] [ChartedSpace H S] in
/-- The shear over a point of the second arc. -/
theorem apply_arc₂ (h : IsExchangeSetup W e c c' a a' k₁ k₂ s₁ s₂ α₁ β₁ α₂ β₂ ζ₁ ζ₂ z₁ z₂ hc L w F)
    (hp : IsExchangeProfile e ζ₁ ζ₂ hc L w a₀ ρ) {s : ℝ} (hs : s ∈ Icc α₂ β₂)
    (h4 : |e (core c a k₂ s).1 0| ≤ 4) {t : ℝ} (ht : |t| ≤ w) :
    F (a₀ (core c a k₂ s).1) ((core c a k₂ s).2 + t) =
      hc - 4 * w * ρ (e (core c a k₂ s).1 0) + t := by
  obtain ⟨hsrc, h5, hx1, hZ⟩ := h.chart.arc₂ s hs
  have hh := h.height₂ _ (abs_le.1 h5)
  rw [← hZ] at hh
  have h1 := abs_le.1 hh
  have h2 := abs_le.1 ht
  have h3 := h.lt
  have h5' := h.close
  have h6 := h.width_le
  rw [h.shear_shift _ _ (hp.bound _) (by
    rw [← abs_of_pos (by norm_num : (0 : ℝ) < 4), ← abs_mul, abs_le]
    constructor <;> linarith), hp.line₂ _ hsrc h4 hx1, hZ]
  ring

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] [ChartedSpace H S] in
/-- The size of the window is positive. -/
theorem pos (h : IsExchangeSetup W e c c' a a' k₁ k₂ s₁ s₂ α₁ β₁ α₂ β₂ ζ₁ ζ₂ z₁ z₂ hc L w F) :
    0 < L := by
  linarith [h.lt, h.close]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] [ChartedSpace H S] in
/-- The shear over a point of the thin bands over the chart, near the height `z₂`: the point
lies on the transversal of one of the two arcs, over the line `x₁ = ε`, `ε = ± 1`, and goes to
the height `hc + ε 4 w ρ(x₀) + t`. -/
theorem apply_thin (h : IsExchangeSetup W e c c' a a' k₁ k₂ s₁ s₂ α₁ β₁ α₂ β₂ ζ₁ ζ₂ z₁ z₂ hc L w F)
    (hp : IsExchangeProfile e ζ₁ ζ₂ hc L w a₀ ρ) {k : Fin n ⊕ Fin m} {s : ℝ}
    (hs : s ∈ coreDom (n := n) (m := m) k) {t : ℝ} (ht : |t| ≤ w)
    (hsrc : (Sum.elim c' a' k (s, t)).1 ∈ e.source)
    (h0 : |e (Sum.elim c' a' k (s, t)).1 0| ≤ 4) (h1 : |e (Sum.elim c' a' k (s, t)).1 1| ≤ 4)
    (hz : 2 * |(Sum.elim c' a' k (s, t)).2 - z₂| ≤ L) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ e (Sum.elim c' a' k (s, t)).1 1 = ε ∧
      F (a₀ (Sum.elim c' a' k (s, t)).1) (Sum.elim c' a' k (s, t)).2 =
        hc + ε * (4 * w * ρ (e (Sum.elim c' a' k (s, t)).1 0)) + t := by
  rcases h.thin_iso k s hs t ht hsrc h0 h1 hz with ⟨s', hs', hsp⟩ | ⟨s', hs', hsp⟩
  · have hq : Sum.elim c' a' k (s, t) = ((core c a k₁ s').1, (core c a k₁ s').2 + t) :=
      (h.periodic _ _ _ _ t hsp).trans (h.arc₁ s' hs' t ht)
    rw [hq] at h0 ⊢
    refine ⟨1, Or.inl rfl, (h.chart.arc₁ s' hs').2.2.1, ?_⟩
    rw [h.apply_arc₁ hp hs' h0 ht]
    ring
  · have hq : Sum.elim c' a' k (s, t) = ((core c a k₂ s').1, (core c a k₂ s').2 + t) :=
      (h.periodic _ _ _ _ t hsp).trans (h.arc₂ s' hs' t ht)
    rw [hq] at h0 ⊢
    refine ⟨-1, Or.inr rfl, (h.chart.arc₂ s' hs').2.2.1, ?_⟩
    rw [h.apply_arc₂ hp hs' h0 ht]
    ring

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] [ChartedSpace H S] in
/-- A height which a small shear carries near `z₂` is in the window where the shear is a
shift. -/
theorem abs_sub_le_of_abs_shear_sub_le
    (h : IsExchangeSetup W e c c' a a' k₁ k₂ s₁ s₂ α₁ β₁ α₂ β₂ ζ₁ ζ₂ z₁ z₂ hc L w F) {α z : ℝ}
    (hα : 16 * |α| ≤ L) (hz : 16 * |F α z - z₂| ≤ 3 * L) : 4 * |z - z₂| ≤ L := by
  have hL := h.pos
  have hα' := abs_le.1 (by linarith : |α| ≤ L / 16)
  have hz' := abs_le.1 (by linarith : |F α z - z₂| ≤ 3 * L / 16)
  have hup : F α (z₂ + L / 4) = z₂ + L / 4 + α := by
    refine h.shear_shift α _ hα ?_
    rw [add_sub_cancel_left, abs_of_pos (by positivity)]
    linarith
  have hdown : F α (z₂ - L / 4) = z₂ - L / 4 + α := by
    refine h.shear_shift α _ hα ?_
    rw [sub_sub_cancel_left, abs_neg, abs_of_pos (by positivity)]
    linarith
  have hle : |z - z₂| ≤ L / 4 := by
    rw [abs_le]
    constructor
    · by_contra hcon
      have := h.shear_mono α hα (by linarith : z < z₂ - L / 4)
      linarith
    · by_contra hcon
      have := h.shear_mono α hα (by linarith : z₂ + L / 4 < z)
      linarith
  linarith

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] [ChartedSpace H S] in
/-- **The picture in the box.**  The points of the sheared thin bands in the image of the
standard box are the two ribbons of half-width `w` over the segments `|x₀| ≤ 3` of the lines
`x₁ = 1`, `x₁ = -1`, around the heights `hc + 4 w ρ(x₀)` and `hc - 4 w ρ(x₀)`. -/
theorem mem_image_thin_and_box_iff
    (h : IsExchangeSetup W e c c' a a' k₁ k₂ s₁ s₂ α₁ β₁ α₂ β₂ ζ₁ ζ₂ z₁ z₂ hc L w F)
    (hp : IsExchangeProfile e ζ₁ ζ₂ hc L w a₀ ρ) {p : S × ℝ} :
    (p ∈ heightMap (fun x z => F (a₀ x) z) '' bandSystemSet (thinBand w c') (thinBand w a') ∧
      p.1 ∈ e.source ∧ |e p.1 0| ≤ 3 ∧ |e p.1 1| ≤ 3 ∧ |p.2 - hc| ≤ 12 * w) ↔
    p.1 ∈ e.source ∧ |e p.1 0| ≤ 3 ∧
      ((e p.1 1 = 1 ∧ |p.2 - (hc + 4 * w * ρ (e p.1 0))| ≤ w) ∨
        (e p.1 1 = -1 ∧ |p.2 - (hc - 4 * w * ρ (e p.1 0))| ≤ w)) := by
  have hL := h.pos
  have hw := h.width_pos
  have hwL := h.width_le
  have hcen := h.center
  have hlt := h.lt
  have hclose := h.close
  constructor
  · rintro ⟨⟨q, hq, rfl⟩, hsrc, h0, h1, h2⟩
    obtain ⟨k, s, hs, t, ht, rfl⟩ := (mem_bandSystemSet_thinBand_iff hw).1 hq
    simp only [heightMap_fst, heightMap_snd] at hsrc h0 h1 h2 ⊢
    have h2' := abs_le.1 h2
    have hwin : 4 * |(Sum.elim c' a' k (s, t)).2 - z₂| ≤ L := by
      refine h.abs_sub_le_of_abs_shear_sub_le (α := a₀ (Sum.elim c' a' k (s, t)).1)
        (hp.bound _) ?_
      have : |F (a₀ (Sum.elim c' a' k (s, t)).1) (Sum.elim c' a' k (s, t)).2 - z₂| ≤
          3 * L / 16 := by
        rw [abs_le]
        constructor <;> linarith
      linarith
    obtain ⟨ε, hε, hx1, hF⟩ := h.apply_thin hp hs ht hsrc (h0.trans (by norm_num))
      (h1.trans (by norm_num)) (by linarith [abs_nonneg ((Sum.elim c' a' k (s, t)).2 - z₂)])
    refine ⟨hsrc, h0, ?_⟩
    rcases hε with rfl | rfl
    · refine Or.inl ⟨hx1, ?_⟩
      rw [hF]
      have : hc + 1 * (4 * w * ρ (e (Sum.elim c' a' k (s, t)).1 0)) + t -
          (hc + 4 * w * ρ (e (Sum.elim c' a' k (s, t)).1 0)) = t := by ring
      rw [this]
      exact ht
    · refine Or.inr ⟨hx1, ?_⟩
      rw [hF]
      have : hc + -1 * (4 * w * ρ (e (Sum.elim c' a' k (s, t)).1 0)) + t -
          (hc - 4 * w * ρ (e (Sum.elim c' a' k (s, t)).1 0)) = t := by ring
      rw [this]
      exact ht
  · rintro ⟨hsrc, h0, hcase⟩
    have h0' := abs_le.1 h0
    have hρ := abs_le.1 (hp.abs_le (e p.1 0))
    have hmem5 : e p.1 0 ∈ Icc (-5 : ℝ) 5 := ⟨by linarith, by linarith⟩
    rcases hcase with ⟨h1, ht⟩ | ⟨h1, ht⟩
    · obtain ⟨s, hs, hsx⟩ := h.chart.surj₁ _ hmem5
      obtain ⟨hsrc', -, hx1, -⟩ := h.chart.arc₁ s hs
      have hx : (core c a k₁ s).1 = p.1 := by
        refine e.injOn hsrc' hsrc ?_
        ext i
        fin_cases i
        · exact hsx
        · exact hx1.trans h1.symm
      have h4 : |e (core c a k₁ s).1 0| ≤ 4 := by rw [hsx]; exact h0.trans (by norm_num)
      have hq := h.arc₁ s hs _ ht
      have hF := h.apply_arc₁ hp hs h4 ht
      have ht' := abs_le.1 ht
      refine ⟨⟨Sum.elim c' a' k₁ (s, p.2 - (hc + 4 * w * ρ (e p.1 0))),
        (mem_bandSystemSet_thinBand_iff hw).2 ⟨k₁, s, interior_subset (h.chart.subset₁ hs), _, ht,
          rfl⟩, ?_⟩, hsrc, h0, by rw [h1]; norm_num, ?_⟩
      · rw [hq]
        refine Prod.ext hx ?_
        simp only [heightMap_snd]
        rw [hF, hsx]
        ring
      · rw [abs_le]
        constructor <;> nlinarith
    · obtain ⟨s, hs, hsx⟩ := h.chart.surj₂ _ hmem5
      obtain ⟨hsrc', -, hx1, -⟩ := h.chart.arc₂ s hs
      have hx : (core c a k₂ s).1 = p.1 := by
        refine e.injOn hsrc' hsrc ?_
        ext i
        fin_cases i
        · exact hsx
        · exact hx1.trans h1.symm
      have h4 : |e (core c a k₂ s).1 0| ≤ 4 := by rw [hsx]; exact h0.trans (by norm_num)
      have hq := h.arc₂ s hs _ ht
      have hF := h.apply_arc₂ hp hs h4 ht
      have ht' := abs_le.1 ht
      refine ⟨⟨Sum.elim c' a' k₂ (s, p.2 - (hc - 4 * w * ρ (e p.1 0))),
        (mem_bandSystemSet_thinBand_iff hw).2 ⟨k₂, s, interior_subset (h.chart.subset₂ hs), _, ht,
          rfl⟩, ?_⟩, hsrc, h0, by rw [h1]; norm_num, ?_⟩
      · rw [hq]
        refine Prod.ext hx ?_
        simp only [heightMap_snd]
        rw [hF, hsx]
        ring
      · rw [abs_le]
        constructor <;> nlinarith


/-- The first wall point lies in the chart. -/
theorem source₁ (h : IsExchangeSetup W e c c' a a' k₁ k₂ s₁ s₂ α₁ β₁ α₂ β₂ ζ₁ ζ₂ z₁ z₂ hc L w F) :
    (core c a k₁ s₁).1 ∈ e.source :=
  (h.chart.arc₁ s₁ h.mem₁).1

/-- The second wall point lies in the chart. -/
theorem source₂ (h : IsExchangeSetup W e c c' a a' k₁ k₂ s₁ s₂ α₁ β₁ α₂ β₂ ζ₁ ζ₂ z₁ z₂ hc L w F) :
    (core c a k₂ s₂).1 ∈ e.source :=
  (h.chart.arc₂ s₂ h.mem₂).1

/-- The first wall point is on the line `x₀ = 0` of the chart. -/
theorem zero₁ (h : IsExchangeSetup W e c c' a a' k₁ k₂ s₁ s₂ α₁ β₁ α₂ β₂ ζ₁ ζ₂ z₁ z₂ hc L w F)
    (hψ : IsWallChart o W e ψ) : e (core c a k₁ s₁).1 0 = 0 :=
  (hψ.mem_wall_iff _ h.source₁).1 h.wall₁

/-- The second wall point is on the line `x₀ = 0` of the chart. -/
theorem zero₂ (h : IsExchangeSetup W e c c' a a' k₁ k₂ s₁ s₂ α₁ β₁ α₂ β₂ ζ₁ ζ₂ z₁ z₂ hc L w F)
    (hψ : IsWallChart o W e ψ) : e (core c a k₂ s₂).1 0 = 0 :=
  (hψ.mem_wall_iff _ h.source₂).1 h.wall₂

/-- The wall points of the chart lie on the component of the wall of the second wall point. -/
theorem connectedComponentIn_eq_of_mem_source
    (h : IsExchangeSetup W e c c' a a' k₁ k₂ s₁ s₂ α₁ β₁ α₂ β₂ ζ₁ ζ₂ z₁ z₂ hc L w F)
    (hψ : IsWallChart o W e ψ) {x : S} (hx : x ∈ W) (hxe : x ∈ e.source) :
    connectedComponentIn W x = connectedComponentIn W (core c a k₂ s₂).1 :=
  connectedComponentIn_eq (inter_source_subset_connectedComponentIn hψ.isFibreChart.target_eq
    hψ.mem_wall_iff hx hxe ⟨h.wall₂, h.source₂⟩)

/-- **The wall points of the thin bands under a shear.**  A point of the thin bands over the wall
is a point of the vertical segment through the first wall point, which the shear carries to the
height `hc + 4 w ρ(0) + t`, or of the vertical segment through the second, which goes to the
height `hc - 4 w ρ(0) + t`, or the shear does not change its height, which is far from `z₂` if
the point lies over the component of the wall of the two wall points. -/
theorem wall_cases (h : IsExchangeSetup W e c c' a a' k₁ k₂ s₁ s₂ α₁ β₁ α₂ β₂ ζ₁ ζ₂ z₁ z₂ hc L w F)
    (hψ : IsWallChart o W e ψ) (hp : IsExchangeProfile e ζ₁ ζ₂ hc L w a₀ ρ)
    {k : Fin n ⊕ Fin m} {s : ℝ} (hs : s ∈ coreDom (n := n) (m := m) k) {t : ℝ} (ht : |t| ≤ w)
    (hW : (Sum.elim c' a' k (s, t)).1 ∈ W) :
    (SameParam k k₁ s s₁ ∧ Sum.elim c' a' k (s, t) = ((core c a k₁ s₁).1, z₁ + t) ∧
        F (a₀ (core c a k₁ s₁).1) (z₁ + t) = hc + 4 * w * ρ 0 + t) ∨
      (SameParam k k₂ s s₂ ∧ Sum.elim c' a' k (s, t) = ((core c a k₂ s₂).1, z₂ + t) ∧
        F (a₀ (core c a k₂ s₂).1) (z₂ + t) = hc - 4 * w * ρ 0 + t) ∨
      (F (a₀ (Sum.elim c' a' k (s, t)).1) (Sum.elim c' a' k (s, t)).2 =
          (Sum.elim c' a' k (s, t)).2 ∧
        (connectedComponentIn W (Sum.elim c' a' k (s, t)).1 =
            connectedComponentIn W (core c a k₂ s₂).1 →
          3 * L < 4 * |(Sum.elim c' a' k (s, t)).2 - z₂|)) := by
  have hcr := h.crossing k s hs t ht hW
  by_cases hcomp : connectedComponentIn W (Sum.elim c' a' k (s, t)).1 =
      connectedComponentIn W (core c a k₂ s₂).1
  · by_cases hnear : |(core c a k s).2 - z₂| ≤ L
    · rcases h.iso k s hs (hcr ▸ hW) (hcr ▸ hcomp) hnear with hsp | hsp
      · refine Or.inl ⟨hsp, ?_, ?_⟩
        · rw [h.periodic _ _ _ _ t hsp, h.arc₁ s₁ h.mem₁ t ht, h.height_eq₁]
        · have h0 := h.zero₁ hψ
          have := h.apply_arc₁ hp h.mem₁ (by rw [h0]; norm_num) ht
          rwa [h0, h.height_eq₁] at this
      · refine Or.inr (Or.inl ⟨hsp, ?_, ?_⟩)
        · rw [h.periodic _ _ _ _ t hsp, h.arc₂ s₂ h.mem₂ t ht, h.height_eq₂]
        · have h0 := h.zero₂ hψ
          have := h.apply_arc₂ hp h.mem₂ (by rw [h0]; norm_num) ht
          rwa [h0, h.height_eq₂] at this
    · have h1 := h.thin_height k s hs t ht
      have h2 := abs_sub_le (core c a k s).2 (Sum.elim c' a' k (s, t)).2 z₂
      rw [abs_sub_comm (core c a k s).2 (Sum.elim c' a' k (s, t)).2] at h2
      have h3 : 3 * L < 4 * |(Sum.elim c' a' k (s, t)).2 - z₂| := by linarith [not_le.1 hnear]
      exact Or.inr (Or.inr ⟨h.shear_fix _ _ (by linarith [h.pos]), fun _ => h3⟩)
  · have hsrc : (Sum.elim c' a' k (s, t)).1 ∉ e.source := fun hsrc =>
      hcomp (h.connectedComponentIn_eq_of_mem_source hψ hW hsrc)
    refine Or.inr (Or.inr ⟨?_, fun h' => absurd h' hcomp⟩)
    rw [hp.off _ hsrc, h.shear_zero]

/-- The heights of the two vertical segments through the wall points after a shear are within
`L / 16` of `z₂`. -/
theorem abs_standard_sub_le
    (h : IsExchangeSetup W e c c' a a' k₁ k₂ s₁ s₂ α₁ β₁ α₂ β₂ ζ₁ ζ₂ z₁ z₂ hc L w F)
    (hp : IsExchangeProfile e ζ₁ ζ₂ hc L w a₀ ρ) {t : ℝ} (ht : |t| ≤ w) :
    16 * |hc + 4 * w * ρ 0 + t - z₂| ≤ L ∧ 16 * |hc - 4 * w * ρ 0 + t - z₂| ≤ L := by
  have hw := h.width_pos
  have hwL := h.width_le
  have hcen := h.center
  have hlt := h.lt
  have hclose := h.close
  have ht' := abs_le.1 ht
  have hρ : |4 * w * ρ 0| ≤ 2 * w := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 * w)]
    nlinarith [hp.abs_le 0]
  have hρ' := abs_le.1 hρ
  constructor
  · rw [← abs_of_pos (by norm_num : (0 : ℝ) < 16), ← abs_mul, abs_le]
    constructor <;> linarith
  · rw [← abs_of_pos (by norm_num : (0 : ℝ) < 16), ← abs_mul, abs_le]
    constructor <;> linarith

/-- **Distinct heights on the wall.**  Two points of the thin bands over one component of the
wall which have the same height after a shear lie over the same point of the wall. -/
theorem fst_eq_of_shear_eq
    (h : IsExchangeSetup W e c c' a a' k₁ k₂ s₁ s₂ α₁ β₁ α₂ β₂ ζ₁ ζ₂ z₁ z₂ hc L w F)
    (hψ : IsWallChart o W e ψ) (hp : IsExchangeProfile e ζ₁ ζ₂ hc L w a₀ ρ)
    {k k' : Fin n ⊕ Fin m} {s s' : ℝ} (hs : s ∈ coreDom (n := n) (m := m) k)
    (hs' : s' ∈ coreDom (n := n) (m := m) k') {t t' : ℝ} (ht : |t| ≤ w) (ht' : |t'| ≤ w)
    (hW : (Sum.elim c' a' k (s, t)).1 ∈ W) (hW' : (Sum.elim c' a' k' (s', t')).1 ∈ W)
    (hcomp : connectedComponentIn W (Sum.elim c' a' k (s, t)).1 =
      connectedComponentIn W (Sum.elim c' a' k' (s', t')).1)
    (heq : F (a₀ (Sum.elim c' a' k (s, t)).1) (Sum.elim c' a' k (s, t)).2 =
      F (a₀ (Sum.elim c' a' k' (s', t')).1) (Sum.elim c' a' k' (s', t')).2) :
    (Sum.elim c' a' k (s, t)).1 = (Sum.elim c' a' k' (s', t')).1 := by
  have hL := h.pos
  have hw := h.width_pos
  have hcomp₁ := h.connectedComponentIn_eq_of_mem_source hψ h.wall₁ h.source₁
  have hb := h.abs_standard_sub_le hp ht
  have hb' := h.abs_standard_sub_le hp ht'
  have hfar : ∀ {z y : ℝ}, 16 * |z - z₂| ≤ L → 3 * L < 4 * |y - z₂| → z ≠ y := by
    rintro z y h1 h2 rfl
    linarith
  have hmix : hc + 4 * w * ρ 0 + t ≠ hc - 4 * w * ρ 0 + t' ∧
      hc - 4 * w * ρ 0 + t ≠ hc + 4 * w * ρ 0 + t' := by
    have h1 := abs_le.1 ht
    have h2 := abs_le.1 ht'
    rcases hp.zero with h0 | h0 <;> rw [h0] <;> constructor <;> intro h3 <;> linarith
  rcases h.wall_cases hψ hp hs ht hW with ⟨-, hq, hF⟩ | ⟨-, hq, hF⟩ | ⟨hF, hfar₁⟩ <;>
    rcases h.wall_cases hψ hp hs' ht' hW' with ⟨-, hq', hF'⟩ | ⟨-, hq', hF'⟩ | ⟨hF', hfar₂⟩
  · rw [hq, hq']
  · rw [hq, hq'] at heq
    simp only at heq
    rw [hF, hF'] at heq
    exact absurd heq hmix.1
  · rw [hq] at heq hcomp
    simp only at heq hcomp
    rw [hF, hF'] at heq
    exact absurd heq (hfar hb.1 (hfar₂ (hcomp.symm.trans hcomp₁)))
  · rw [hq, hq'] at heq
    simp only at heq
    rw [hF, hF'] at heq
    exact absurd heq hmix.2
  · rw [hq, hq']
  · rw [hq] at heq hcomp
    simp only at heq hcomp
    rw [hF, hF'] at heq
    exact absurd heq (hfar hb.2 (hfar₂ hcomp.symm))
  · rw [hq'] at heq hcomp
    simp only at heq hcomp
    rw [hF, hF'] at heq
    exact absurd heq.symm (hfar hb'.1 (hfar₁ (hcomp.trans hcomp₁)))
  · rw [hq'] at heq hcomp
    simp only at heq hcomp
    rw [hF, hF'] at heq
    exact absurd heq.symm (hfar hb'.2 (hfar₁ hcomp))
  · rw [hF, hF'] at heq
    have hcr := h.crossing k s hs t ht hW
    have hcr' := h.crossing k' s' hs' t' ht' hW'
    by_contra hne
    refine h.thin_gap k k' s hs s' hs' t t' ht ht' (hcr ▸ hW) (hcr' ▸ hW') ?_
      (fun hsp => hne ?_) heq
    · rw [hcr, hcr']
      exact hcomp
    · rw [← hcr, ← hcr', ← h.core_eq k s hs, ← h.core_eq k' s' hs', h.periodic _ _ _ _ 0 hsp]

/-- **The order of the heights on the wall.**  A shear keeps the order of the heights of two wall
points of the cores over one component of the wall, unless they are the second and the first
wall point and the standard heights are exchanged on the wall. -/
theorem shear_core_lt
    (h : IsExchangeSetup W e c c' a a' k₁ k₂ s₁ s₂ α₁ β₁ α₂ β₂ ζ₁ ζ₂ z₁ z₂ hc L w F)
    (hψ : IsWallChart o W e ψ) (hp : IsExchangeProfile e ζ₁ ζ₂ hc L w a₀ ρ)
    {k k' : Fin n ⊕ Fin m} {s s' : ℝ} (hs : s ∈ coreDom (n := n) (m := m) k)
    (hs' : s' ∈ coreDom (n := n) (m := m) k')
    (hW : (core c a k s).1 ∈ W) (hW' : (core c a k' s').1 ∈ W)
    (hcomp : connectedComponentIn W (core c a k s).1 = connectedComponentIn W (core c a k' s').1)
    (hlt : (core c a k s).2 < (core c a k' s').2)
    (hρ : ρ 0 = 1 / 2 ∨ ¬(SameParam k k₂ s s₂ ∧ SameParam k' k₁ s' s₁)) :
    F (a₀ (core c a k s).1) (core c a k s).2 < F (a₀ (core c a k' s').1) (core c a k' s').2 := by
  have hL := h.pos
  have hw := h.width_pos
  have hwL := h.width_le
  have hcen := h.center
  have hz := h.lt
  have hclose := h.close
  have hcomp₁ := h.connectedComponentIn_eq_of_mem_source hψ h.wall₁ h.source₁
  have h0 : |(0 : ℝ)| ≤ w := by rw [abs_zero]; exact hw.le
  have hb := h.abs_standard_sub_le hp h0
  have hb₁ := abs_le.1 (by linarith [hb.1] : |hc + 4 * w * ρ 0 + 0 - z₂| ≤ L / 16)
  have hb₂ := abs_le.1 (by linarith [hb.2] : |hc - 4 * w * ρ 0 + 0 - z₂| ≤ L / 16)
  rw [← h.core_eq k s hs] at hW hcomp hlt ⊢
  rw [← h.core_eq k' s' hs'] at hW' hcomp hlt ⊢
  rcases h.wall_cases hψ hp hs h0 hW with ⟨hsp, hq, hF⟩ | ⟨hsp, hq, hF⟩ | ⟨hF, hfar₁⟩ <;>
    rcases h.wall_cases hψ hp hs' h0 hW' with ⟨hsp', hq', hF'⟩ | ⟨hsp', hq', hF'⟩ | ⟨hF', hfar₂⟩
  · rw [hq, hq'] at hlt
    exact absurd hlt (lt_irrefl _)
  · rw [hq, hq'] at hlt
    simp only at hlt
    linarith
  · rw [hq] at hlt hcomp ⊢
    simp only at hlt hcomp ⊢
    rw [hF, hF']
    have h3 := hfar₂ (hcomp.symm.trans hcomp₁)
    rcases le_abs.1 (by linarith : 3 * L / 4 ≤ |(Sum.elim c' a' k' (s', 0)).2 - z₂|) with
      h4 | h4 <;> linarith
  · rw [hq, hq']
    simp only
    rw [hF, hF']
    rcases hρ with hρ | hρ
    · rw [hρ]
      linarith
    · exact absurd ⟨hsp, hsp'⟩ hρ
  · rw [hq, hq'] at hlt
    exact absurd hlt (lt_irrefl _)
  · rw [hq] at hlt hcomp ⊢
    simp only at hlt hcomp ⊢
    rw [hF, hF']
    have h3 := hfar₂ hcomp.symm
    rcases le_abs.1 (by linarith : 3 * L / 4 ≤ |(Sum.elim c' a' k' (s', 0)).2 - z₂|) with
      h4 | h4 <;> linarith
  · rw [hq'] at hlt hcomp ⊢
    simp only at hlt hcomp ⊢
    rw [hF, hF']
    have h3 := hfar₁ (hcomp.trans hcomp₁)
    rcases le_abs.1 (by linarith : 3 * L / 4 ≤ |(Sum.elim c' a' k (s, 0)).2 - z₂|) with h4 | h4 <;>
      linarith
  · rw [hq'] at hlt hcomp ⊢
    simp only at hlt hcomp ⊢
    rw [hF, hF']
    have h3 := hfar₁ hcomp
    rcases le_abs.1 (by linarith : 3 * L / 4 ≤ |(Sum.elim c' a' k (s, 0)).2 - z₂|) with h4 | h4 <;>
      linarith
  · rw [hF, hF']
    exact hlt

/-- **The exchange.**  If the standard heights are exchanged on the wall, the shear reverses the
order of the heights of the two wall points. -/
theorem shear_core_lt_of_zero
    (h : IsExchangeSetup W e c c' a a' k₁ k₂ s₁ s₂ α₁ β₁ α₂ β₂ ζ₁ ζ₂ z₁ z₂ hc L w F)
    (hψ : IsWallChart o W e ψ) (hp : IsExchangeProfile e ζ₁ ζ₂ hc L w a₀ ρ)
    (hρ : ρ 0 = -1 / 2) :
    F (a₀ (core c a k₁ s₁).1) (core c a k₁ s₁).2 <
      F (a₀ (core c a k₂ s₂).1) (core c a k₂ s₂).2 := by
  have hw := h.width_pos
  have h0 : |(0 : ℝ)| ≤ w := by rw [abs_zero]; exact hw.le
  have h1 := h.apply_arc₁ hp h.mem₁ (by rw [h.zero₁ hψ]; norm_num) h0
  have h2 := h.apply_arc₂ hp h.mem₂ (by rw [h.zero₂ hψ]; norm_num) h0
  rw [add_zero, h.zero₁ hψ, hρ] at h1
  rw [add_zero, h.zero₂ hψ, hρ] at h2
  rw [h1, h2]
  linarith

/-- **The two crossings are consecutive.**  A point of the sheared thin bands over the component
of the wall of the chart whose height is within `4 w` of `hc` lies in the image of the standard
box. -/
theorem mem_box_of_abs_shear_sub_le
    (h : IsExchangeSetup W e c c' a a' k₁ k₂ s₁ s₂ α₁ β₁ α₂ β₂ ζ₁ ζ₂ z₁ z₂ hc L w F)
    (hψ : IsWallChart o W e ψ) (hp : IsExchangeProfile e ζ₁ ζ₂ hc L w a₀ ρ)
    {k : Fin n ⊕ Fin m} {s : ℝ} (hs : s ∈ coreDom (n := n) (m := m) k) {t : ℝ} (ht : |t| ≤ w)
    (hcomp : (Sum.elim c' a' k (s, t)).1 ∈ connectedComponentIn W (e.symm 0))
    (hnear : |F (a₀ (Sum.elim c' a' k (s, t)).1) (Sum.elim c' a' k (s, t)).2 - hc| ≤ 4 * w) :
    (Sum.elim c' a' k (s, t)).1 ∈ e.source ∧ |e (Sum.elim c' a' k (s, t)).1 0| ≤ 3 ∧
      |e (Sum.elim c' a' k (s, t)).1 1| ≤ 3 ∧
      |F (a₀ (Sum.elim c' a' k (s, t)).1) (Sum.elim c' a' k (s, t)).2 - hc| ≤ 12 * w := by
  have hL := h.pos
  have hw := h.width_pos
  have hwL := h.width_le
  have hcen := h.center
  have hz := h.lt
  have hclose := h.close
  have hW : (Sum.elim c' a' k (s, t)).1 ∈ W := connectedComponentIn_subset _ _ hcomp
  have h0W : e.symm 0 ∈ W := (hψ.symm_mem_wall_iff 0).2 rfl
  have hcomp' : connectedComponentIn W (Sum.elim c' a' k (s, t)).1 =
      connectedComponentIn W (core c a k₂ s₂).1 :=
    (connectedComponentIn_eq hcomp).symm.trans
      (h.connectedComponentIn_eq_of_mem_source hψ h0W (hψ.symm_mem_source 0))
  rcases h.wall_cases hψ hp hs ht hW with ⟨-, hq, -⟩ | ⟨-, hq, -⟩ | ⟨hF, hfar⟩
  · rw [hq] at hnear ⊢
    refine ⟨h.source₁, ?_, ?_, hnear.trans (by linarith)⟩
    · rw [h.zero₁ hψ]; norm_num
    · rw [(h.chart.arc₁ s₁ h.mem₁).2.2.1]; norm_num
  · rw [hq] at hnear ⊢
    refine ⟨h.source₂, ?_, ?_, hnear.trans (by linarith)⟩
    · rw [h.zero₂ hψ]; norm_num
    · rw [(h.chart.arc₂ s₂ h.mem₂).2.2.1]; norm_num
  · exfalso
    rw [hF] at hnear
    have h1 := abs_le.1 hnear
    have h3 := hfar hcomp'
    rcases le_abs.1 (by linarith : 3 * L / 4 ≤ |(Sum.elim c' a' k (s, t)).2 - z₂|) with h4 | h4 <;>
      linarith

/-- **Outside the box the two pictures agree.**  Two shears whose profiles differ only over the
part `|x₀| < 1`, `|x₁| ≤ 2` of the chart carry a point of the thin bands to the same height, or
both carry it into the image of the standard box. -/
theorem shear_eq_or_mem_box
    (h : IsExchangeSetup W e c c' a a' k₁ k₂ s₁ s₂ α₁ β₁ α₂ β₂ ζ₁ ζ₂ z₁ z₂ hc L w F)
    {a₀' : S → ℝ} {ρ' : ℝ → ℝ} (hp : IsExchangeProfile e ζ₁ ζ₂ hc L w a₀ ρ)
    (hp' : IsExchangeProfile e ζ₁ ζ₂ hc L w a₀' ρ')
    (hdiff : ∀ x, a₀ x ≠ a₀' x → x ∈ e.source ∧ |e x 0| < 1 ∧ |e x 1| ≤ 2)
    {k : Fin n ⊕ Fin m} {s : ℝ} (hs : s ∈ coreDom (n := n) (m := m) k) {t : ℝ} (ht : |t| ≤ w) :
    F (a₀ (Sum.elim c' a' k (s, t)).1) (Sum.elim c' a' k (s, t)).2 =
        F (a₀' (Sum.elim c' a' k (s, t)).1) (Sum.elim c' a' k (s, t)).2 ∨
      ((Sum.elim c' a' k (s, t)).1 ∈ e.source ∧ |e (Sum.elim c' a' k (s, t)).1 0| ≤ 3 ∧
        |e (Sum.elim c' a' k (s, t)).1 1| ≤ 3 ∧
        |F (a₀ (Sum.elim c' a' k (s, t)).1) (Sum.elim c' a' k (s, t)).2 - hc| ≤ 12 * w ∧
        |F (a₀' (Sum.elim c' a' k (s, t)).1) (Sum.elim c' a' k (s, t)).2 - hc| ≤ 12 * w) := by
  have hw := h.width_pos
  by_cases ha : a₀ (Sum.elim c' a' k (s, t)).1 = a₀' (Sum.elim c' a' k (s, t)).1
  · exact Or.inl (by rw [ha])
  obtain ⟨hsrc, h0, h1⟩ := hdiff _ ha
  by_cases hwin : L ≤ 2 * |(Sum.elim c' a' k (s, t)).2 - z₂|
  · exact Or.inl (by rw [h.shear_fix _ _ hwin, h.shear_fix _ _ hwin])
  have hwin' : 2 * |(Sum.elim c' a' k (s, t)).2 - z₂| ≤ L := (not_le.1 hwin).le
  obtain ⟨ε, hε, hx1, hF⟩ := h.apply_thin hp hs ht hsrc (h0.le.trans (by norm_num))
    (h1.trans (by norm_num)) hwin'
  obtain ⟨ε', hε', -, hF'⟩ := h.apply_thin hp' hs ht hsrc (h0.le.trans (by norm_num))
    (h1.trans (by norm_num)) hwin'
  have ht' := abs_le.1 ht
  have key : ∀ {ε r : ℝ}, (ε = 1 ∨ ε = -1) → |r| ≤ 1 / 2 →
      |hc + ε * (4 * w * r) + t - hc| ≤ 12 * w := by
    intro ε r hε hr
    have hr' := abs_le.1 hr
    rw [abs_le]
    rcases hε with rfl | rfl <;> constructor <;> nlinarith
  refine Or.inr ⟨hsrc, h0.le.trans (by norm_num), h1.trans (by norm_num), ?_, ?_⟩
  · rw [hF]
    exact key hε (hp.abs_le _)
  · rw [hF']
    exact key hε' (hp'.abs_le _)

/-- **The realisation.**  The thin bands of the sheared framing are a vertical realisation of
the sheared germ. -/
theorem isVerticalRealisation
    (h : IsExchangeSetup W e c c' a a' k₁ k₂ s₁ s₂ α₁ β₁ α₂ β₂ ζ₁ ζ₂ z₁ z₂ hc L w F)
    (hψ : IsWallChart o W e ψ) (hp : IsExchangeProfile e ζ₁ ζ₂ hc L w a₀ ρ)
    (hF : FramingHomotopic I (I.boundary S) c c' a a')
    (hΦ : IsFibreHeightChange I fun x z => F (a₀ x) z)
    (hT : IsTangleParam I (I.boundary S) (thinBand w c') (thinBand w a'))
    (hvc : (∀ i, ∀ p : ℝ × ℝ, p.2 ∈ Icc (-1 : ℝ) 1 → (thinBand w c' i p).1 ∈ W →
        IsVerticalCrossing I W (thinBand w c' i) p) ∧
      ∀ j, ∀ p ∈ bandRect, (thinBand w a' j p).1 ∈ W →
        IsVerticalCrossing I W (thinBand w a' j) p)
    (σ : Fin m → Bool → ℤˣ) :
    IsVerticalRealisation I W (fun i q => heightMap (fun x z => F (a₀ x) z) (c i q))
      (fun j q => heightMap (fun x z => F (a₀ x) z) (a j q)) σ
      (StatedTangle.ofParam (hT.heightMap hΦ) σ) := by
  refine ⟨fun i q => heightMap (fun x z => F (a₀ x) z) (c' i q),
    fun j q => heightMap (fun x z => F (a₀ x) z) (a' j q), w, h.width_pos, hF.heightMap hΦ,
    hT.heightMap hΦ, rfl, fun i p hp' hW' => (hvc.1 i p hp' hW').heightMap hΦ,
    fun j p hp' hW' => (hvc.2 j p hp' hW').heightMap hΦ, ?_⟩
  intro p hp' q hq hpW hqW hcomp heq
  rw [StatedTangle.ofParam_val] at hp' hq
  simp only at hp' hq
  rw [bandSystemSet_heightMap] at hp' hq
  obtain ⟨P, hP, rfl⟩ := hp'
  obtain ⟨Q, hQ, rfl⟩ := hq
  obtain ⟨k, s, hs, t, ht, rfl⟩ := (mem_bandSystemSet_thinBand_iff h.width_pos).1 hP
  obtain ⟨k', s', hs', t', ht', rfl⟩ := (mem_bandSystemSet_thinBand_iff h.width_pos).1 hQ
  exact Prod.ext (h.fst_eq_of_shear_eq hψ hp hs hs' ht ht' hpW hqW hcomp heq) heq

/-- **The exchange.**  The sheared thin bands of the two profiles, the standard one and the one
with the heights exchanged on the wall, differ by a height exchange on the wall. -/
theorem isWallHeightExchange
    (h : IsExchangeSetup W e c c' a a' k₁ k₂ s₁ s₂ α₁ β₁ α₂ β₂ ζ₁ ζ₂ z₁ z₂ hc L w F)
    (hψ : IsWallChart o W e ψ) {a₁ a₂ : S → ℝ}
    (hp₁ : IsExchangeProfile e ζ₁ ζ₂ hc L w a₁ fun _ => 1 / 2)
    (hp₂ : IsExchangeProfile e ζ₁ ζ₂ hc L w a₂
      fun x => 1 / 2 - Real.smoothTransition (1 - x * x))
    (hdiff : ∀ x, a₁ x ≠ a₂ x → x ∈ e.source ∧ |e x 0| < 1 ∧ |e x 1| ≤ 2)
    {T₁ T₂ : StatedSurfaceTangle I S}
    (hT₁ : T₁.1.1 = heightMap (fun x z => F (a₁ x) z) ''
      bandSystemSet (thinBand w c') (thinBand w a'))
    (hT₂ : T₂.1.1 = heightMap (fun x z => F (a₂ x) z) ''
      bandSystemSet (thinBand w c') (thinBand w a'))
    (hends : T₁.1.2 = T₂.1.2) : StatedTangle.IsWallHeightExchange o W T₁ T₂ := by
  have hw := h.width_pos
  have hf : IsHeightChange fun ζ : ℝ => hc + 4 * w * ζ := by
    refine ⟨by fun_prop, fun ζ => ?_⟩
    have : HasDerivAt (fun ζ : ℝ => hc + 4 * w * ζ) (4 * w * 1) ζ :=
      ((hasDerivAt_id ζ).const_mul (4 * w)).const_add hc
    rw [this.deriv]
    positivity
  refine ⟨e.symm, fun ζ => hc + 4 * w * ζ, hψ.isOrientedWallDisc, hf, ?_, ?_, ?_, hends, ?_⟩
  · ext p
    rw [hT₁, mem_inter_iff, hψ.mem_image_wallBall_iff hw, hψ.mem_image_wallStrands_iff hw,
      h.mem_image_thin_and_box_iff hp₁]
    have e1 : hc + 4 * w * (1 / 2) = hc + 2 * w := by ring
    have e2 : hc - 4 * w * (1 / 2) = hc - 2 * w := by ring
    simp only [e1, e2]
  · ext p
    rw [hT₂, mem_inter_iff, hψ.mem_image_wallBall_iff hw,
      hψ.mem_image_wallStrandsExchanged_iff hw, h.mem_image_thin_and_box_iff hp₂]
  · ext p
    simp only [mem_sdiff, hT₁, hT₂, hψ.mem_image_wallBall_iff hw]
    constructor
    · rintro ⟨⟨q, hq, rfl⟩, hbox⟩
      obtain ⟨k, s, hs, t, ht, rfl⟩ := (mem_bandSystemSet_thinBand_iff hw).1 hq
      rcases h.shear_eq_or_mem_box hp₁ hp₂ hdiff hs ht with heq | hmem
      · have hpt : heightMap (fun x z => F (a₁ x) z) (Sum.elim c' a' k (s, t)) =
            heightMap (fun x z => F (a₂ x) z) (Sum.elim c' a' k (s, t)) := Prod.ext rfl heq
        rw [hpt] at hbox ⊢
        exact ⟨⟨_, hq, rfl⟩, hbox⟩
      · exact absurd ⟨hmem.1, hmem.2.1, hmem.2.2.1, hmem.2.2.2.1⟩ hbox
    · rintro ⟨⟨q, hq, rfl⟩, hbox⟩
      obtain ⟨k, s, hs, t, ht, rfl⟩ := (mem_bandSystemSet_thinBand_iff hw).1 hq
      rcases h.shear_eq_or_mem_box hp₁ hp₂ hdiff hs ht with heq | hmem
      · have hpt : heightMap (fun x z => F (a₁ x) z) (Sum.elim c' a' k (s, t)) =
            heightMap (fun x z => F (a₂ x) z) (Sum.elim c' a' k (s, t)) := Prod.ext rfl heq
        rw [← hpt] at hbox ⊢
        exact ⟨⟨_, hq, rfl⟩, hbox⟩
      · exact absurd ⟨hmem.1, hmem.2.1, hmem.2.2.1, hmem.2.2.2.2⟩ hbox
  · rintro p ⟨hp, hbox⟩ hcomp ⟨ζ, hζ, hpζ⟩
    rw [hT₁] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    obtain ⟨k, s, hs, t, ht, rfl⟩ := (mem_bandSystemSet_thinBand_iff hw).1 hq
    refine hbox ((hψ.mem_image_wallBall_iff hw).2
      (h.mem_box_of_abs_shear_sub_le hψ hp₁ hs ht hcomp ?_))
    have hpζ' : hc + 4 * w * ζ =
        F (a₁ (Sum.elim c' a' k (s, t)).1) (Sum.elim c' a' k (s, t)).2 := hpζ
    rw [← hpζ', abs_le]
    constructor <;> nlinarith [hζ.1, hζ.2]

end IsExchangeSetup

/-- **The data of the pictures exist.**  For an exchange chart of two wall points `p₁` above
`p₂` of a germ in good position, close in height and isolated in height on their component of
the wall, and a framing exactly vertical with unit speed over the two arcs whose thin bands cross
the wall vertically, there are a small width and a family of shears of the heights near `z₂`
which make the data of the pictures. -/
theorem exists_isExchangeSetup [T2Space S] (hE : Module.finrank ℝ E = 2)
    {o : Manifold.Orientation I S} {W : Set S} (hW : IsWallCurve I W)
    {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ} (hψ : IsWallChart o W e ψ)
    {c c' : Fin n → ℝ × ℝ → S × ℝ} {a a' : Fin m → ℝ × ℝ → S × ℝ}
    (hg : IsTangleGerm I (I.boundary S) c a) (hgood : IsCoreGood o W c a)
    (hF : FramingHomotopic I (I.boundary S) c c' a a')
    {k₁ k₂ : Fin n ⊕ Fin m} {s₁ s₂ α₁ β₁ α₂ β₂ L : ℝ} {ζ₁ ζ₂ : ℝ → ℝ}
    (hs₁ : s₁ ∈ Icc α₁ β₁) (hs₂ : s₂ ∈ Icc α₂ β₂)
    (hw₁ : (core c a k₁ s₁).1 ∈ W) (hw₂ : (core c a k₂ s₂).1 ∈ W)
    (hlt : (core c a k₂ s₂).2 < (core c a k₁ s₁).2)
    (hclose : 32 * ((core c a k₁ s₁).2 - (core c a k₂ s₂).2) ≤ L)
    (hchart : IsExchangeChart e c a k₁ k₂ α₁ β₁ α₂ β₂ ζ₁ ζ₂ (core c a k₂ s₂).2 L)
    (hζ₁ : ∀ x ∈ Icc (-5 : ℝ) 5, |ζ₁ x - (core c a k₁ s₁).2| ≤ L / 32)
    (hζ₂ : ∀ x ∈ Icc (-5 : ℝ) 5, |ζ₂ x - (core c a k₂ s₂).2| ≤ L / 32)
    (hiso : ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, (core c a k s).1 ∈ W →
      connectedComponentIn W (core c a k s).1 = connectedComponentIn W (core c a k₂ s₂).1 →
      |(core c a k s).2 - (core c a k₂ s₂).2| ≤ L → SameParam k k₁ s s₁ ∨ SameParam k k₂ s s₂)
    {w₀ : ℝ} (hw₀ : 0 < w₀)
    (hv₁ : ∀ s ∈ Icc α₁ β₁, ∀ t : ℝ, |t| ≤ w₀ →
      Sum.elim c' a' k₁ (s, t) = ((core c a k₁ s).1, (core c a k₁ s).2 + t))
    (hv₂ : ∀ s ∈ Icc α₂ β₂, ∀ t : ℝ, |t| ≤ w₀ →
      Sum.elim c' a' k₂ (s, t) = ((core c a k₂ s).1, (core c a k₂ s).2 + t))
    (hvc : ∀ w : ℝ, 0 < w → w ≤ w₀ →
      (∀ i, ∀ p : ℝ × ℝ, p.2 ∈ Icc (-1 : ℝ) 1 → (thinBand w c' i p).1 ∈ W →
        IsVerticalCrossing I W (thinBand w c' i) p) ∧
      ∀ j, ∀ p ∈ bandRect, (thinBand w a' j p).1 ∈ W →
        IsVerticalCrossing I W (thinBand w a' j) p) :
    ∃ (w : ℝ) (F : ℝ → ℝ → ℝ), w ≤ w₀ ∧ ContDiff ℝ ∞ (fun p : ℝ × ℝ => F p.1 p.2) ∧
      (∀ α, 16 * |α| ≤ L → ∀ z, 0 < deriv (F α) z) ∧ (∀ z, F 0 z = z) ∧
      IsExchangeSetup W e c c' a a' k₁ k₂ s₁ s₂ α₁ β₁ α₂ β₂ ζ₁ ζ₂ (core c a k₁ s₁).2
        (core c a k₂ s₂).2 (((core c a k₁ s₁).2 + (core c a k₂ s₂).2) / 2) L w F := by
  have hL : 0 < L := by linarith
  have hg' := hF.isTangleGerm_right
  have hcore := hF.sameCores
  obtain ⟨γ, hγ, hgap⟩ := hg.isTangleGermFamily_const.exists_pos_forall_le_abs_wallHeight_sub
    hW.isClosed (hW.exists_isWallChart hE o) isClosed_univ (fun _ _ _ => hgood)
  obtain ⟨w₁, hw₁pos, hthin⟩ := hchart.exists_pos_forall_thin_mem_arc hψ hg' hcore
    (by linarith : L / 2 < L)
  obtain ⟨w₂, hw₂pos, hheight⟩ := hg'.exists_pos_forall_abs_height_sub_le
    (δ := min (L / 4) (γ / 3)) (by positivity)
  obtain ⟨F, hFs, hFpos, hFshift, hFfix, hF0⟩ :=
    exists_shearFamily (core c a k₂ s₂).2 (L := L / 2) (by positivity)
  obtain ⟨w, hwpos, hw0, hww₁, hww₂, hwL⟩ : ∃ w : ℝ, 0 < w ∧ w ≤ w₀ ∧ w ≤ w₁ ∧ w ≤ w₂ ∧
      128 * w ≤ L :=
    ⟨min (min w₀ w₁) (min w₂ (L / 128)), by positivity,
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), by
        have := (min_le_right (min w₀ w₁) (min w₂ (L / 128))).trans (min_le_right _ _)
        linarith⟩
  have hcoreq : ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k,
      Sum.elim c' a' k (s, 0) = core c a k s := by
    intro k s hs
    rw [← hcore k s hs]
    cases k <;> rfl
  have hcross : ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, ∀ t : ℝ, |t| ≤ w →
      (Sum.elim c' a' k (s, t)).1 ∈ W → (core c a k s).1 = (Sum.elim c' a' k (s, t)).1 := by
    intro k s hs t ht hW'
    have ht' : t / w ∈ Icc (-1 : ℝ) 1 := by
      rw [mem_Icc, ← abs_le, abs_div, abs_of_pos hwpos, div_le_one hwpos]
      exact ht
    have hwt : w * (t / w) = t := by field_simp
    have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    rw [← hcoreq k s hs]
    rcases k with i | j
    · have h1 := ((hvc w hwpos hw0).1 i (s, t / w) ht'
        (by rw [thinBand_apply, hwt]; exact hW')).1 0 h0
      rw [thinBand_apply, thinBand_apply, hwt, mul_zero] at h1
      exact h1
    · have h1 := ((hvc w hwpos hw0).2 j (s, t / w) ⟨hs, ht'⟩
        (by rw [thinBand_apply, hwt]; exact hW')).1 0 h0
      rw [thinBand_apply, thinBand_apply, hwt, mul_zero] at h1
      exact h1
  refine ⟨w, F, hw0, hFs, fun α hα z => hFpos α (by linarith) z, hF0, ?_⟩
  exact
    { chart := hchart
      mem₁ := hs₁
      mem₂ := hs₂
      wall₁ := hw₁
      wall₂ := hw₂
      height_eq₁ := rfl
      height_eq₂ := rfl
      center := by ring
      lt := hlt
      close := hclose
      height₁ := hζ₁
      height₂ := hζ₂
      iso := hiso
      width_pos := hwpos
      width_le := hwL
      core_eq := hcoreq
      arc₁ := fun s hs t ht => hv₁ s hs t (ht.trans hw0)
      arc₂ := fun s hs t ht => hv₂ s hs t (ht.trans hw0)
      periodic := fun _ _ _ _ t hsp => hsp.sumElim_eq hg' t
      thin_iso := fun k s hs t ht hsrc h0 h1 hz =>
        hthin k s hs t (ht.trans hww₁) hsrc h0 h1 (by linarith)
      thin_height := fun k s hs t ht => by
        have h1 := hheight k s hs t (ht.trans hww₂)
        rw [hcore k s hs] at h1
        linarith [min_le_left (L / 4) (γ / 3)]
      thin_gap := fun k k' s hs s' hs' t t' ht ht' hWs hWs' hcomp hne heq => by
        have h1 := hheight k s hs t (ht.trans hww₂)
        have h2 := hheight k' s' hs' t' (ht'.trans hww₂)
        rw [hcore k s hs] at h1
        rw [hcore k' s' hs'] at h2
        have h3 := hgap 0 (left_mem_Icc.2 zero_le_one) (mem_univ _) k k' s hs s' hs' hWs hWs'
          hcomp hne
        have h4 := abs_le.1 h1
        have h5 := abs_le.1 h2
        have h6 : |(core c a k s).2 - (core c a k' s').2| ≤ 2 * γ / 3 := by
          rw [abs_le]
          constructor <;> linarith [min_le_right (L / 4) (γ / 3)]
        linarith
      crossing := hcross
      shear_mono := fun α hα => strictMono_of_deriv_pos (hFpos α (by linarith))
      shear_shift := fun α z hα hz => hFshift α z (by linarith) (by linarith)
      shear_fix := fun α z hz => hFfix α z (by linarith)
      shear_zero := hF0 }

/-- **The pictures.**  Let `p₁` above `p₂` be two wall points of a germ `(c, a)` of a
tangle in good position, close in height and isolated in height on their component of the wall,
with an exchange chart, and let `(c', a')` be a framing of the cores in the same class which is
the vertical band with unit speed over the two arcs of the chart and whose thin bands of all
small widths are tangles crossing the wall vertically and transversally.  Then there are changes
of heights `Φ₁`, which keeps the order of the heights of the wall points over each component of
the wall, and `Φ₂`, which reverses the order of `p₁` and `p₂` only, and vertical realisations
`T₁` of `Φ₁ ∘ (c, a)` and `T₂` of `Φ₂ ∘ (c, a)` such that `T₂` is `T₁` with the heights of two
consecutive crossings of the wall exchanged. -/
theorem exists_isWallHeightExchange_of_isExchangeChart [T2Space S]
    (hE : Module.finrank ℝ E = 2) {o : Manifold.Orientation I S} {W : Set S}
    (hW : IsWallCurve I W) {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ} (hψ : IsWallChart o W e ψ)
    {c c' : Fin n → ℝ × ℝ → S × ℝ} {a a' : Fin m → ℝ × ℝ → S × ℝ}
    (hg : IsTangleGerm I (I.boundary S) c a) (hgood : IsCoreGood o W c a)
    (hF : FramingHomotopic I (I.boundary S) c c' a a')
    {k₁ k₂ : Fin n ⊕ Fin m} {s₁ s₂ α₁ β₁ α₂ β₂ L : ℝ} {ζ₁ ζ₂ : ℝ → ℝ}
    (hs₁ : s₁ ∈ Icc α₁ β₁) (hs₂ : s₂ ∈ Icc α₂ β₂)
    (hw₁ : (core c a k₁ s₁).1 ∈ W) (hw₂ : (core c a k₂ s₂).1 ∈ W)
    (hlt : (core c a k₂ s₂).2 < (core c a k₁ s₁).2)
    (hclose : 32 * ((core c a k₁ s₁).2 - (core c a k₂ s₂).2) ≤ L)
    (hchart : IsExchangeChart e c a k₁ k₂ α₁ β₁ α₂ β₂ ζ₁ ζ₂ (core c a k₂ s₂).2 L)
    (hζ₁ : ∀ x ∈ Icc (-5 : ℝ) 5, |ζ₁ x - (core c a k₁ s₁).2| ≤ L / 32)
    (hζ₂ : ∀ x ∈ Icc (-5 : ℝ) 5, |ζ₂ x - (core c a k₂ s₂).2| ≤ L / 32)
    (hiso : ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, (core c a k s).1 ∈ W →
      connectedComponentIn W (core c a k s).1 = connectedComponentIn W (core c a k₂ s₂).1 →
      |(core c a k s).2 - (core c a k₂ s₂).2| ≤ L → SameParam k k₁ s s₁ ∨ SameParam k k₂ s s₂)
    {w₀ : ℝ} (hw₀ : 0 < w₀)
    (hv₁ : ∀ s ∈ Icc α₁ β₁, ∀ t : ℝ, |t| ≤ w₀ →
      Sum.elim c' a' k₁ (s, t) = ((core c a k₁ s).1, (core c a k₁ s).2 + t))
    (hv₂ : ∀ s ∈ Icc α₂ β₂, ∀ t : ℝ, |t| ≤ w₀ →
      Sum.elim c' a' k₂ (s, t) = ((core c a k₂ s).1, (core c a k₂ s).2 + t))
    (hT : ∀ w : ℝ, 0 < w → w ≤ w₀ →
      IsTangleParam I (I.boundary S) (thinBand w c') (thinBand w a'))
    (hvc : ∀ w : ℝ, 0 < w → w ≤ w₀ →
      (∀ i, ∀ p : ℝ × ℝ, p.2 ∈ Icc (-1 : ℝ) 1 → (thinBand w c' i p).1 ∈ W →
        IsVerticalCrossing I W (thinBand w c' i) p) ∧
      ∀ j, ∀ p ∈ bandRect, (thinBand w a' j p).1 ∈ W →
        IsVerticalCrossing I W (thinBand w a' j) p)
    (σ : Fin m → Bool → ℤˣ) :
    ∃ (Φ₁ Φ₂ : S → ℝ → ℝ) (T₁ T₂ : StatedSurfaceTangle I S),
      IsFibreHeightChange I Φ₁ ∧ IsFibreHeightChange I Φ₂ ∧
      (∀ k k', ∀ s ∈ coreDom (n := n) (m := m) k, ∀ s' ∈ coreDom (n := n) (m := m) k',
        (core c a k s).1 ∈ W → (core c a k' s').1 ∈ W →
        connectedComponentIn W (core c a k s).1 = connectedComponentIn W (core c a k' s').1 →
        (core c a k s).2 < (core c a k' s').2 →
        (heightMap Φ₁ (core c a k s)).2 < (heightMap Φ₁ (core c a k' s')).2) ∧
      (∀ k k', ∀ s ∈ coreDom (n := n) (m := m) k, ∀ s' ∈ coreDom (n := n) (m := m) k',
        (core c a k s).1 ∈ W → (core c a k' s').1 ∈ W →
        connectedComponentIn W (core c a k s).1 = connectedComponentIn W (core c a k' s').1 →
        (core c a k s).2 < (core c a k' s').2 →
        ¬(SameParam k k₂ s s₂ ∧ SameParam k' k₁ s' s₁) →
        (heightMap Φ₂ (core c a k s)).2 < (heightMap Φ₂ (core c a k' s')).2) ∧
      (heightMap Φ₂ (core c a k₁ s₁)).2 < (heightMap Φ₂ (core c a k₂ s₂)).2 ∧
      IsVerticalRealisation I W (fun i q => heightMap Φ₁ (c i q))
        (fun j q => heightMap Φ₁ (a j q)) σ T₁ ∧
      IsVerticalRealisation I W (fun i q => heightMap Φ₂ (c i q))
        (fun j q => heightMap Φ₂ (a j q)) σ T₂ ∧
      StatedTangle.IsWallHeightExchange o W T₁ T₂ := by
  obtain ⟨w, F, hw0, hFs, hFpos, hF0, h⟩ := exists_isExchangeSetup hE hW hψ hg hgood hF hs₁ hs₂
    hw₁ hw₂ hlt hclose hchart hζ₁ hζ₂ hiso hw₀ hv₁ hv₂ hvc
  have hw := h.width_pos
  have hwL := h.width_le
  have hL := h.pos
  have hM : ∀ {ζ : ℝ → ℝ} {z : ℝ}, |z - ((core c a k₁ s₁).2 + (core c a k₂ s₂).2) / 2| ≤ L / 64 →
      (∀ x ∈ Icc (-5 : ℝ) 5, |ζ x - z| ≤ L / 32) → ∀ x ∈ Icc (-5 : ℝ) 5,
      |((core c a k₁ s₁).2 + (core c a k₂ s₂).2) / 2 - ζ x| + 2 * w ≤ L / 16 := by
    intro ζ z hz hζ x hx
    have h1 := abs_le.1 (hζ x hx)
    have h2 := abs_le.1 hz
    have h3 : |((core c a k₁ s₁).2 + (core c a k₂ s₂).2) / 2 - ζ x| ≤ 3 * L / 64 := by
      rw [abs_le]
      constructor <;> linarith
    linarith
  obtain ⟨a₁, a₂, ha₁, ha₂, hbd₁, hbd₂, hoff, hM₁, hM₂, hline₁, hline₂, hdiff⟩ :=
    hψ.exists_exchange_profiles hchart.contDiff₁ hchart.contDiff₂
      (((core c a k₁ s₁).2 + (core c a k₂ s₂).2) / 2) (w := w) (M := L / 16) hw.le
      (hM (by rw [abs_le]; constructor <;> linarith) hζ₁)
      (hM (by rw [abs_le]; constructor <;> linarith) hζ₂)
  have hp₁ : IsExchangeProfile e ζ₁ ζ₂ (((core c a k₁ s₁).2 + (core c a k₂ s₂).2) / 2) L w a₁
      fun _ => 1 / 2 :=
    { off := fun x hx => (hoff x hx).1
      bound := fun x => by linarith [hM₁ x]
      line₁ := fun x hx h0 h1 => by rw [(hline₁ x hx h0 h1).1]; ring
      line₂ := fun x hx h0 h1 => by rw [(hline₂ x hx h0 h1).1]; ring
      abs_le := fun _ => by rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      zero := Or.inl rfl }
  have hp₂ : IsExchangeProfile e ζ₁ ζ₂ (((core c a k₁ s₁).2 + (core c a k₂ s₂).2) / 2) L w a₂
      fun x => 1 / 2 - Real.smoothTransition (1 - x * x) :=
    { off := fun x hx => (hoff x hx).2
      bound := fun x => by linarith [hM₂ x]
      line₁ := fun x hx h0 h1 => (hline₁ x hx h0 h1).2
      line₂ := fun x hx h0 h1 => (hline₂ x hx h0 h1).2
      abs_le := fun x => by
        rw [abs_le]
        constructor <;>
          linarith [Real.smoothTransition.nonneg (1 - x * x),
            Real.smoothTransition.le_one (1 - x * x)]
      zero := Or.inr (by
        show 1 / 2 - Real.smoothTransition (1 - 0 * 0) = -1 / 2
        rw [zero_mul, sub_zero, Real.smoothTransition.one]
        norm_num) }
  have hΦ₁ : IsFibreHeightChange I fun x z => F (a₁ x) z :=
    isFibreHeightChange_of_shearFamily (L := L / 4) hFs (fun α hα => hFpos α (by linarith)) hF0
      ha₁ hbd₁ fun x => by linarith [hM₁ x]
  have hΦ₂ : IsFibreHeightChange I fun x z => F (a₂ x) z :=
    isFibreHeightChange_of_shearFamily (L := L / 4) hFs (fun α hα => hFpos α (by linarith)) hF0
      ha₂ hbd₂ fun x => by linarith [hM₂ x]
  have hTw := hT w hw hw0
  refine ⟨fun x z => F (a₁ x) z, fun x z => F (a₂ x) z,
    StatedTangle.ofParam (hTw.heightMap hΦ₁) σ, StatedTangle.ofParam (hTw.heightMap hΦ₂) σ,
    hΦ₁, hΦ₂, fun k k' s hs s' hs' hWs hWs' hcomp hlt' =>
      h.shear_core_lt hψ hp₁ hs hs' hWs hWs' hcomp hlt' (Or.inl rfl),
    fun k k' s hs s' hs' hWs hWs' hcomp hlt' hne =>
      h.shear_core_lt hψ hp₂ hs hs' hWs hWs' hcomp hlt' (Or.inr hne),
    h.shear_core_lt_of_zero hψ hp₂ ?_,
    h.isVerticalRealisation hψ hp₁ hF hΦ₁ hTw (hvc w hw hw0) σ,
    h.isVerticalRealisation hψ hp₂ hF hΦ₂ hTw (hvc w hw hw0) σ,
    h.isWallHeightExchange hψ hp₁ hp₂ hdiff ?_ ?_ ?_⟩
  · show 1 / 2 - Real.smoothTransition (1 - 0 * 0) = -1 / 2
    rw [zero_mul, sub_zero, Real.smoothTransition.one]
    norm_num
  · rw [StatedTangle.ofParam_val]
    exact bandSystemSet_heightMap _ _ _
  · rw [StatedTangle.ofParam_val]
    exact bandSystemSet_heightMap _ _ _
  · rw [StatedTangle.ofParam_val, StatedTangle.ofParam_val]
    exact (hTw.bandEnds_heightMap hΦ₁ σ).trans (hTw.bandEnds_heightMap hΦ₂ σ).symm

end Skein.KRel
