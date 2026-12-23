/-
Turning a triangular ring inside out.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.PiecesOn
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.LinearAlgebra.AffineSpace.Basis
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Turning a triangular ring inside out

Seen from a point inside a triangle, a point of the plane has a gauge and a share of each corner.
The ring between the levels `r` and one goes onto the ring between `R` and one, whether `R` is on
the other side of one or not, by changing the shares piecewise affinely; the level one stays.

## Main definitions

* `LowDimensionalTopology.Tower.Plane.cornerGauge`, `cornerShare`: the gauge and the shares.
* `LowDimensionalTopology.Tower.Plane.ringMap`: the map of the rings.

## Main results

* `LowDimensionalTopology.Tower.Plane.ringMap_ringMap`: the two maps are inverse to each other.
* `LowDimensionalTopology.Tower.Plane.hasPiecesOn_ringMap`: `3 * 3 ^ 3` pieces.
-/

open Set

noncomputable section

namespace LowDimensionalTopology.Tower.Plane

variable (B : AffineBasis (Fin 3) ℝ ℂ) (q : ℂ)

/-- The gauge about `q`: one on the boundary of the triangle. -/
def cornerGauge (y : ℂ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i => 1 - B.coord i y / B.coord i q

/-- The share of a corner in a point seen from `q`. -/
def cornerShare (i : Fin 3) (y : ℂ) : ℝ :=
  B.coord i y - B.coord i q * (1 - cornerGauge B q y)

/-- The point with given shares. -/
def ofShares (z : Fin 3 → ℝ) : ℂ :=
  q + ∑ i, z i • (B i - q)

/-- The part of the distance from the middle that is scaled. -/
def clampShare (ρ u s : ℝ) : ℝ :=
  max 0 (min (2 * s - ρ) (2 * (u - ρ)))

/-- The share after the change of the gauge: `ρ` is the position between the two levels. -/
def newShare (a ρ u s : ℝ) : ℝ :=
  s + (a - 1) / 2 * clampShare ρ u s

/-- The position of a level between `r` and one. -/
def levelPos (r u : ℝ) : ℝ :=
  (u - r) / (1 - r)

/-- The ring between the levels `r` and one. -/
def ring (r : ℝ) : Set ℂ :=
  {y | 0 ≤ levelPos r (cornerGauge B q y) ∧ levelPos r (cornerGauge B q y) ≤ 1}

/-- The map of the ring between `r` and one to that between `R` and one. -/
def ringMap (r R : ℝ) (y : ℂ) : ℂ :=
  ofShares B q fun i => newShare (R / r) (levelPos r (cornerGauge B q y)) (cornerGauge B q y)
    (cornerShare B q i y)

/-- The coordinates of the point with given shares. -/
theorem coord_ofShares (z : Fin 3 → ℝ) (i : Fin 3) :
    B.coord i (ofShares B q z) = B.coord i q * (1 - ∑ j, z j) + z i := by
  have hlin : ∀ j, (B.coord i).linear (B j - q) = B.coord i (B j) - B.coord i q := fun j => by
    simpa using (B.coord i).linearMap_vsub (B j) q
  rw [ofShares, add_comm, ← vadd_eq_add, AffineMap.map_vadd, map_sum, vadd_eq_add]
  simp only [map_smul, smul_eq_mul, hlin, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  have : ∑ j, z j * B.coord i (B j) = z i := by simp [B.coord_apply]
  rw [this]
  ring

variable {B q} (hq : ∀ i, 0 < B.coord i q)

include hq

/-- The gauge of the point with given shares. -/
theorem cornerGauge_ofShares {z : Fin 3 → ℝ} (hz : ∀ i, 0 ≤ z i) (h0 : ∃ i, z i = 0) :
    cornerGauge B q (ofShares B q z) = ∑ j, z j := by
  have key : ∀ i, 1 - B.coord i (ofShares B q z) / B.coord i q =
      (∑ j, z j) - z i / B.coord i q := fun i => by
    rw [coord_ofShares]
    field_simp [(hq i).ne']
    ring
  refine le_antisymm (Finset.sup'_le _ _ fun i _ => ?_) ?_
  · rw [key]
    exact sub_le_self _ (div_nonneg (hz i) (hq i).le)
  · obtain ⟨i, hi⟩ := h0
    refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ i))
    rw [key, hi, zero_div, sub_zero]

/-- The shares of the point with given shares. -/
theorem cornerShare_ofShares {z : Fin 3 → ℝ} (hz : ∀ i, 0 ≤ z i) (h0 : ∃ i, z i = 0) (i : Fin 3) :
    cornerShare B q i (ofShares B q z) = z i := by
  rw [cornerShare, cornerGauge_ofShares hq hz h0, coord_ofShares]
  ring

/-- A share is nowhere negative. -/
theorem cornerShare_nonneg (i : Fin 3) (y : ℂ) : 0 ≤ cornerShare B q i y := by
  have h : 1 - B.coord i y / B.coord i q ≤ cornerGauge B q y :=
    Finset.le_sup' (fun i => 1 - B.coord i y / B.coord i q) (Finset.mem_univ i)
  have := mul_le_mul_of_nonneg_left h (hq i).le
  rw [mul_sub, mul_one, mul_div_cancel₀ _ (hq i).ne'] at this
  rw [cornerShare]
  linarith

/-- Some share vanishes. -/
theorem exists_cornerShare_eq_zero (y : ℂ) : ∃ i, cornerShare B q i y = 0 := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    fun i => 1 - B.coord i y / B.coord i q
  refine ⟨i, ?_⟩
  rw [cornerShare, cornerGauge, hi]
  field_simp [(hq i).ne']
  ring

omit hq in
/-- The shares add up to the gauge. -/
theorem sum_cornerShare (y : ℂ) : ∑ i, cornerShare B q i y = cornerGauge B q y := by
  simp only [cornerShare, Finset.sum_sub_distrib, ← Finset.sum_mul, B.sum_coord_apply_eq_one]
  ring

omit hq in
/-- A point has its shares. -/
theorem ofShares_cornerShare (y : ℂ) : ofShares B q (fun i => cornerShare B q i y) = y :=
  B.ext_elem fun i => by
    rw [coord_ofShares, sum_cornerShare, cornerShare]
    ring

/-- The triangle is where the gauge is at most one. -/
theorem cornerGauge_le_one_iff (y : ℂ) :
    cornerGauge B q y ≤ 1 ↔ y ∈ convexHull ℝ (range B) := by
  rw [B.convexHull_eq_nonneg_coord, cornerGauge, Finset.sup'_le_iff, mem_ofPred_eq]
  simp only [Finset.mem_univ, true_implies]
  refine forall_congr' fun i => ?_
  rw [sub_le_self_iff, le_div_iff₀ (hq i), zero_mul]

/-- The boundary is where it is one. -/
theorem cornerGauge_eq_one_iff (y : ℂ) :
    cornerGauge B q y = 1 ↔ (∀ i, 0 ≤ B.coord i y) ∧ ∃ i, B.coord i y = 0 := by
  constructor
  · intro h
    have hle := (cornerGauge_le_one_iff hq y).1 h.le
    rw [B.convexHull_eq_nonneg_coord] at hle
    obtain ⟨i, hi⟩ := exists_cornerShare_eq_zero hq y
    exact ⟨hle, i, by rwa [cornerShare, h, sub_self, mul_zero, sub_zero] at hi⟩
  · rintro ⟨h, i, hi⟩
    refine le_antisymm ((cornerGauge_le_one_iff hq y).2 (B.convexHull_eq_nonneg_coord ▸ h)) ?_
    refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ i))
    simp [hi]

omit hq

/-- The scaled part follows the change of the share. -/
theorem clampShare_newShare {a : ℝ} (ha : 0 < a) {ρ u : ℝ} (hu : ρ ≤ u) (s : ℝ) :
    clampShare ρ (ρ + a * (u - ρ)) (newShare a ρ u s) = a * clampShare ρ u s := by
  have hp : 0 ≤ 2 * (u - ρ) := by linarith
  have hap : 0 ≤ a * (2 * (u - ρ)) := mul_nonneg ha.le hp
  simp only [newShare, clampShare]
  rw [show 2 * (ρ + a * (u - ρ) - ρ) = a * (2 * (u - ρ)) by ring]
  rcases le_total (2 * s - ρ) 0 with h | h
  · rw [min_eq_left (h.trans hp), max_eq_left h, mul_zero, mul_zero, add_zero,
      min_eq_left (h.trans hap), max_eq_left h]
  rcases le_total (2 * s - ρ) (2 * (u - ρ)) with h' | h'
  · rw [min_eq_left h', max_eq_right h, show 2 * (s + (a - 1) / 2 * (2 * s - ρ)) - ρ =
      a * (2 * s - ρ) by ring, min_eq_left (mul_le_mul_of_nonneg_left h' ha.le),
      max_eq_right (mul_nonneg ha.le h)]
  · rw [min_eq_right h', max_eq_right hp, min_eq_right, max_eq_right hap]
    nlinarith

/-- Changing back undoes the change. -/
theorem newShare_newShare {a : ℝ} (ha : 0 < a) {ρ u : ℝ} (hu : ρ ≤ u) (s : ℝ) :
    newShare a⁻¹ ρ (ρ + a * (u - ρ)) (newShare a ρ u s) = s := by
  conv_lhs => rw [newShare, clampShare_newShare ha hu, newShare]
  field_simp
  ring

/-- Two shares with sum `u` go to shares with the sum of the new level. -/
theorem newShare_add (a ρ : ℝ) {u s t : ℝ} (hu : ρ ≤ u) (h : s + t = u) :
    newShare a ρ u s + newShare a ρ u t = ρ + a * (u - ρ) := by
  have key : clampShare ρ u s + clampShare ρ u t = 2 * (u - ρ) := by
    have e : 2 * t - ρ = 2 * (u - ρ) - (2 * s - ρ) := by rw [← h]; ring
    rw [clampShare, clampShare, e]
    rcases le_total (2 * s - ρ) 0 with h1 | h1
    · rw [min_eq_left (by linarith), max_eq_left h1, min_eq_right (by linarith),
        max_eq_right (by linarith), zero_add]
    rcases le_total (2 * s - ρ) (2 * (u - ρ)) with h2 | h2
    · rw [min_eq_left h2, max_eq_right h1, min_eq_left (by linarith), max_eq_right (by linarith)]
      ring
    · rw [min_eq_right h2, max_eq_right (by linarith), min_eq_left (by linarith),
        max_eq_left (by linarith), add_zero]
  rw [newShare, newShare]
  linear_combination h + (a - 1) / 2 * key

/-- No share becomes negative. -/
theorem newShare_nonneg {a ρ u s : ℝ} (ha : 0 < a) (hρ : 0 ≤ ρ) (hs : 0 ≤ s) :
    0 ≤ newShare a ρ u s := by
  have h0 : 0 ≤ clampShare ρ u s := le_max_left _ _
  have h1 : clampShare ρ u s ≤ 2 * s :=
    max_le (by linarith) ((min_le_left _ _).trans (by linarith))
  rw [newShare]
  nlinarith [mul_nonneg ha.le h0]

/-- No share stays none. -/
theorem newShare_zero {a ρ u : ℝ} (hρ : 0 ≤ ρ) : newShare a ρ u 0 = 0 := by
  rw [newShare, clampShare, max_eq_left ((min_le_left _ _).trans (by linarith))]
  ring

section Map

variable {r R : ℝ} (hr : 0 < r) (hr1 : r ≠ 1) (hR : 0 < R) (hR1 : R ≠ 1)

include hr hr1

/-- In the ring the position is at most the gauge. -/
theorem levelPos_le {u : ℝ} (h : levelPos r u ≤ 1) : levelPos r u ≤ u := by
  have hne : 1 - r ≠ 0 := sub_ne_zero.2 hr1.symm
  have e : u - levelPos r u = r * (1 - levelPos r u) := by
    rw [levelPos]; field_simp; ring
  nlinarith

include hR hR1 hq

/-- **The gauge and shares of the image.** -/
theorem cornerGauge_ringMap {y : ℂ} (hy : y ∈ ring B q r) :
    cornerGauge B q (ringMap B q r R y) = R + (1 - R) * levelPos r (cornerGauge B q y) ∧
      (∀ i, cornerShare B q i (ringMap B q r R y) = newShare (R / r)
        (levelPos r (cornerGauge B q y)) (cornerGauge B q y) (cornerShare B q i y)) ∧
      ringMap B q r R y ∈ ring B q R := by
  obtain ⟨hρ, hρ1⟩ := hy
  set u := cornerGauge B q y with hu
  set ρ := levelPos r u with hρdef
  have hρu := levelPos_le hr hr1 hρ1
  obtain ⟨i₀, hi₀⟩ := exists_cornerShare_eq_zero hq y
  have hz : ∀ i, 0 ≤ newShare (R / r) ρ u (cornerShare B q i y) := fun i =>
    newShare_nonneg (div_pos hR hr) hρ (cornerShare_nonneg hq i y)
  have h0 : ∃ i, newShare (R / r) ρ u (cornerShare B q i y) = 0 :=
    ⟨i₀, by rw [hi₀]; exact newShare_zero hρ⟩
  have hg : cornerGauge B q (ringMap B q r R y) = R + (1 - R) * ρ := by
    rw [ringMap, cornerGauge_ofShares hq hz h0]
    have hsum := sum_cornerShare (B := B) (q := q) y
    rw [Fin.sum_univ_three] at hsum ⊢
    have e : u - ρ = r * (1 - ρ) := by
      rw [hρdef, levelPos]; field_simp [sub_ne_zero.2 hr1.symm]; ring
    have key : ρ + R / r * (u - ρ) = R + (1 - R) * ρ := by
      rw [e]; field_simp; ring
    rw [← key]
    fin_cases i₀ <;> simp at hi₀ <;> rw [hi₀] at hsum ⊢
    · rw [newShare_zero hρ, zero_add, newShare_add _ _ hρu (by linarith)]
    · rw [newShare_zero hρ, add_zero, newShare_add _ _ hρu (by linarith)]
    · rw [newShare_zero hρ, add_zero, newShare_add _ _ hρu (by linarith)]
  refine ⟨hg, fun i => by rw [ringMap, cornerShare_ofShares hq hz h0], ?_⟩
  have : levelPos R (R + (1 - R) * ρ) = ρ := by
    rw [levelPos]; field_simp [sub_ne_zero.2 hR1.symm]; ring
  show _ ∧ _
  rw [hg, this]
  exact ⟨hρ, hρ1⟩

/-- **The two maps are inverse to each other.** -/
theorem ringMap_ringMap {y : ℂ} (hy : y ∈ ring B q r) :
    ringMap B q R r (ringMap B q r R y) = y := by
  obtain ⟨hg, hs, -⟩ := cornerGauge_ringMap hq hr hr1 hR hR1 hy
  have hρu := levelPos_le hr hr1 hy.2
  conv_lhs => rw [ringMap]
  conv_rhs => rw [← ofShares_cornerShare (B := B) (q := q) y]
  congr 1
  funext i
  rw [hs i, hg, show levelPos R (R + (1 - R) * levelPos r (cornerGauge B q y)) =
    levelPos r (cornerGauge B q y) by rw [levelPos]; field_simp [sub_ne_zero.2 hR1.symm]; ring]
  set ρ := levelPos r (cornerGauge B q y) with hρdef
  have e : cornerGauge B q y - ρ = r * (1 - ρ) := by
    rw [hρdef, levelPos]; field_simp [sub_ne_zero.2 hr1.symm]; ring
  rw [show R + (1 - R) * ρ = ρ + R / r * (cornerGauge B q y - ρ) by rw [e]; field_simp; ring,
    ← inv_div]
  exact newShare_newShare (div_pos hR hr) hρu _

omit hR hR1 hq hr in
/-- The level one stays. -/
theorem ringMap_eq_self {y : ℂ} (hy : cornerGauge B q y = 1) : ringMap B q r R y = y := by
  conv_rhs => rw [← ofShares_cornerShare (B := B) (q := q) y]
  rw [ringMap]
  congr 1
  funext i
  have h1 : levelPos r 1 = 1 := div_self (sub_ne_zero.2 hr1.symm)
  rw [hy, h1, newShare, clampShare, sub_self, mul_zero,
    max_eq_left (min_le_right _ _), mul_zero, add_zero]

omit hr hr1 hR hR1 hq in
/-- The map is continuous. -/
theorem continuous_ringMap : Continuous (ringMap B q r R) := by
  have hg : Continuous (cornerGauge B q) := Continuous.finset_sup'_apply _ fun i _ =>
    continuous_const.sub ((B.coord i).continuous_of_finiteDimensional.div_const _)
  have hs : ∀ i, Continuous (cornerShare B q i) := fun i =>
    (B.coord i).continuous_of_finiteDimensional.sub (continuous_const.mul (continuous_const.sub hg))
  unfold ringMap ofShares newShare clampShare levelPos
  fun_prop

omit hr hr1 hR hR1 hq in
/-- **The pieces of the map.** -/
theorem hasPiecesOn_ringMap (X : Set ℂ) : HasPiecesOn (3 * 3 ^ 3) (ringMap B q r R) X := by
  let G : Fin 3 → ℂ →ᵃ[ℝ] ℝ := fun j =>
    AffineMap.const ℝ ℂ 1 - (B.coord j q)⁻¹ • B.coord j
  let P : Fin 3 → ℂ →ᵃ[ℝ] ℝ := fun j =>
    (1 - r)⁻¹ • (G j - AffineMap.const ℝ ℂ r)
  let S : Fin 3 → Fin 3 → ℂ →ᵃ[ℝ] ℝ := fun j i =>
    B.coord i - B.coord i q • (AffineMap.const ℝ ℂ 1 - G j)
  let C : Fin 3 → Fin 3 → Fin 3 → ℂ →ᵃ[ℝ] ℝ := fun j i =>
    ![0, (2 : ℝ) • S j i - P j, (2 : ℝ) • (G j - P j)]
  let N : Fin 3 → (Fin 3 → Fin 3) → ℂ →ᵃ[ℝ] ℂ := fun j c =>
    AffineMap.const ℝ ℂ q + ∑ i : Fin 3, (LinearMap.toSpanSingleton ℝ ℂ (B i - q)).toAffineMap.comp
      (S j i + ((R / r - 1) / 2) • C j i (c i))
  let e : Fin 3 × (Fin 3 → Fin 3) ≃ Fin (3 * 3 ^ 3) := Fintype.equivFinOfCardEq (by simp)
  refine ⟨fun o => N (e.symm o).1 (e.symm o).2, fun y _ => ?_⟩
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    fun i => 1 - B.coord i y / B.coord i q
  have hG : G j y = cornerGauge B q y := by
    rw [cornerGauge, hj]; simp [G, div_eq_inv_mul]
  have hP : P j y = levelPos r (cornerGauge B q y) := by
    simp [P, levelPos, hG, div_eq_inv_mul]
  have hS : ∀ i, S j i y = cornerShare B q i y := fun i => by simp [S, cornerShare, hG]
  have key : ∀ i, ∃ k, clampShare (levelPos r (cornerGauge B q y)) (cornerGauge B q y)
      (cornerShare B q i y) = C j i k y := fun i => by
    rw [clampShare]
    rcases max_choice 0 (min (2 * cornerShare B q i y - levelPos r (cornerGauge B q y))
      (2 * (cornerGauge B q y - levelPos r (cornerGauge B q y)))) with h | h
    · exact ⟨0, h.trans (by simp [C])⟩
    rcases min_choice (2 * cornerShare B q i y - levelPos r (cornerGauge B q y))
      (2 * (cornerGauge B q y - levelPos r (cornerGauge B q y))) with h' | h'
    · exact ⟨1, (h.trans h').trans (by simp [C, hP, hS])⟩
    · exact ⟨2, (h.trans h').trans (by simp [C, hP, hG])⟩
  choose c hc using key
  refine ⟨e (j, c), ?_⟩
  simp only [Equiv.symm_apply_apply]
  rw [ringMap, ofShares]
  simp only [N, AffineMap.coe_add, Pi.add_apply, AffineMap.const_apply, Fin.sum_univ_three,
    AffineMap.coe_comp, Function.comp_apply, LinearMap.coe_toAffineMap,
    LinearMap.toSpanSingleton_apply, AffineMap.coe_smul, Pi.smul_apply, smul_eq_mul, hS, ← hc,
    newShare]

end Map

end LowDimensionalTopology.Tower.Plane
