/-
The staircase triangulation of a triangular prism inside a standard simplex.
-/
import Canon.Lemmas.LowDimensionalTopology.Topology.CylinderPush
import Canon.Lemmas.LowDimensionalTopology.Topology.TriangleDisc
import Canon.Triangulation.Basic

/-!
# Prisms in a simplex

Six corners `a, b, c, a', b', c'` give three faces `{a, b, c, c'}`, `{a, b, b', c'}`,
`{a, a', b', c'}` of a simplex.  Their union is a product of the disc and the unit interval: a
point moves from the lower triangle to the upper one, its mass climbing first at `c`, then at `b`,
then at `a`.

## Main definitions and results

* `LowDimensionalTopology.Prism.point`, `corner`, `point_eq_corner`.
* `LowDimensionalTopology.Prism.point_injective`, `image_point`.
-/

open Set Finset AbstractSimplicialComplex
open LowDimensionalTopology.TriangleDisc (weight)

noncomputable section

namespace LowDimensionalTopology.Prism

variable {N : ℕ}

/-- The point with the given weights at the given corners. -/
def weighted {m : ℕ} (v : Fin m → Fin N) (w : Fin m → ℝ) : Fin N → ℝ :=
  ∑ j, Pi.single (v j) (w j)

theorem weighted_apply {m : ℕ} (v : Fin m → Fin N) (w : Fin m → ℝ) (i : Fin N) :
    weighted v w i = ∑ j, if v j = i then w j else 0 := by
  simp [weighted, Pi.single_apply, eq_comm]

theorem weighted_corner {m : ℕ} {v : Fin m → Fin N} (hv : Function.Injective v) (w : Fin m → ℝ)
    (j : Fin m) : weighted v w (v j) = w j := by
  simp [weighted_apply, hv.eq_iff]

theorem weighted_off {m : ℕ} {v : Fin m → Fin N} (w : Fin m → ℝ) {i : Fin N} (hi : ∀ j, v j ≠ i) :
    weighted v w i = 0 := by
  simp [weighted_apply, hi]

/-- A point of a face is weighted by its own coordinates. -/
theorem weighted_eq_self {m : ℕ} {v : Fin m → Fin N} (hv : Function.Injective v)
    {x : Fin N → ℝ} (hx : ∀ i, (∀ j, v j ≠ i) → x i = 0) : weighted v (fun j => x (v j)) = x := by
  funext i
  by_cases h : ∃ j, v j = i
  · obtain ⟨j, rfl⟩ := h
    exact weighted_corner hv _ j
  · rw [weighted_off _ (not_exists.1 h), hx i (not_exists.1 h)]

theorem continuous_weighted {m : ℕ} (v : Fin m → Fin N) : Continuous (weighted v) :=
  continuous_finsetSum _ fun j _ => continuous_pi fun i => by
    by_cases h : i = v j
    · subst h
      simpa using continuous_apply j
    · simpa [Pi.single_apply, h] using continuous_const

/-- The weights at height `s` above lower weights `q`. -/
def climb (q : Fin 3 → ℝ) (s : ℝ) : Fin 6 → ℝ :=
  ![q 0 - max 0 (s - q 2 - q 1), q 1 - min (q 1) (max 0 (s - q 2)), q 2 - min (q 2) s,
    max 0 (s - q 2 - q 1), min (q 1) (max 0 (s - q 2)), min (q 2) s]

theorem continuous_climb : Continuous fun p : (Fin 3 → ℝ) × ℝ => climb p.1 p.2 :=
  continuous_pi fun j => by fin_cases j <;> simp [climb] <;> fun_prop

/-- The climbed weights give back the lower ones and the height. -/
theorem climb_facts {q : Fin 3 → ℝ} (hq : ∀ j, 0 ≤ q j) {s : ℝ} (h0 : 0 ≤ s)
    (h1 : s ≤ ∑ j, q j) :
    (∀ j, 0 ≤ climb q s j) ∧ climb q s 0 + climb q s 3 = q 0 ∧
      climb q s 1 + climb q s 4 = q 1 ∧ climb q s 2 + climb q s 5 = q 2 ∧
      climb q s 3 + climb q s 4 + climb q s 5 = s := by
  rw [Fin.sum_univ_three] at h1
  have ha := hq 0
  have hb := hq 1
  have hc := hq 2
  refine ⟨fun j => ?_, by simp [climb], by simp [climb], by simp [climb], ?_⟩
  · fin_cases j <;> simp [climb, ha, hb, hc, h0]
    linarith
  · simp only [climb, Matrix.cons_val]
    rcases le_total s (q 2) with h | h
    · rw [min_eq_right h, max_eq_left (by linarith : s - q 2 - q 1 ≤ 0),
        max_eq_left (by linarith : s - q 2 ≤ 0), min_eq_right hb]
      ring
    rw [min_eq_left h, max_eq_right (by linarith : 0 ≤ s - q 2)]
    rcases le_total (s - q 2) (q 1) with h' | h'
    · rw [min_eq_right h', max_eq_left (by linarith : s - q 2 - q 1 ≤ 0)]
      ring
    · rw [min_eq_left h', max_eq_right (by linarith : 0 ≤ s - q 2 - q 1)]
      ring

/-- The three faces of a prism by places. -/
def places : Fin 3 → Finset (Fin 6) := ![{0, 1, 2, 5}, {0, 1, 4, 5}, {0, 3, 4, 5}]

/-- The climbed weights live on one of the faces. -/
theorem exists_climb_supported {q : Fin 3 → ℝ} (hq : ∀ j, 0 ≤ q j) (s : ℝ) :
    ∃ k, ∀ j ∉ places k, climb q s j = 0 := by
  have hb := hq 1
  rcases le_total s (q 2) with h | h
  · refine ⟨0, fun j hj => ?_⟩
    fin_cases j <;> simp [places] at hj <;>
      simp [climb, h, hb, (by linarith : s - q 2 - q 1 ≤ 0)]
  rcases le_total (s - q 2) (q 1) with h' | h'
  · refine ⟨1, fun j hj => ?_⟩
    fin_cases j <;> simp [places] at hj <;>
      simp [climb, h, (by linarith : s - q 2 - q 1 ≤ 0)]
  · refine ⟨2, fun j hj => ?_⟩
    fin_cases j <;> simp [places] at hj <;> simp [climb, h, h']

/-- Weights on one of the faces are climbed. -/
theorem climb_of_supported {w : Fin 6 → ℝ} (hw : ∀ j, 0 ≤ w j) {k : Fin 3}
    (hk : ∀ j ∉ places k, w j = 0) :
    climb ![w 0 + w 3, w 1 + w 4, w 2 + w 5] (w 3 + w 4 + w 5) = w := by
  have := hw 1
  have := hw 2
  have := hw 3
  have := hw 4
  funext j
  fin_cases k
  · have h1 : w 3 = 0 := hk 3 (by decide)
    have h2 : w 4 = 0 := hk 4 (by decide)
    fin_cases j <;> simp [climb, *]
    all_goals linarith
  · have h1 : w 2 = 0 := hk 2 (by decide)
    have h2 : w 3 = 0 := hk 3 (by decide)
    fin_cases j <;> simp [climb, *]
  · have h1 : w 1 = 0 := hk 1 (by decide)
    have h2 : w 2 = 0 := hk 2 (by decide)
    have h3 : min (w 5) (w 3 + w 4 + w 5) = w 5 := min_eq_left (by linarith)
    fin_cases j <;> simp [climb, *]

/-- The point of the prism over a point of the disc at a height. -/
def point (v : Fin 6 → Fin N) (z : ℂ) (s : ℝ) : Fin N → ℝ :=
  weighted v (climb (weight 1 z) s)

/-- The point of a triangle over a point of the disc. -/
def corner (v : Fin 3 → Fin N) (z : ℂ) : Fin N → ℝ := weighted v (weight 1 z)

theorem continuous_point (v : Fin 6 → Fin N) : Continuous fun p : ℂ × ℝ => point v p.1 p.2 :=
  (continuous_weighted v).comp (continuous_climb.comp ((continuous_pi fun j =>
    (TriangleDisc.continuous_weight j).comp (continuous_const.prodMk continuous_fst)).prodMk
      continuous_snd))

/-- At the two ends the prism is its two triangles. -/
theorem point_eq_corner (v : Fin 6 → Fin N) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    point v z 0 = corner ![v 0, v 1, v 2] z ∧ point v z 1 = corner ![v 3, v 4, v 5] z := by
  have hq := TriangleDisc.weight_nonneg_iff.2 hz
  have hs := TriangleDisc.sum_weight 1 z
  rw [Fin.sum_univ_three] at hs
  have h0 : climb (weight 1 z) 0 = ![weight 1 z 0, weight 1 z 1, weight 1 z 2, 0, 0, 0] := by
    funext j
    fin_cases j <;> simp [climb, hq 1, hq 2]
    all_goals linarith [hq 1, hq 2]
  have h1 : climb (weight 1 z) 1 = ![0, 0, 0, weight 1 z 0, weight 1 z 1, weight 1 z 2] := by
    have hm : max 0 (1 - weight 1 z 2 - weight 1 z 1) = weight 1 z 0 := by
      rw [max_eq_right] <;> linarith [hq 0]
    have hn : min (weight 1 z 1) (max 0 (1 - weight 1 z 2)) = weight 1 z 1 :=
      min_eq_left ((le_max_right _ _).trans' (by linarith [hq 0]))
    have hl : min (weight 1 z 2) 1 = weight 1 z 2 := min_eq_left (by linarith [hq 0, hq 1])
    funext j
    fin_cases j <;> simp [climb, hm, hn, hl]
  constructor
  · simp [point, corner, weighted, Fin.sum_univ_six, Fin.sum_univ_three, h0]
  · simp [point, corner, weighted, Fin.sum_univ_six, Fin.sum_univ_three, h1]

variable {v : Fin 6 → Fin N}

/-- The coordinates of a point of the prism. -/
theorem point_apply (hv : Function.Injective v) {z : ℂ} (hz : ‖z‖ ≤ 1) {s : ℝ} (h0 : 0 ≤ s)
    (h1 : s ≤ 1) :
    point v z s (v 0) + point v z s (v 3) = weight 1 z 0 ∧
      point v z s (v 1) + point v z s (v 4) = weight 1 z 1 ∧
      point v z s (v 2) + point v z s (v 5) = weight 1 z 2 ∧
      point v z s (v 3) + point v z s (v 4) + point v z s (v 5) = s := by
  simp only [point, weighted_corner hv]
  exact (climb_facts (TriangleDisc.weight_nonneg_iff.2 hz) h0
    (h1.trans_eq (TriangleDisc.sum_weight 1 z).symm)).2

/-- The point determines the point of the disc and the height. -/
theorem point_injective (hv : Function.Injective v) {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (h : point v z s = point v w t) : z = w ∧ s = t := by
  obtain ⟨a0, a1, a2, a3⟩ := point_apply hv hz hs0 hs1
  obtain ⟨b0, b1, b2, b3⟩ := point_apply hv hw ht0 ht1
  rw [h] at a0 a1 a2 a3
  refine ⟨(TriangleDisc.weight_injective (ρ := 1) (ρ' := 1) fun j => ?_).2, a3.symm.trans b3⟩
  fin_cases j
  · exact a0.symm.trans b0
  · exact a1.symm.trans b1
  · exact a2.symm.trans b2

/-- **The prism is the union of its three faces.** -/
theorem image_point (hv : Function.Injective v) :
    (fun p : ℂ × ℝ => point v p.1 p.2) '' (Metric.closedBall 0 1 ×ˢ Set.Icc 0 1) =
      ⋃ k, closedFace ((places k).image v) := by
  ext x
  constructor
  · rintro ⟨⟨z, s⟩, ⟨hz, hs0, hs1⟩, rfl⟩
    have hz' := mem_closedBall_zero_iff.1 hz
    have hq := TriangleDisc.weight_nonneg_iff.2 hz'
    have hsum : (∑ j, weight 1 z j) = 1 := TriangleDisc.sum_weight 1 z
    obtain ⟨hpos, e0, e1, e2, -⟩ := climb_facts hq hs0 (hs1.trans_eq hsum.symm)
    obtain ⟨k, hk⟩ := exists_climb_supported hq s
    refine mem_iUnion.2 ⟨k, ⟨⟨fun i => ?_, ?_⟩, fun i hi => ?_⟩⟩
    · by_cases h : ∃ j, v j = i
      · obtain ⟨j, rfl⟩ := h
        simp only [point]
        rw [weighted_corner hv]
        exact hpos j
      · simp only [point]
        rw [weighted_off _ (not_exists.1 h)]
    · rw [Fin.sum_univ_three] at hsum
      simp only [point, weighted_apply]
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, Fin.sum_univ_six]
      linarith
    · by_cases h : ∃ j, v j = i
      · obtain ⟨j, rfl⟩ := h
        simp only [point]
        rw [weighted_corner hv]
        exact hk j fun hj => hi (Finset.mem_image_of_mem v hj)
      · simp only [point]
        rw [weighted_off _ (not_exists.1 h)]
  · rintro ⟨_, ⟨k, rfl⟩, ⟨hpos, hsum⟩, hoff⟩
    set w : Fin 6 → ℝ := fun j => x (v j)
    have hw : ∀ j, 0 ≤ w j := fun j => hpos _
    have hx : weighted v w = x := weighted_eq_self hv fun i hi =>
      hoff i fun hmem => by
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hmem
        exact hi j rfl
    have hk : ∀ j ∉ places k, w j = 0 := fun j hj => hoff _ fun hmem => by
      obtain ⟨j', hj', he⟩ := Finset.mem_image.1 hmem
      exact hj (hv he ▸ hj')
    have htot : ∑ j, w j = 1 := by
      rw [← hsum, ← hx]
      simp only [weighted_apply]
      rw [Finset.sum_comm]
      simp [w]
    rw [Fin.sum_univ_six] at htot
    set q : Fin 3 → ℝ := ![w 0 + w 3, w 1 + w 4, w 2 + w 5] with hqdef
    have hq : ∀ j, 0 ≤ q j := fun j => by fin_cases j <;> simp [q, add_nonneg, hw]
    have hq1 : ∑ j, q j = 1 := by
      simp [q, Fin.sum_univ_three]
      linarith
    obtain ⟨z, hz, hzq⟩ := TriangleDisc.exists_weight_eq hq
    rw [hq1] at hz hzq
    refine ⟨(z, w 3 + w 4 + w 5), ⟨mem_closedBall_zero_iff.2 hz,
      add_nonneg (add_nonneg (hw 3) (hw 4)) (hw 5), ?_⟩, ?_⟩
    · linarith [hw 0, hw 1, hw 2]
    · show point v z _ = x
      rw [point, funext hzq, hqdef, climb_of_supported hw hk, hx]

end LowDimensionalTopology.Prism

end
