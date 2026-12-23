import Canon.Other.Proofs.Lemmas.Manifold.GridExterior.TubeBoxes
import Canon.Other.Proofs.Lemmas.Manifold.DiscPattern.Acyclic

/-!
# The tube near the steps of a lattice polygon

A cell that holds a point less than `ε` from a step, in every coordinate, is a cell of the tube,
and a point of a cell of the tube is at most `ε` from a step. So the exterior misses the polygon,
and a small disc spanning it leaves the exterior only in parts that reach its rim: from a point of
such a part the segment to a nearby rim point on the same step stays off the exterior.

## Main results

* `Canon.IsLatticePolygon.stepPoint_notMem_body`: the exterior misses the polygon.
* `Canon.IsLatticePolygon.exists_rim_segment`: the segment to the rim stays off the exterior.
-/

noncomputable section

open Set

namespace Canon

open GridExterior GridPoint LatticePolygon

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- A point on the line of a step. -/
private abbrev onStep (L : List (ℤ × ℤ × ℤ)) (s : ℝ) (k : ℕ) : E :=
  stepPoint s (coord (point L k)) (coord (point L (k + 1)) - coord (point L k))

variable {θ ε : ℝ} {L : List (ℤ × ℤ × ℤ)}

namespace LatticePolygon

/-- The points of the exterior are those of the boxes of its cells. -/
theorem body_eq (hmono : StrictMono (plane θ ε)) :
    DiscPattern.body (exterior L) (GridPoint.place θ ε) = ⋃ c ∈ exteriorCells L, cellBox θ ε c :=
  iUnion_convexHull_kuhnComplex hmono _

end LatticePolygon

/-- A coordinate of a point on a step. -/
theorem stepPoint_apply (k : ℕ) (s : ℝ) (i : Fin 3) :
    onStep L s k i = coord (point L k) i + s * direction L k i := by
  simp [stepPoint, direction]

/-- The points on the step `k` are those of the segment between its ends. -/
theorem segment_latticePoint (k : ℕ) :
    segment ℝ (latticePoint (coord (point L k))) (latticePoint (coord (point L (k + 1)))) =
      (onStep L · k) '' Icc (0 : ℝ) 1 := by
  rw [segment_eq_image']
  refine image_congr fun s _ => ?_
  ext i
  simp [latticePoint, stepPoint]

namespace IsLatticePolygon

variable (h : IsLatticePolygon L)
include h

/-- A cell that holds a point nearer than `ε` to a step is in the tube. -/
theorem mem_tubeCells_of_near (h0 : 0 < ε) (h1 : ε < θ) (h2 : θ < 1 - ε) {k : ℕ} {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) {y : E} (hy : ∀ i, |y i - onStep L s k i| < ε) {c : GridPoint}
    (hc : y ∈ cellBox θ ε c) : c ∈ tubeCells L := by
  have hmono := plane_strictMono h0 h1 h2
  obtain ⟨a, d, hd1, hd⟩ := h.exists_direction k
  have hy' : ∀ i, |y i - (coord (point L k) i + s * direction L k i)| < ε := fun i => by
    rw [← stepPoint_apply]; exact hy i
  have off : ∀ i, i ≠ a → coord c i = 3 * coord (point L k) i := fun i hi => by
    have hb := abs_lt.1 (hy' i)
    rw [hd, if_neg hi, Int.cast_zero, mul_zero, add_zero] at hb
    obtain ⟨q₀, q₁, -, -⟩ := plane_about θ ε (coord (point L k) i)
    have u := hmono.lt_iff_lt.1 ((hc i).1.trans_lt (by rw [q₁]; linarith : y i < _))
    have v := hmono.lt_iff_lt.1 ((by rw [q₀]; linarith : plane θ ε _ < y i).trans_le (hc i).2)
    omega
  obtain ⟨r, hr, hra⟩ : ∃ r : ℕ, r ≤ 3 ∧ coord c a = 3 * coord (point L k) a + r * d := by
    have hb := abs_lt.1 (hy' a)
    rw [hd, if_pos rfl] at hb
    set n := coord (point L k) a
    rcases (abs_eq zero_le_one).1 hd1 with rfl | rfl <;> push_cast at hb
    · have q₀ := (plane_about θ ε n).1
      have q₁ := (plane_about θ ε (n + 1)).2.1
      push_cast at q₁
      have u := hmono.lt_iff_lt.1
        ((hc a).1.trans_lt (by rw [q₁]; linarith [hs.2] : y a < plane θ ε (3 * (n + 1) + 1)))
      have v := hmono.lt_iff_lt.1
        ((by rw [q₀]; linarith [hs.1] : plane θ ε (3 * n) < y a).trans_le (hc a).2)
      exact ⟨(coord c a - 3 * n).toNat, by omega, by omega⟩
    · have q₀ := (plane_about θ ε (n - 1)).1
      have q₁ := (plane_about θ ε n).2.1
      push_cast at q₀
      have u := hmono.lt_iff_lt.1
        ((hc a).1.trans_lt (by rw [q₁]; linarith [hs.1] : y a < plane θ ε (3 * n + 1)))
      have v := hmono.lt_iff_lt.1
        ((by rw [q₀]; linarith [hs.2] : plane θ ε (3 * (n - 1)) < y a).trans_le (hc a).2)
      exact ⟨(3 * n - coord c a).toNat, by omega, by omega⟩
  suffices c = tubeCell L (3 * k + r) from this ▸ tubeCell_mem L h.length_pos
  refine GridPoint.ext fun i => ?_
  have key : coord (tubeCell L (3 * k + r)) i =
      3 * coord (point L k) i + r * direction L k i := by
    rw [coord_tubeCell]
    rcases (by omega : r < 3 ∨ r = 3) with hr | rfl
    · rw [show (3 * k + r) / 3 = k by omega, show (3 * k + r) % 3 = r by omega]
    · rw [show (3 * k + 3) / 3 = k + 1 by omega, show (3 * k + 3) % 3 = 0 by omega]
      simp only [direction]
      push_cast
      ring
  rw [key, hd]
  rcases eq_or_ne i a with rfl | hi
  · rw [if_pos rfl, hra]
  · rw [if_neg hi, mul_zero, add_zero, off i hi]

/-- A point of a cell of the tube is at most `ε` from a step. -/
theorem exists_near_step (h0 : 0 < ε) (h1 : ε < θ) (h2 : θ < 1 - ε) {c : GridPoint}
    (hc : c ∈ tubeCells L) {z : E} (hz : z ∈ cellBox θ ε c) :
    ∃ k < L.length, ∃ s ∈ Icc (0 : ℝ) 1, ∀ i, |z i - onStep L s k i| ≤ ε := by
  have hmono := (plane_strictMono h0 h1 h2).monotone
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hc
  rw [Finset.mem_range] at hm
  refine ⟨m / 3, by omega, ?_⟩
  obtain ⟨a, d, hd1, hd⟩ := h.exists_direction (m / 3)
  set n := coord (point L (m / 3))
  have hbox : ∀ i, plane θ ε (3 * n i + (m % 3 : ℕ) * direction L (m / 3) i) ≤ z i ∧
      z i ≤ plane θ ε (3 * n i + (m % 3 : ℕ) * direction L (m / 3) i + 1) := fun i => by
    have := hz i
    rwa [coord_tubeCell] at this
  have off : ∀ i, (direction L (m / 3) i = 0 ∨ m % 3 = 0) → |z i - n i| ≤ ε := fun i hi => by
    have := hbox i
    rw [show ((m % 3 : ℕ) : ℤ) * direction L (m / 3) i = 0 by
      rcases hi with e | e <;> simp [e], add_zero, (plane_about θ ε (n i)).1,
      (plane_about θ ε (n i)).2.1] at this
    rw [abs_le]
    constructor <;> linarith
  rcases Nat.eq_zero_or_pos (m % 3) with h3 | h3
  · exact ⟨0, left_mem_Icc.2 zero_le_one, fun i => by
      simpa [stepPoint_apply] using off i (.inr h3)⟩
  have hlt := Nat.mod_lt m (show 3 > 0 by omega)
  refine ⟨(z a - n a) * d, ?_, fun i => ?_⟩
  · obtain ⟨l, u⟩ := hbox a
    rw [hd, if_pos rfl] at l u
    rcases (abs_eq zero_le_one).1 hd1 with rfl | rfl <;> push_cast
    · have l' := (hmono (show 3 * n a + 1 ≤ 3 * n a + (m % 3 : ℕ) * 1 by omega)).trans l
      have u' := u.trans (hmono (show 3 * n a + (m % 3 : ℕ) * 1 + 1 ≤ 3 * (n a + 1) by omega))
      rw [(plane_about θ ε (n a)).2.1] at l'
      rw [(plane_about θ ε (n a + 1)).1] at u'
      push_cast at u'
      constructor <;> linarith
    · have l' := (hmono
        (show 3 * (n a - 1) + 1 ≤ 3 * n a + (m % 3 : ℕ) * (-1) by omega)).trans l
      have u' := u.trans (hmono (show 3 * n a + (m % 3 : ℕ) * (-1) + 1 ≤ 3 * n a by omega))
      rw [(plane_about θ ε (n a - 1)).2.1] at l'
      rw [(plane_about θ ε (n a)).1] at u'
      push_cast at l'
      constructor <;> linarith
  · rw [stepPoint_apply]
    rcases eq_or_ne i a with rfl | hi
    · rw [hd, if_pos rfl]
      rcases (abs_eq zero_le_one).1 hd1 with rfl | rfl <;> simp [n, h0.le]
    · have h0' : direction L (m / 3) i = 0 := by rw [hd, if_neg hi]
      simpa [h0', n] using off i (.inl h0')

/-- The exterior misses the points nearer than `ε` to a step. -/
theorem notMem_body_of_near (h0 : 0 < ε) (h1 : ε < θ) (h2 : θ < 1 - ε) {k : ℕ} {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) {y : E} (hy : ∀ i, |y i - onStep L s k i| < ε) :
    y ∉ DiscPattern.body (exterior L) (GridPoint.place θ ε) := fun hb => by
  rw [body_eq (plane_strictMono h0 h1 h2)] at hb
  obtain ⟨c, hc, hyc⟩ := mem_iUnion₂.1 hb
  exact (Finset.mem_sdiff.1 hc).2 (h.mem_tubeCells_of_near h0 h1 h2 hs hy hyc)

/-- The exterior misses the polygon. -/
theorem stepPoint_notMem_body (h0 : 0 < ε) (h1 : ε < θ) (h2 : θ < 1 - ε) {k : ℕ} {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    onStep L s k ∉ DiscPattern.body (exterior L) (GridPoint.place θ ε) :=
  h.notMem_body_of_near h0 h1 h2 (k := k) hs fun i => by rwa [sub_self, abs_zero]

/-- A point of the box off the exterior is at most `ε` from a step, and the segment from it to any
point of that step stays off the exterior. -/
theorem exists_rim_segment (h0 : 0 < ε) (h1 : ε < θ) (h2 : θ < 1 - ε) {z : E}
    (hz : ∀ i, |z i| ≤ radius L + 1 / 2)
    (hb : z ∉ DiscPattern.body (exterior L) (GridPoint.place θ ε)) :
    ∃ k < L.length, (∃ s ∈ Icc (0 : ℝ) 1, ∀ i, |z i - onStep L s k i| ≤ ε) ∧
      ∀ r ∈ Icc (0 : ℝ) 1,
        Disjoint (segment ℝ z (onStep L r k))
          (DiscPattern.body (exterior L) (GridPoint.place θ ε)) := by
  obtain ⟨c, hc, hzc⟩ := exists_cellBox_of_abs_le h0 h1 h2 hz
  have hct : c ∈ tubeCells L := by
    by_contra hn
    exact hb (by
      rw [body_eq (plane_strictMono h0 h1 h2)]
      exact mem_iUnion₂.2 ⟨c, Finset.mem_sdiff.2 ⟨hc, hn⟩, hzc⟩)
  obtain ⟨k, hk, s, hs, hnear⟩ := h.exists_near_step h0 h1 h2 hct hzc
  refine ⟨k, hk, ⟨s, hs, hnear⟩, fun r hr => disjoint_left.2 fun w hw => ?_⟩
  obtain ⟨a, b, ha, hb', hab, rfl⟩ := hw
  rcases hb'.eq_or_lt with rfl | hbpos
  · rw [show a = 1 by linarith, one_smul, zero_smul, add_zero]
    exact hb
  refine h.notMem_body_of_near h0 h1 h2 (k := k) (convex_Icc 0 1 hs hr ha hb' hab) fun i => ?_
  rw [stepPoint_apply]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, stepPoint_apply]
  have hi := hnear i
  rw [stepPoint_apply] at hi
  rw [show a * z i + b * (coord (point L k) i + r * direction L k i) -
    (coord (point L k) i + (a * s + b * r) * direction L k i) =
    a * (z i - (coord (point L k) i + s * direction L k i)) by
      linear_combination (coord (point L k) i : ℝ) * hab, abs_mul, abs_of_nonneg ha]
  have h01 : a < 1 := by linarith
  nlinarith [abs_nonneg (z i - (coord (point L k) i + s * direction L k i))]

end IsLatticePolygon

end Canon
