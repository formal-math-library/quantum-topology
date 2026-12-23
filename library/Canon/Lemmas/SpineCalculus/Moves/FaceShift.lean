/-
A shift of the chart of two tetrahedra along the axis of their common face.
-/
import Canon.Lemmas.SpineCalculus.Moves.BipyramidChart
import Canon.Lemmas.SpineCalculus.Moves.Starring

/-!
# A shift along the axis of a face

The chart of two tetrahedra at a side has one weight for either apex, one of which vanishes, and
three for the corners of the face. Moving weight between the apexes and the corners in proportion
to the least of the three gives a homeomorphism of the chart that fixes its boundary and carries
the barycentre of the first tetrahedron to that of the face: it straightens the tetrahedra of a
1–4 move followed by a 2–3 move into the cones from the centre of the face.

## Main definitions

* `SpineCalculus.facePoint`: the centre of the face opposite a vertex.
* `SpineCalculus.faceShift`: the shift.

## Main results

* `SpineCalculus.faceShift_eq_self`: the boundary is fixed.
* `SpineCalculus.faceShift_sideHalf_cone`, `SpineCalculus.faceShift_sideHalf_near`,
  `SpineCalculus.faceShift_sideFarHalf`: the straightening.
-/

noncomputable section

open Finset TuraevViro

namespace SpineCalculus

/-- The centre of the face opposite a vertex. -/
def facePoint (a : Fin 4) : stdSimplex ℝ (Fin 4) :=
  ⟨fun c => if c = a then 0 else 1 / 3, fun c => by dsimp only; split_ifs <;> norm_num, by
    fin_cases a <;> simp [Fin.sum_univ_four] <;> norm_num⟩

/-- The coordinates of the centre of a face. -/
theorem facePoint_apply (a c : Fin 4) :
    (facePoint a : Fin 4 → ℝ) c = if c = a then 0 else 1 / 3 :=
  rfl

namespace FaceShift

/-- The least weight at the corners of the face of a point of the standard chart. -/
def low (z : Fin 4 → ℝ) : ℝ :=
  min (2 * min (z 0) (z 1)) (min (z 2) (z 3))

/-- The weight that leaves the first apex. -/
def lose (z : Fin 4 → ℝ) : ℝ :=
  min (max (z 0 - z 1) 0) (low z)

/-- The change of each of the three weights at the face. -/
def change (z : Fin 4 → ℝ) : ℝ :=
  lose z / 3 - (low z - lose z) / 2

/-- The shift of the standard chart. -/
def move (z : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![max (z 0 - z 1) 0 - lose z + (2 * min (z 0) (z 1) + change z) / 2,
    max (z 1 - z 0) 0 + 3 / 2 * (low z - lose z) + (2 * min (z 0) (z 1) + change z) / 2,
    z 2 + change z, z 3 + change z]

/-- What the weight of the second apex falls short of three times the least at the face. -/
def room (z : Fin 4 → ℝ) : ℝ :=
  3 * low z - max (z 1 - z 0) 0

/-- The change back of each of the three weights at the face. -/
def changeBack (z : Fin 4 → ℝ) : ℝ :=
  min (2 * low z) (2 / 3 * max (z 1 - z 0) 0 + room z / 4) - low z

/-- The shift back. -/
def moveBack (z : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![max (z 0 - z 1) 0 + max (room z) 0 / 4 + (2 * min (z 0) (z 1) + changeBack z) / 2,
    max (-room z) 0 + (2 * min (z 0) (z 1) + changeBack z) / 2,
    z 2 + changeBack z, z 3 + changeBack z]

/-- Two numbers, one of them zero, added to a third are read back. -/
theorem split_add {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (h : p = 0 ∨ q = 0) (c : ℝ) :
    max (p + c - (q + c)) 0 = p ∧ max (q + c - (p + c)) 0 = q ∧ min (p + c) (q + c) = c := by
  rcases h with rfl | rfl
  · simp [hq]
  · simp [hp]

/-- The parts of the first two coordinates. -/
theorem split (z : Fin 4 → ℝ) :
    z 0 = max (z 0 - z 1) 0 + min (z 0) (z 1) ∧ z 1 = max (z 1 - z 0) 0 + min (z 0) (z 1) ∧
      (max (z 0 - z 1) 0 = 0 ∨ max (z 1 - z 0) 0 = 0) := by
  rcases le_total (z 0) (z 1) with h | h <;> simp [h]

/-- The least weight is not negative and is the least. -/
theorem low_bounds {z : Fin 4 → ℝ} (hz : z ∈ stdSimplex ℝ (Fin 4)) :
    0 ≤ low z ∧ low z ≤ 2 * min (z 0) (z 1) ∧ low z ≤ z 2 ∧ low z ≤ z 3 ∧ 0 ≤ lose z ∧
      lose z ≤ low z ∧ lose z ≤ max (z 0 - z 1) 0 := by
  have h0 : 0 ≤ low z := le_min (mul_nonneg zero_le_two (le_min (hz.1 0) (hz.1 1)))
    (le_min (hz.1 2) (hz.1 3))
  exact ⟨h0, min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans (min_le_right _ _), le_min (le_max_right _ _) h0, min_le_right _ _,
    min_le_left _ _⟩

/-- The shift stays in the chart. -/
theorem move_mem {z : Fin 4 → ℝ} (hz : z ∈ stdSimplex ℝ (Fin 4)) :
    move z ∈ stdSimplex ℝ (Fin 4) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := low_bounds hz
  obtain ⟨e0, e1, -⟩ := split z
  have hs := hz.2
  rw [Fin.sum_univ_four] at hs
  have := le_max_right (z 1 - z 0) 0
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i <;> simp [move, change] <;> linarith
  · simp [move, change, Fin.sum_univ_four]
    linarith

/-- The least weight after the shift. -/
theorem low_move {z : Fin 4 → ℝ} (hz : z ∈ stdSimplex ℝ (Fin 4)) :
    max (move z 0 - move z 1) 0 = max (z 0 - z 1) 0 - lose z ∧
      max (move z 1 - move z 0) 0 = max (z 1 - z 0) 0 + 3 / 2 * (low z - lose z) ∧
      2 * min (move z 0) (move z 1) = 2 * min (z 0) (z 1) + change z ∧
      low (move z) = low z + change z := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := low_bounds hz
  obtain ⟨-, -, hor⟩ := split z
  have hor' : max (z 0 - z 1) 0 - lose z = 0 ∨
      max (z 1 - z 0) 0 + 3 / 2 * (low z - lose z) = 0 := by
    rcases le_total (max (z 0 - z 1) 0) (low z) with h | h
    · left
      rw [lose, min_eq_left h, sub_self]
    · rw [lose, min_eq_right h, sub_self, mul_zero, add_zero]
      rcases hor with h' | h'
      · exact Or.inl (by linarith)
      · exact Or.inr h'
  have := le_max_right (z 1 - z 0) 0
  obtain ⟨a, b, c⟩ := split_add (sub_nonneg.2 h6) (by linarith) hor'
    ((2 * min (z 0) (z 1) + change z) / 2)
  have c' : 2 * min (move z 0) (move z 1) = 2 * min (z 0) (z 1) + change z := by
    simp only [move, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [c]
    ring
  refine ⟨by simpa [move] using a, by simpa [move] using b, c', ?_⟩
  rw [low, c', show move z 2 = z 2 + change z from rfl, show move z 3 = z 3 + change z from rfl,
    min_add_add_right, min_add_add_right]
  rfl

/-- The shift back undoes the shift. -/
theorem moveBack_move {z : Fin 4 → ℝ} (hz : z ∈ stdSimplex ℝ (Fin 4)) :
    moveBack (move z) = z := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := low_bounds hz
  obtain ⟨a, b, c, d⟩ := low_move hz
  obtain ⟨e0, e1, hor⟩ := split z
  set u := max (z 0 - z 1) 0 with hu
  set v := max (z 1 - z 0) 0 with hv
  have hu0 : 0 ≤ u := le_max_right _ _
  have hv0 : 0 ≤ v := le_max_right _ _
  have hr : room (move z) = 4 * lose z - v := by
    rw [room, d, b, change]
    ring
  have hvl : v = 0 ∨ lose z = 0 := hor.symm.imp_right fun h => le_antisymm (h ▸ h6) h4
  have hback : changeBack (move z) = -change z ∧ max (room (move z)) 0 = 4 * lose z ∧
      max (-room (move z)) 0 = v := by
    rcases hvl with hv' | hl
    · refine ⟨?_, by rw [hr, hv', sub_zero, max_eq_left]; linarith,
        by rw [hr, hv', sub_zero, max_eq_right]; linarith⟩
      rw [changeBack, b, hr, d, min_eq_right] <;> simp only [hv', change] <;> linarith
    · refine ⟨?_, by rw [hr, hl, mul_zero, max_eq_right]; linarith,
        by rw [hr, hl, mul_zero, zero_sub, neg_neg, max_eq_left hv0]⟩
      rw [changeBack, b, hr, d, min_eq_left] <;> simp only [hl, change] <;> linarith
  obtain ⟨k1, k2, k3⟩ := hback
  funext i
  fin_cases i
  · show max (move z 0 - move z 1) 0 + max (room (move z)) 0 / 4 +
      (2 * min (move z 0) (move z 1) + changeBack (move z)) / 2 = z 0
    rw [a, c, k1, k2]
    linarith
  · show max (-room (move z)) 0 + (2 * min (move z 0) (move z 1) + changeBack (move z)) / 2 = z 1
    rw [c, k1, k3]
    linarith
  · show z 2 + change z + changeBack (move z) = z 2
    rw [k1]
    ring
  · show z 3 + change z + changeBack (move z) = z 3
    rw [k1]
    ring

/-- The shift back stays in the chart and is undone by the shift. -/
theorem moveBack_mem_and_move_moveBack {z : Fin 4 → ℝ} (hz : z ∈ stdSimplex ℝ (Fin 4)) :
    moveBack z ∈ stdSimplex ℝ (Fin 4) ∧ move (moveBack z) = z := by
  obtain ⟨h0, h1, h2, h3, -, -, -⟩ := low_bounds hz
  obtain ⟨e0, e1, hor⟩ := split z
  set u := max (z 0 - z 1) 0 with hu
  set v := max (z 1 - z 0) 0 with hv
  have hu0 : 0 ≤ u := le_max_right _ _
  have hv0 : 0 ≤ v := le_max_right _ _
  have hs := hz.2
  rw [Fin.sum_univ_four] at hs
  have hcase : ∃ n n' : ℝ, changeBack z = n ∧
      (room z = 3 * low z - v ∧ max (room z) 0 = n') ∧
      ((0 ≤ room z ∧ n = 5 / 12 * v - low z / 4 ∧ n' = room z) ∨
        (room z ≤ 0 ∧ u = 0 ∧ n = low z ∧ n' = 0)) := by
    rcases le_or_gt 0 (room z) with h | h
    · refine ⟨_, _, rfl, ⟨rfl, rfl⟩, Or.inl ⟨h, ?_, max_eq_left h⟩⟩
      rw [room, ← hv] at h
      rw [changeBack, room, ← hv, min_eq_right (by linarith)]
      ring
    · refine ⟨_, _, rfl, ⟨rfl, rfl⟩, Or.inr ⟨h.le, ?_, ?_, max_eq_right h.le⟩⟩
      · rw [room, ← hv] at h
        rcases hor with h' | h'
        · exact h'
        · linarith
      · rw [room, ← hv] at h
        rw [changeBack, room, ← hv, min_eq_left (by linarith)]
        ring
  obtain ⟨n, n', hn, ⟨hr, hn'⟩, hcase⟩ := hcase
  have hneg : max (-room z) 0 = n' - room z := by
    rw [← hn']
    rcases le_total 0 (room z) with h | h <;> simp [h]
  have hlow : -low z ≤ n := by rcases hcase with ⟨-, h, -⟩ | ⟨-, -, h, -⟩ <;> linarith
  have hor' : u + n' / 4 = 0 ∨ n' - room z = 0 := by
    rcases hcase with ⟨-, -, h⟩ | ⟨-, h, -, h'⟩
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
  have hn'0 : 0 ≤ n' := hn' ▸ le_max_right _ _
  have hn'r : 0 ≤ n' - room z := hneg ▸ le_max_right _ _
  obtain ⟨a, b, c⟩ := split_add (by linarith) hn'r hor' ((2 * min (z 0) (z 1) + n) / 2)
  set y := moveBack z with hy
  have y0 : y 0 = u + n' / 4 + (2 * min (z 0) (z 1) + n) / 2 := by rw [hy, ← hn, ← hn']; rfl
  have y1 : y 1 = n' - room z + (2 * min (z 0) (z 1) + n) / 2 := by
    rw [← hneg, hy, ← hn]; rfl
  have y2 : y 2 = z 2 + n := by rw [hy, ← hn]; rfl
  have y3 : y 3 = z 3 + n := by rw [hy, ← hn]; rfl
  rw [← y0, ← y1] at a b c
  have hl : low y = low z + n := by
    rw [low, c, y2, y3, show 2 * ((2 * min (z 0) (z 1) + n) / 2) = 2 * min (z 0) (z 1) + n by ring,
      min_add_add_right, min_add_add_right]
    rfl
  have hlose : lose y = n' / 4 := by
    rw [lose, a, hl]
    rcases hcase with ⟨-, hn2, hn3⟩ | ⟨-, hu', -, hn3⟩
    · rcases hor with h | h
      · rw [h, zero_add, min_eq_left]
        linarith
      · rw [min_eq_right] <;> linarith
    · rw [hu', zero_add, min_eq_left]
      linarith
  have hch : change y = -n := by
    rw [change, hl, hlose]
    rcases hcase with ⟨-, hn2, hn3⟩ | ⟨-, -, hn2, hn3⟩ <;> linarith
  refine ⟨⟨fun i => ?_, ?_⟩, ?_⟩
  · fin_cases i <;> simp [y0, y1, y2, y3] <;> linarith
  · rw [Fin.sum_univ_four, y0, y1, y2, y3]
    rcases hcase with ⟨-, hn2, hn3⟩ | ⟨-, -, hn2, hn3⟩ <;> linarith
  funext i
  fin_cases i
  · show max (y 0 - y 1) 0 - lose y + (2 * min (y 0) (y 1) + change y) / 2 = z 0
    rw [a, c, hlose, hch]
    linarith
  · show max (y 1 - y 0) 0 + 3 / 2 * (low y - lose y) + (2 * min (y 0) (y 1) + change y) / 2 = z 1
    rw [b, c, hlose, hch, hl]
    rcases hcase with ⟨-, hn2, hn3⟩ | ⟨-, -, hn2, hn3⟩ <;> linarith
  · show y 2 + change y = z 2
    rw [hch, y2]
    ring
  · show y 3 + change y = z 3
    rw [hch, y3]
    ring

/-- The shift is continuous. -/
theorem continuous_move : Continuous move := by
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp only [move, change, lose, low] <;> fun_prop

/-- A point with a vanishing coordinate is fixed. -/
theorem move_eq_self {z : Fin 4 → ℝ} (hz : z ∈ stdSimplex ℝ (Fin 4)) {i : Fin 4} (hi : z i = 0) :
    move z = z := by
  obtain ⟨h0, h1, h2, h3, h4, h5, -⟩ := low_bounds hz
  obtain ⟨e0, e1, -⟩ := split z
  have hlow : low z = 0 := by
    fin_cases i <;> simp at hi <;>
      linarith [min_le_left (z 0) (z 1), min_le_right (z 0) (z 1)]
  have hl : lose z = 0 := by linarith
  funext j
  fin_cases j <;> simp [move, change, hlow, hl] <;> linarith

/-- The chart coordinates of a point of the first tetrahedron. -/
theorem halfCoord_zero (y : Fin 4 → ℝ) :
    halfCoord 0 y = ![y 0 + y 1 / 2, y 1 / 2, y 2, y 3] :=
  funext fun i => by fin_cases i <;> simp [halfCoord, pivot]

/-- The chart coordinates of a point of the second tetrahedron. -/
theorem halfCoord_zero_swap (y : Fin 4 → ℝ) :
    (fun i => halfCoord 0 y ((Equiv.swap (0 : Fin 4) 1).symm i)) =
      ![y 1 / 2, y 0 + y 1 / 2, y 2, y 3] :=
  funext fun i => by fin_cases i <;> simp [halfCoord, pivot, Equiv.swap_apply_def]

/-- The least of three weights. -/
theorem min_eq_of_le {y : Fin 4 → ℝ} {i : Fin 4} (hi : i ≠ 0) (h : ∀ c ≠ 0, y i ≤ y c) :
    min (y 1) (min (y 2) (y 3)) = y i := by
  refine le_antisymm ?_ (le_min (h 1 (by decide)) (le_min (h 2 (by decide)) (h 3 (by decide))))
  fin_cases i <;> simp at hi ⊢

/-- The shift of a point of the first tetrahedron, before it crosses the face. -/
theorem move_near {y w : Fin 4 → ℝ} (hy : y ∈ stdSimplex ℝ (Fin 4)) {i : Fin 4} (hi : i ≠ 0)
    (hm : ∀ c ≠ 0, y i ≤ y c) (hle : y i ≤ y 0) (h0 : w 0 = y 0 - y i)
    (hc : ∀ c ≠ 0, w c = y c + y i / 3) :
    move (halfCoord 0 y) = halfCoord 0 w := by
  have hy0 := hy.1 0
  rw [halfCoord_zero, halfCoord_zero]
  have hlow : low ![y 0 + y 1 / 2, y 1 / 2, y 2, y 3] = y i := by
    rw [← min_eq_of_le hi hm, low]
    simp
    rw [min_eq_right (show y 1 / 2 ≤ y 0 + y 1 / 2 by linarith)]
    congr 1
    ring
  have hl : lose ![y 0 + y 1 / 2, y 1 / 2, y 2, y 3] = y i := by
    rw [lose, hlow]
    simp [hy0, hle]
  funext j
  fin_cases j <;>
    simp [move, change, hlow, hl, h0, hc 1 (by decide), hc 2 (by decide), hc 3 (by decide), hy0] <;>
    ring

/-- The shift of a point of the first tetrahedron across the face. -/
theorem move_cross {y w : Fin 4 → ℝ} (hy : y ∈ stdSimplex ℝ (Fin 4)) {i : Fin 4} (hi : i ≠ 0)
    (hm : ∀ c ≠ 0, y i ≤ y c) (hle : y 0 ≤ y i) (h0 : w 0 = 3 / 2 * (y i - y 0))
    (hc : ∀ c ≠ 0, w c = y c + y 0 / 3 - (y i - y 0) / 2) :
    move (halfCoord 0 y) = fun j => halfCoord 0 w ((Equiv.swap (0 : Fin 4) 1).symm j) := by
  have hy0 := hy.1 0
  rw [halfCoord_zero, halfCoord_zero_swap]
  have hlow : low ![y 0 + y 1 / 2, y 1 / 2, y 2, y 3] = y i := by
    rw [← min_eq_of_le hi hm, low]
    simp
    rw [min_eq_right (show y 1 / 2 ≤ y 0 + y 1 / 2 by linarith)]
    congr 1
    ring
  have hl : lose ![y 0 + y 1 / 2, y 1 / 2, y 2, y 3] = y 0 := by
    rw [lose, hlow]
    simp [hy0, hle]
  funext j
  fin_cases j <;>
    simp [move, change, hlow, hl, h0, hc 1 (by decide), hc 2 (by decide), hc 3 (by decide), hy0] <;>
    ring

/-- The shift of a point of the second tetrahedron. -/
theorem move_far {y w : Fin 4 → ℝ} (hy : y ∈ stdSimplex ℝ (Fin 4)) {i : Fin 4} (hi : i ≠ 0)
    (hm : ∀ c ≠ 0, y i ≤ y c) (h0 : w 0 = y 0 + 3 / 2 * y i)
    (hc : ∀ c ≠ 0, w c = y c - y i / 2) :
    move (fun j => halfCoord 0 y ((Equiv.swap (0 : Fin 4) 1).symm j)) =
      fun j => halfCoord 0 w ((Equiv.swap (0 : Fin 4) 1).symm j) := by
  have hy0 := hy.1 0
  have hyi := hy.1 i
  rw [halfCoord_zero_swap, halfCoord_zero_swap]
  have hlow : low ![y 1 / 2, y 0 + y 1 / 2, y 2, y 3] = y i := by
    rw [← min_eq_of_le hi hm, low]
    simp
    rw [min_eq_left (show y 1 / 2 ≤ y 0 + y 1 / 2 by linarith)]
    congr 1
    ring
  have hl : lose ![y 1 / 2, y 0 + y 1 / 2, y 2, y 3] = 0 := by
    rw [lose, hlow]
    simp [hy0, hyi]
  funext j
  fin_cases j <;>
    simp [move, change, hlow, hl, h0, hc 1 (by decide), hc 2 (by decide), hc 3 (by decide), hy0] <;>
    ring

/-- The shift as a homeomorphism of the standard chart. -/
def standard : stdSimplex ℝ (Fin 4) ≃ₜ stdSimplex ℝ (Fin 4) :=
  Continuous.homeoOfEquivCompactToT2
    (f := { toFun := fun z => ⟨move z, move_mem z.2⟩
            invFun := fun z => ⟨moveBack z, (moveBack_mem_and_move_moveBack z.2).1⟩
            left_inv := fun z => Subtype.ext (moveBack_move z.2)
            right_inv := fun z => Subtype.ext (moveBack_mem_and_move_moveBack z.2).2 })
    ((continuous_move.comp continuous_subtype_val).subtype_mk _)

end FaceShift

/-- The standard slots turned so that the first is the apex `a`. -/
def apexTurn (a : Fin 4) : Equiv.Perm (Fin 4) :=
  Equiv.addRight a

/-- The apex. -/
theorem apexTurn_zero : ∀ a, apexTurn a 0 = a := by decide

/-- The first half in turned slots. -/
theorem sideHalf_apexTurn (a : Fin 4) (y : stdSimplex ℝ (Fin 4)) :
    sideHalf a (renamePoint (apexTurn a) y) = renamePoint (apexTurn a) (sideHalf 0 y) := by
  refine Subtype.ext (funext fun c => ?_)
  obtain ⟨c, rfl⟩ := (apexTurn a).surjective c
  show halfCoord a (fun d => (y : Fin 4 → ℝ) ((apexTurn a).symm d)) (apexTurn a c) =
    halfCoord 0 (y : Fin 4 → ℝ) ((apexTurn a).symm (apexTurn a c))
  rw [Equiv.symm_apply_apply]
  fin_cases a <;> fin_cases c <;> simp [halfCoord, pivot, apexTurn] <;> rfl

/-- The exchange of the two apexes in turned slots. -/
theorem swap_pivot_apexTurn : ∀ a,
    Equiv.swap a (pivot a) * apexTurn a = apexTurn a * Equiv.swap 0 1 := by
  decide +kernel

/-- The shift of the chart at an apex. -/
def faceShift (a : Fin 4) : stdSimplex ℝ (Fin 4) ≃ₜ stdSimplex ℝ (Fin 4) :=
  Continuous.homeoOfEquivCompactToT2
    (f := { toFun := fun z => renamePoint (apexTurn a)
              (FaceShift.standard (renamePoint (apexTurn a)⁻¹ z))
            invFun := fun z => renamePoint (apexTurn a)
              (FaceShift.standard.symm (renamePoint (apexTurn a)⁻¹ z))
            left_inv := fun z => by simp [renamePoint_renamePoint]
            right_inv := fun z => by simp [renamePoint_renamePoint] })
    ((continuous_renamePoint _).comp
      (FaceShift.standard.continuous.comp (continuous_renamePoint _)))

/-- The shift in turned slots. -/
theorem faceShift_renamePoint (a : Fin 4) (z : stdSimplex ℝ (Fin 4)) :
    faceShift a (renamePoint (apexTurn a) z) = renamePoint (apexTurn a) (FaceShift.standard z) := by
  show renamePoint _ (FaceShift.standard (renamePoint _ (renamePoint _ z))) = _
  rw [renamePoint_renamePoint, inv_mul_cancel, renamePoint_one]

/-- The boundary of the chart is fixed. -/
theorem faceShift_eq_self (a : Fin 4) {z : stdSimplex ℝ (Fin 4)}
    (h : ∃ i, (z : Fin 4 → ℝ) i = 0) : faceShift a z = z := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨w, rfl⟩ : ∃ w, renamePoint (apexTurn a) w = z :=
    ⟨renamePoint (apexTurn a)⁻¹ z, by
      rw [renamePoint_renamePoint, mul_inv_cancel, renamePoint_one]⟩
  rw [faceShift_renamePoint]
  exact congrArg _ (Subtype.ext (FaceShift.move_eq_self w.2 (i := (apexTurn a).symm i) hi))

/-- A cone from the barycentre over an outer side of the first tetrahedron becomes the cone from
the centre of the face. -/
theorem faceShift_sideHalf_cone {a i : Fin 4} (hi : i ≠ a) (x : stdSimplex ℝ (Fin 4)) :
    faceShift a (sideHalf a (centreSubst i stdSimplex.barycenter x)) =
      sideHalf a (centreSubst i (facePoint a) x) := by
  set π := apexTurn a with hπ
  have hy : ∀ y : stdSimplex ℝ (Fin 4), y = renamePoint π (renamePoint π⁻¹ y) := fun y => by
    rw [renamePoint_renamePoint, mul_inv_cancel, renamePoint_one]
  rw [hy (centreSubst i stdSimplex.barycenter x), hy (centreSubst i (facePoint a) x),
    sideHalf_apexTurn,
    sideHalf_apexTurn, faceShift_renamePoint]
  refine congrArg (renamePoint π) (Subtype.ext ?_)
  have hx : ∀ c, (0 : ℝ) ≤ (x : Fin 4 → ℝ) c := x.2.1
  have hne : ∀ c, π c = a ↔ c = 0 := fun c =>
    ⟨fun h => π.injective (h.trans (apexTurn_zero a).symm), fun h => h ▸ apexTurn_zero a⟩
  have hv : ∀ (z : stdSimplex ℝ (Fin 4)) c, (renamePoint π⁻¹ z : Fin 4 → ℝ) c =
      (z : Fin 4 → ℝ) (π c) := fun _ _ => rfl
  have hi' : π.symm i ≠ 0 := fun h => hi (by rw [← (hne _).2 h, Equiv.apply_symm_apply])
  refine FaceShift.move_near (renamePoint π⁻¹ _).2 (i := π.symm i) hi' (fun c _ => ?_) ?_ ?_
    fun c hc => ?_ <;>
    simp only [hv, Equiv.apply_symm_apply, centreSubst_apply, facePoint_apply, (hne 0).2 rfl, hne,
      if_true, if_neg (Ne.symm hi),
      barycenter_four]
  · split_ifs <;> linarith [hx (π c)]
  · linarith [hx a]
  · linarith
  · rw [if_neg hc]
    split_ifs <;> linarith

/-- A point of the cone on the face that belongs to a tetrahedron at the new edge becomes a point
of a cone on an outer side of the second tetrahedron. -/
theorem faceShift_sideHalf_near {a i : Fin 4} (hi : i ≠ a) (x y : stdSimplex ℝ (Fin 4))
    (hya : (y : Fin 4 → ℝ) a = (x : Fin 4 → ℝ) i - (x : Fin 4 → ℝ) a)
    (hy : ∀ c ≠ a, (y : Fin 4 → ℝ) c =
      (if c = i then 0 else (x : Fin 4 → ℝ) c) + 2 / 3 * (x : Fin 4 → ℝ) a) :
    faceShift a (sideHalf a (centreSubst a stdSimplex.barycenter y)) =
      renamePoint (Equiv.swap a (pivot a)) (sideHalf a (centreSubst i (facePoint a) x)) := by
  set π := apexTurn a with hπ
  have hr : ∀ z : stdSimplex ℝ (Fin 4), z = renamePoint π (renamePoint π⁻¹ z) := fun z => by
    rw [renamePoint_renamePoint, mul_inv_cancel, renamePoint_one]
  rw [hr (centreSubst a stdSimplex.barycenter y), hr (centreSubst i (facePoint a) x),
    sideHalf_apexTurn,
    sideHalf_apexTurn, faceShift_renamePoint, renamePoint_renamePoint, swap_pivot_apexTurn,
    ← renamePoint_renamePoint]
  refine congrArg (renamePoint π) (Subtype.ext ?_)
  have hx : ∀ c, (0 : ℝ) ≤ (x : Fin 4 → ℝ) c := x.2.1
  have hne : ∀ c, π c = a ↔ c = 0 := fun c =>
    ⟨fun h => π.injective (h.trans (apexTurn_zero a).symm), fun h => h ▸ apexTurn_zero a⟩
  have hv : ∀ (z : stdSimplex ℝ (Fin 4)) c, (renamePoint π⁻¹ z : Fin 4 → ℝ) c =
      (z : Fin 4 → ℝ) (π c) := fun _ _ => rfl
  have hi' : π.symm i ≠ 0 := fun h => hi (by rw [← (hne _).2 h, Equiv.apply_symm_apply])
  refine FaceShift.move_cross (renamePoint π⁻¹ _).2 (i := π.symm i) hi' (fun c hc => ?_) ?_ ?_
    fun c hc => ?_ <;>
    simp only [hv, Equiv.apply_symm_apply, centreSubst_apply, facePoint_apply, (hne 0).2 rfl, hne,
      if_true, if_neg hi,
      if_neg (Ne.symm hi), hy i hi, hya,
      barycenter_four]
  · rw [if_neg hc, hy _ fun h => hc ((hne c).1 h)]
    split_ifs <;> linarith [hx (π c)]
  · linarith [hx a]
  · linarith
  · rw [if_neg hc, hy _ fun h => hc ((hne c).1 h), if_neg hc]
    split_ifs <;> linarith

/-- A point of the second tetrahedron that belongs to a tetrahedron at the new edge becomes a
point of a cone on an outer side. -/
theorem faceShift_sideFarHalf {a i : Fin 4} (hi : i ≠ a) (x y : stdSimplex ℝ (Fin 4))
    (hya : (y : Fin 4 → ℝ) a = (x : Fin 4 → ℝ) a - (x : Fin 4 → ℝ) i)
    (hy : ∀ c ≠ a, (y : Fin 4 → ℝ) c =
      (if c = i then 0 else (x : Fin 4 → ℝ) c) + 2 / 3 * (x : Fin 4 → ℝ) i) :
    faceShift a (renamePoint (Equiv.swap a (pivot a)) (sideHalf a y)) =
      renamePoint (Equiv.swap a (pivot a)) (sideHalf a (centreSubst i (facePoint a) x)) := by
  set π := apexTurn a with hπ
  have hr : ∀ z : stdSimplex ℝ (Fin 4), z = renamePoint π (renamePoint π⁻¹ z) := fun z => by
    rw [renamePoint_renamePoint, mul_inv_cancel, renamePoint_one]
  rw [hr y, hr (centreSubst i (facePoint a) x), sideHalf_apexTurn, sideHalf_apexTurn,
    renamePoint_renamePoint, renamePoint_renamePoint, swap_pivot_apexTurn,
    ← renamePoint_renamePoint,
    ← renamePoint_renamePoint, faceShift_renamePoint]
  refine congrArg (renamePoint π) (Subtype.ext ?_)
  have hx : ∀ c, (0 : ℝ) ≤ (x : Fin 4 → ℝ) c := x.2.1
  have hne : ∀ c, π c = a ↔ c = 0 := fun c =>
    ⟨fun h => π.injective (h.trans (apexTurn_zero a).symm), fun h => h ▸ apexTurn_zero a⟩
  have hv : ∀ (z : stdSimplex ℝ (Fin 4)) c, (renamePoint π⁻¹ z : Fin 4 → ℝ) c =
      (z : Fin 4 → ℝ) (π c) := fun _ _ => rfl
  have hi' : π.symm i ≠ 0 := fun h => hi (by rw [← (hne _).2 h, Equiv.apply_symm_apply])
  refine FaceShift.move_far (renamePoint π⁻¹ _).2 (i := π.symm i) hi' (fun c hc => ?_) ?_
    fun c hc => ?_ <;>
    simp only [hv, Equiv.apply_symm_apply, centreSubst_apply, facePoint_apply, (hne 0).2 rfl, hne,
      if_true, if_neg (Ne.symm hi),
      hy i hi, hya]
  · rw [hy _ fun h => hc ((hne c).1 h)]
    split_ifs <;> linarith [hx (π c)]
  · linarith
  · rw [hy _ fun h => hc ((hne c).1 h), if_neg hc]
    split_ifs <;> linarith

end SpineCalculus

end
