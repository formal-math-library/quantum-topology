/-
Plane geometry of the ideal triangle near one of its sides.
-/
import Canon.Surface.IdealTriangulation
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# The ideal triangle near a side

Coordinates adapted to the side `k` of the ideal triangle: the height `x (k + 2)` above the side
and the position `x (k + 1)` along it.  They are used for the charts of the glued space
`Surface.IdealRealization side` around its edges.

## Main definitions

* `Surface.NearSide x k`: the point `x` is nearer to the side `k` than to the two other sides.
* `Surface.sideCoord k`, `Surface.sidePoint k`: the affine coordinates adapted to the side `k`
  and their inverse.
* `Surface.edgeRegion`: the open quadrilateral formed by the coordinates of the points near a side
  and their mirror images.
* `Surface.edgeFlip`: the half-turn of the plane exchanging the two sides of an edge.
-/

namespace Surface

/-- The barycentric coordinates of a point of the ideal triangle add up to one, in the cyclic
form `x k + x (k + 1) + x (k + 2) = 1`. -/
theorem idealTriangle_sum {x : Fin 3 → ℝ} (hx : x ∈ idealTriangle) (k : Fin 3) :
    x k + x (k + 1) + x (k + 2) = 1 := by
  have h := hx.1.2
  rw [Fin.sum_univ_three] at h
  fin_cases k <;> simp <;> linarith

/-- The barycentric coordinates of a point of the ideal triangle are non-negative. -/
theorem idealTriangle_nonneg {x : Fin 3 → ℝ} (hx : x ∈ idealTriangle) (i : Fin 3) : 0 ≤ x i :=
  hx.1.1 i

/-- The barycentric coordinates of a point of the ideal triangle are less than one. -/
theorem idealTriangle_lt_one {x : Fin 3 → ℝ} (hx : x ∈ idealTriangle) (i : Fin 3) : x i < 1 := by
  refine lt_of_le_of_ne ?_ (hx.2 i)
  have h := hx.1.2
  have h0 := hx.1.1
  rw [Fin.sum_univ_three] at h
  fin_cases i <;> simp <;> linarith [h0 0, h0 1, h0 2]

/-- A point of the side `k` of the ideal triangle has positive coordinates at the two ends of
that side. -/
theorem idealTriangle_pos_of_side {x : Fin 3 → ℝ} (hx : x ∈ idealTriangle) {k : Fin 3}
    (h : x (k + 2) = 0) : 0 < x k ∧ 0 < x (k + 1) := by
  have hs := idealTriangle_sum hx k
  have h1 := idealTriangle_lt_one hx k
  have h2 := idealTriangle_lt_one hx (k + 1)
  constructor <;> linarith

/-- The point `x` is nearer to the side `k` of the triangle than to the two other sides: its
coordinate at the vertex opposite to the side `k` is smaller than the two others. -/
def NearSide (x : Fin 3 → ℝ) (k : Fin 3) : Prop :=
  x (k + 2) < x k ∧ x (k + 2) < x (k + 1)

/-- A point is near at most one side. -/
theorem NearSide.unique {x : Fin 3 → ℝ} {j k : Fin 3} (hj : NearSide x j) (hk : NearSide x k) :
    j = k := by
  obtain ⟨a, b⟩ := hj
  obtain ⟨c, d⟩ := hk
  fin_cases j <;> fin_cases k <;> simp at a b c d ⊢ <;> linarith

/-- A point of the side `k` of the ideal triangle is near that side. -/
theorem nearSide_of_side {x : Fin 3 → ℝ} (hx : x ∈ idealTriangle) {k : Fin 3}
    (h : x (k + 2) = 0) : NearSide x k := by
  obtain ⟨a, b⟩ := idealTriangle_pos_of_side hx h
  exact ⟨by linarith, by linarith⟩

/-- A point of the ideal triangle lies on at most one side. -/
theorem side_unique {x : Fin 3 → ℝ} (hx : x ∈ idealTriangle) {j k : Fin 3}
    (hj : x (j + 2) = 0) (hk : x (k + 2) = 0) : j = k :=
  (nearSide_of_side hx hj).unique (nearSide_of_side hx hk)

/-- A point of the ideal triangle with a vanishing coordinate lies on a side. -/
theorem exists_side_of_eq_zero {x : Fin 3 → ℝ} {i : Fin 3} (h : x i = 0) :
    ∃ k : Fin 3, x (k + 2) = 0 :=
  ⟨i + 1, by
    have : i + 1 + 2 = i := by fin_cases i <;> rfl
    rw [this, h]⟩

/-- The coordinates adapted to the side `k`: the height above the side, then minus the position
along the side measured from the vertex `k`. -/
noncomputable def sideCoord (k : Fin 3) (x : Fin 3 → ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[x (k + 2), -x (k + 1)]

/-- The point of the plane of barycentric coordinates with given coordinates adapted to the
side `k`; the inverse of `Surface.sideCoord k` on that plane. -/
def sidePoint (k : Fin 3) (v : EuclideanSpace ℝ (Fin 2)) : Fin 3 → ℝ :=
  fun i => if i = k + 2 then v 0 else if i = k + 1 then -v 1 else 1 - v 0 + v 1

@[simp] theorem sideCoord_zero (k : Fin 3) (x : Fin 3 → ℝ) : sideCoord k x 0 = x (k + 2) := by
  simp [sideCoord]

@[simp] theorem sideCoord_one (k : Fin 3) (x : Fin 3 → ℝ) : sideCoord k x 1 = -x (k + 1) := by
  simp [sideCoord]

@[simp] theorem sidePoint_add_two (k : Fin 3) (v : EuclideanSpace ℝ (Fin 2)) :
    sidePoint k v (k + 2) = v 0 := by
  simp [sidePoint]

@[simp] theorem sidePoint_add_one (k : Fin 3) (v : EuclideanSpace ℝ (Fin 2)) :
    sidePoint k v (k + 1) = -v 1 := by
  have : k + 1 ≠ k + 2 := by fin_cases k <;> decide
  simp [sidePoint, this]

@[simp] theorem sidePoint_self (k : Fin 3) (v : EuclideanSpace ℝ (Fin 2)) :
    sidePoint k v k = 1 - v 0 + v 1 := by
  have h1 : k ≠ k + 2 := by fin_cases k <;> decide
  have h2 : k ≠ k + 1 := by fin_cases k <;> decide
  simp [sidePoint, h1, h2]

/-- `Surface.sideCoord k` is a left inverse of `Surface.sidePoint k`. -/
@[simp] theorem sideCoord_sidePoint (k : Fin 3) (v : EuclideanSpace ℝ (Fin 2)) :
    sideCoord k (sidePoint k v) = v := by
  ext i
  fin_cases i <;> simp

/-- `Surface.sidePoint k` is a left inverse of `Surface.sideCoord k` on the points whose
coordinates add up to one. -/
theorem sidePoint_sideCoord (k : Fin 3) {x : Fin 3 → ℝ}
    (hx : x k + x (k + 1) + x (k + 2) = 1) : sidePoint k (sideCoord k x) = x := by
  funext i
  have h : i = k ∨ i = k + 1 ∨ i = k + 2 := by
    fin_cases i <;> fin_cases k <;> simp
  rcases h with rfl | rfl | rfl
  · rw [sidePoint_self]; simp; linarith
  · rw [sidePoint_add_one]; simp
  · rw [sidePoint_add_two]; simp

/-- The open quadrilateral of the plane made of the adapted coordinates of the points near a
side, together with their images under `Surface.edgeFlip`. -/
def edgeRegion : Set (EuclideanSpace ℝ (Fin 2)) :=
  {v | v 0 < -v 1 ∧ 2 * v 0 < 1 + v 1 ∧ -v 0 < 1 + v 1 ∧ -(2 * v 0) < -v 1}

/-- The region `Surface.edgeRegion` is open. -/
theorem isOpen_edgeRegion : IsOpen edgeRegion := by
  have h0 : Continuous fun v : EuclideanSpace ℝ (Fin 2) => v 0 := by fun_prop
  have h1 : Continuous fun v : EuclideanSpace ℝ (Fin 2) => v 1 := by fun_prop
  refine (isOpen_lt h0 h1.neg).inter ((isOpen_lt (continuous_const.mul h0)
    (continuous_const.add h1)).inter ((isOpen_lt h0.neg (continuous_const.add h1)).inter
    (isOpen_lt (continuous_const.mul h0).neg h1.neg)))

/-- The adapted coordinates of a point of the ideal triangle near the side `k` lie in the half
of `Surface.edgeRegion` of non-negative height. -/
theorem sideCoord_mem_edgeRegion {x : Fin 3 → ℝ} (hx : x ∈ idealTriangle) {k : Fin 3}
    (h : NearSide x k) : sideCoord k x ∈ edgeRegion ∧ 0 ≤ sideCoord k x 0 := by
  have hs := idealTriangle_sum hx k
  have h0 := idealTriangle_nonneg hx (k + 2)
  obtain ⟨a, b⟩ := h
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩ <;> simp <;> linarith

/-- A point of `Surface.edgeRegion` of non-negative height is the image of a point of the ideal
triangle near the side `k`. -/
theorem sidePoint_mem_idealTriangle {v : EuclideanSpace ℝ (Fin 2)} (hv : v ∈ edgeRegion)
    (h0 : 0 ≤ v 0) (k : Fin 3) : sidePoint k v ∈ idealTriangle ∧ NearSide (sidePoint k v) k := by
  obtain ⟨a, b, c, d⟩ := hv
  have key : ∀ i : Fin 3, i = k ∨ i = k + 1 ∨ i = k + 2 := by
    intro i; fin_cases i <;> fin_cases k <;> simp
  refine ⟨⟨⟨fun i => ?_, ?_⟩, fun i => ?_⟩, ?_, ?_⟩
  · rcases key i with rfl | rfl | rfl
    · rw [sidePoint_self]; linarith
    · rw [sidePoint_add_one]; linarith
    · rw [sidePoint_add_two]; exact h0
  · have : ∑ i, sidePoint k v i
        = sidePoint k v k + sidePoint k v (k + 1) + sidePoint k v (k + 2) := by
      rw [Fin.sum_univ_three]
      fin_cases k <;> simp <;> ring
    rw [this, sidePoint_self, sidePoint_add_one, sidePoint_add_two]; ring
  · rcases key i with rfl | rfl | rfl
    · rw [sidePoint_self]; intro h; linarith
    · rw [sidePoint_add_one]; intro h; linarith
    · rw [sidePoint_add_two]; intro h; linarith
  · rw [sidePoint_add_two, sidePoint_self]; linarith
  · rw [sidePoint_add_two, sidePoint_add_one]; linarith

/-- The half-turn of the plane about the middle of the side: it exchanges the adapted coordinates
seen from the two faces along an edge. -/
noncomputable def edgeFlip (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[-v 0, -v 1 - 1]

@[simp] theorem edgeFlip_zero (v : EuclideanSpace ℝ (Fin 2)) : edgeFlip v 0 = -v 0 := by
  simp [edgeFlip]

@[simp] theorem edgeFlip_one (v : EuclideanSpace ℝ (Fin 2)) : edgeFlip v 1 = -v 1 - 1 := by
  simp [edgeFlip]

/-- The half-turn `Surface.edgeFlip` is an involution. -/
@[simp] theorem edgeFlip_edgeFlip (v : EuclideanSpace ℝ (Fin 2)) : edgeFlip (edgeFlip v) = v := by
  ext i
  fin_cases i <;> simp

/-- The half-turn `Surface.edgeFlip` preserves `Surface.edgeRegion`. -/
theorem edgeFlip_mem_edgeRegion {v : EuclideanSpace ℝ (Fin 2)} (hv : v ∈ edgeRegion) :
    edgeFlip v ∈ edgeRegion := by
  obtain ⟨a, b, c, d⟩ := hv
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> linarith

/-- The half-turn `Surface.edgeFlip` is continuous. -/
theorem continuous_edgeFlip : Continuous edgeFlip := by
  unfold edgeFlip
  fun_prop

/-- The adapted coordinates depend continuously on the point. -/
theorem continuous_sideCoord (k : Fin 3) : Continuous (sideCoord k) := by
  unfold sideCoord
  fun_prop

/-- The point with given adapted coordinates depends continuously on them. -/
theorem continuous_sidePoint (k : Fin 3) : Continuous (sidePoint k) := by
  refine continuous_pi fun i => ?_
  unfold sidePoint
  split_ifs <;> fun_prop

/-- Two glued points of two sides have adapted coordinates exchanged by the half-turn. -/
theorem sideCoord_eq_edgeFlip {x y : Fin 3 → ℝ} (hx : x ∈ idealTriangle) {k l : Fin 3}
    (hk : x (k + 2) = 0) (hl : y (l + 2) = 0) (h2 : y (l + 1) = x k) :
    sideCoord k x = edgeFlip (sideCoord l y) := by
  have hs := idealTriangle_sum hx k
  ext i
  fin_cases i
  · simp [hk, hl]
  · simp [h2]; linarith

/-- The affine parametrisation of the plane of barycentric coordinates by the Euclidean plane:
the point `p = (s, t)` goes to the point with barycentric coordinates `(1 - s - t, s, t)`.  The
vertices `0, 1, 2` of the triangle are the images of `(0, 0)`, `(1, 0)`, `(0, 1)`. -/
def planeToTriangle (p : EuclideanSpace ℝ (Fin 2)) : Fin 3 → ℝ :=
  ![1 - p 0 - p 1, p 0, p 1]

end Surface
