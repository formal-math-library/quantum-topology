/-
Points and curves of the pentagon in the closed disc.
-/
import Canon.MarkedSurface.TaggedArc.Witnesses.Square
import Mathlib.Tactic

/-!
# The geometry of the pentagon

The unit square with its four corners and the middle `m = (1/2, 0)` of its bottom side is a
pentagon, carried to the closed disc by the homeomorphism of `Surface.MarkedSquare`; the two
chords join `m` to `(1, 1)` and to `(0, 1)`.
-/

open Set Metric Manifold Module Surface
open scoped Manifold Topology ContDiff

noncomputable section

namespace MarkedSurface.PentagonModel

open Surface.MarkedSquare (toDisc squareHomeomorph)
open Surface.IdealTriangulation (squareCorners)

/-- The closed unit square. -/
abbrev Sq : Type := unitInterval × unitInterval

/-- The middle of the bottom side of the square. -/
def middle : Sq := (⟨1 / 2, by norm_num, by norm_num⟩, 0)

/-- The five vertices of the pentagon in the square. -/
def vertices : Set Sq := squareCorners ∪ {middle}

/-- The coordinates of the five vertices. -/
theorem mem_vertices_iff (q : Sq) : q ∈ vertices ↔
    (((q.1 : ℝ) = 0 ∨ (q.1 : ℝ) = 1) ∧ ((q.2 : ℝ) = 0 ∨ (q.2 : ℝ) = 1)) ∨
      ((q.1 : ℝ) = 1 / 2 ∧ (q.2 : ℝ) = 0) := by
  refine or_congr Iff.rfl ⟨fun h => ?_, fun h => Prod.ext (Subtype.ext h.1) (Subtype.ext h.2)⟩
  rw [mem_singleton_iff.1 h]
  exact ⟨rfl, rfl⟩

open Classical in
/-- The five marked points of the disc. -/
def marked : Finset (ClosedBall 2) := insert (toDisc middle) SquareModel.marked

/-- A point of the square goes to a marked point exactly when it is a vertex of the pentagon. -/
theorem toDisc_mem_marked_iff (q : Sq) : toDisc q ∈ marked ↔ q ∈ vertices := by
  classical
  have h1 : toDisc q = toDisc middle ↔ q = middle := squareHomeomorph.injective.eq_iff
  have h2 : toDisc q ∈ SquareModel.marked ↔ q ∈ squareCorners := by
    rw [← Finset.mem_coe, SquareModel.coe_marked]
    exact Surface.MarkedSquare.toDisc_mem_marks_iff q
  rw [marked, Finset.mem_insert, h1, h2, vertices, mem_union, mem_singleton_iff]
  exact or_comm

/-- The slope sign of the arc `i`: the segment from `m` to `(1, 1)` or to `(0, 1)`. -/
def slope (i : Fin 2) : ℝ := ![1, -1] i

/-- The slope sign is `1` or `-1`. -/
theorem slope_cases (i : Fin 2) : slope i = 1 ∨ slope i = -1 := by
  fin_cases i <;> simp [slope]

/-- The segment of the arc `i`, parametrised by its height. -/
def segmentPath (i : Fin 2) (t : unitInterval) : Sq :=
  (⟨1 / 2 + slope i * t / 2, by
    obtain ⟨h0, h1⟩ := t.2
    rcases slope_cases i with h | h <;> rw [h] <;> constructor <;> linarith⟩, t)

/-- A point is on the segment of the arc `i` when it satisfies its equation. -/
theorem mem_range_segmentPath (i : Fin 2) (q : Sq) :
    q ∈ range (segmentPath i) ↔ (q.1 : ℝ) = 1 / 2 + slope i * (q.2 : ℝ) / 2 :=
  ⟨by rintro ⟨t, rfl⟩; rfl, fun h => ⟨q.2, Prod.ext (Subtype.ext h.symm) rfl⟩⟩

/-- The parametrised segment is continuous. -/
theorem continuous_segmentPath (i : Fin 2) : Continuous (segmentPath i) := by
  refine Continuous.prodMk (Continuous.subtype_mk ?_ _) continuous_id
  fun_prop

/-- The arc `i` in the disc. -/
def chord (i : Fin 2) : Set (ClosedBall 2) := range fun t => toDisc (segmentPath i t)

end MarkedSurface.PentagonModel
