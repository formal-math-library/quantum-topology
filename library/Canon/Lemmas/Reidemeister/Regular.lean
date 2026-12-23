/-
Polygonal configurations in space in regular position with respect to the vertical projection,
and the crossing pattern of their shadow.
-/
import Canon.Lemmas.Reidemeister.Polygon
import Canon.Lemmas.Reidemeister.Pattern
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Regular position of polygons in space

A configuration `v : ι → EuclideanSpace ℝ (Fin 3)` with successor map `next` is projected to the
plane of the first two coordinates; the third coordinate is the height.

* `Reidemeister.hdet`: the determinant of the horizontal parts of two vectors.
* `Reidemeister.ShadowEq`: two points of space lie on one vertical line.
* `Reidemeister.edgeVec`: the vector along an edge.
* `Reidemeister.crossParam`: the parameter on an edge of the point where its shadow meets the
  line through the shadow of another edge.
* `Reidemeister.Cross`: the shadows of two edges cross at interior points.
* `Reidemeister.IsOver`, `Reidemeister.IsLeft`: the upper edge at a crossing and the side from
  which an edge is crossed.
* `Reidemeister.Regular`: regular position.
* `Reidemeister.pattern`: the crossing pattern of a configuration.
-/

open Set

namespace Reidemeister

variable {ι : Type*}

/-- The determinant of the horizontal parts of two vectors of space. -/
def hdet (x y : EuclideanSpace ℝ (Fin 3)) : ℝ := x 0 * y 1 - x 1 * y 0

/-- Two points of space lie on the same vertical line. -/
def ShadowEq (x y : EuclideanSpace ℝ (Fin 3)) : Prop := x 0 = y 0 ∧ x 1 = y 1

/-- The vector from the starting vertex of an edge to its end vertex. -/
def edgeVec (next : ι → ι) (v : ι → EuclideanSpace ℝ (Fin 3)) (a : ι) :
    EuclideanSpace ℝ (Fin 3) :=
  v (next a) - v a

/-- The parameter on the edge `a` of the point whose shadow lies on the line through the shadow
of the edge `b`, when the two shadows are not parallel. -/
noncomputable def crossParam (next : ι → ι) (v : ι → EuclideanSpace ℝ (Fin 3)) (a b : ι) : ℝ :=
  hdet (v b - v a) (edgeVec next v b) / hdet (edgeVec next v a) (edgeVec next v b)

/-- The shadows of the edges `a` and `b` cross: they are not parallel and meet at a point
interior to both. -/
def Cross (next : ι → ι) (v : ι → EuclideanSpace ℝ (Fin 3)) (a b : ι) : Prop :=
  hdet (edgeVec next v a) (edgeVec next v b) ≠ 0 ∧
    crossParam next v a b ∈ Ioo (0 : ℝ) 1 ∧ crossParam next v b a ∈ Ioo (0 : ℝ) 1

/-- At the point where the shadows of the edges `a` and `b` meet, the edge `a` is higher than the
edge `b`. -/
def IsOver (next : ι → ι) (v : ι → EuclideanSpace ℝ (Fin 3)) (a b : ι) : Prop :=
  (edgePoint next v b (crossParam next v b a)) 2 < (edgePoint next v a (crossParam next v a b)) 2

/-- The shadow of the edge `b` points to the left of the shadow of the edge `a`, so that `b`
crosses `a` from right to left. -/
def IsLeft (next : ι → ι) (v : ι → EuclideanSpace ℝ (Fin 3)) (a b : ι) : Prop :=
  0 < hdet (edgeVec next v a) (edgeVec next v b)

/-- Regular position with respect to the vertical projection: two points of the polygons with the
same shadow are either the same point or interior points of two edges whose shadows are not
parallel, and no three points have the same shadow.  In particular no edge is vertical, no shadow
of a vertex lies on the shadow of another edge, and consecutive edges do not fold back in the
shadow. -/
structure Regular (next : ι → ι) (v : ι → EuclideanSpace ℝ (Fin 3)) : Prop where
  pair : ∀ a b : ι, ∀ s ∈ Ico (0 : ℝ) 1, ∀ t ∈ Ico (0 : ℝ) 1,
    ShadowEq (edgePoint next v a s) (edgePoint next v b t) →
      (a = b ∧ s = t) ∨ (0 < s ∧ 0 < t ∧ hdet (edgeVec next v a) (edgeVec next v b) ≠ 0)
  triple : ∀ a b c : ι, ∀ s ∈ Ico (0 : ℝ) 1, ∀ t ∈ Ico (0 : ℝ) 1, ∀ u ∈ Ico (0 : ℝ) 1,
    ShadowEq (edgePoint next v a s) (edgePoint next v b t) →
    ShadowEq (edgePoint next v a s) (edgePoint next v c u) → a = b ∨ a = c ∨ b = c

/-- The crossing pattern of a configuration: the crossing pairs of edges, the order of the
crossings along each edge by their parameters, the upper edges and the sides of crossing. -/
noncomputable def pattern (next : ι → ι) (v : ι → EuclideanSpace ℝ (Fin 3)) : Pattern ι where
  cross := Cross next v
  before a b c := crossParam next v a b < crossParam next v a c
  over := IsOver next v
  left := IsLeft next v

theorem hdet_swap (x y : EuclideanSpace ℝ (Fin 3)) : hdet y x = -hdet x y := by
  simp only [hdet]
  ring

theorem hdet_self (x : EuclideanSpace ℝ (Fin 3)) : hdet x x = 0 := by
  simp only [hdet]
  ring

theorem hdet_add_left (x y z : EuclideanSpace ℝ (Fin 3)) :
    hdet (x + y) z = hdet x z + hdet y z := by
  simp only [hdet, PiLp.add_apply]
  ring

theorem hdet_sub_left (x y z : EuclideanSpace ℝ (Fin 3)) :
    hdet (x - y) z = hdet x z - hdet y z := by
  simp only [hdet, PiLp.sub_apply]
  ring

theorem hdet_smul_left (c : ℝ) (x y : EuclideanSpace ℝ (Fin 3)) :
    hdet (c • x) y = c * hdet x y := by
  simp only [hdet, PiLp.smul_apply, smul_eq_mul]
  ring

theorem shadowEq_comm {x y : EuclideanSpace ℝ (Fin 3)} : ShadowEq x y ↔ ShadowEq y x :=
  ⟨fun h => ⟨h.1.symm, h.2.symm⟩, fun h => ⟨h.1.symm, h.2.symm⟩⟩

theorem ShadowEq.trans {x y z : EuclideanSpace ℝ (Fin 3)} (h : ShadowEq x y)
    (h' : ShadowEq y z) : ShadowEq x z :=
  ⟨h.1.trans h'.1, h.2.trans h'.2⟩

/-- Two points have the same shadow exactly when their difference has horizontal determinant
zero with every vector. -/
theorem shadowEq_iff_hdet {x y : EuclideanSpace ℝ (Fin 3)} :
    ShadowEq x y ↔ ∀ z, hdet (y - x) z = 0 := by
  constructor
  · rintro ⟨h0, h1⟩ z
    simp only [hdet, PiLp.sub_apply, h0, h1]
    ring
  · intro h
    have e0 := h (EuclideanSpace.single 0 1)
    have e1 := h (EuclideanSpace.single 1 1)
    simp [hdet] at e0 e1
    exact ⟨by linarith, by linarith⟩

theorem edgePoint_eq_add_edgeVec (next : ι → ι) (v : ι → EuclideanSpace ℝ (Fin 3)) (a : ι)
    (s : ℝ) : edgePoint next v a s = v a + s • edgeVec next v a :=
  edgePoint_eq_add next v a s

/-- If two edge points have the same shadow and the shadows of the edges are not parallel, then
the parameter of the first point is the crossing parameter. -/
theorem eq_crossParam_of_shadowEq {next : ι → ι} {v : ι → EuclideanSpace ℝ (Fin 3)} {a b : ι}
    {s t : ℝ} (h : ShadowEq (edgePoint next v a s) (edgePoint next v b t))
    (hd : hdet (edgeVec next v a) (edgeVec next v b) ≠ 0) : s = crossParam next v a b := by
  have key := shadowEq_iff_hdet.1 h (edgeVec next v b)
  rw [edgePoint_eq_add_edgeVec, edgePoint_eq_add_edgeVec] at key
  have e : v b + t • edgeVec next v b - (v a + s • edgeVec next v a) =
      (v b - v a) + t • edgeVec next v b - s • edgeVec next v a := by abel
  rw [e, hdet_sub_left, hdet_add_left, hdet_smul_left, hdet_smul_left, hdet_self] at key
  rw [crossParam, eq_div_iff hd]
  linarith

/-- At the crossing parameters the two edge points have the same shadow. -/
theorem shadowEq_crossParam {next : ι → ι} {v : ι → EuclideanSpace ℝ (Fin 3)} {a b : ι}
    (hd : hdet (edgeVec next v a) (edgeVec next v b) ≠ 0) :
    ShadowEq (edgePoint next v a (crossParam next v a b))
      (edgePoint next v b (crossParam next v b a)) := by
  have hd' : hdet (edgeVec next v b) (edgeVec next v a) ≠ 0 := by
    rw [hdet_swap]
    exact neg_ne_zero.2 hd
  have hs : crossParam next v a b * hdet (edgeVec next v a) (edgeVec next v b) =
      hdet (v b - v a) (edgeVec next v b) := by
    rw [crossParam, div_mul_cancel₀ _ hd]
  have ht : crossParam next v b a * hdet (edgeVec next v b) (edgeVec next v a) =
      hdet (v a - v b) (edgeVec next v a) := by
    rw [crossParam, div_mul_cancel₀ _ hd']
  simp only [hdet, PiLp.sub_apply] at hs ht hd
  simp only [ShadowEq, edgePoint_eq_add_edgeVec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  set p := crossParam next v a b
  set q := crossParam next v b a
  set D := edgeVec next v a 0 * edgeVec next v b 1 - edgeVec next v a 1 * edgeVec next v b 0
  constructor
  · have : D * (v a 0 + p * edgeVec next v a 0 - (v b 0 + q * edgeVec next v b 0)) = 0 := by
      linear_combination (edgeVec next v a 0) * hs + (edgeVec next v b 0) * ht
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hd
    · linarith
  · have : D * (v a 1 + p * edgeVec next v a 1 - (v b 1 + q * edgeVec next v b 1)) = 0 := by
      linear_combination (edgeVec next v a 1) * hs + (edgeVec next v b 1) * ht
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hd
    · linarith

theorem Cross.symm {next : ι → ι} {v : ι → EuclideanSpace ℝ (Fin 3)} {a b : ι}
    (h : Cross next v a b) : Cross next v b a := by
  refine ⟨?_, h.2.2, h.2.1⟩
  rw [hdet_swap]
  exact neg_ne_zero.2 h.1

end Reidemeister
