import Canon.Lemmas.Skein.SLnCut.SweepOutward

/-!
# The shape of a vertex before a sweep

At a standard vertex of a window the framing points up, the outgoing velocities point across the
wall, and seen from above they are ordered as their slopes in height.  This is an open condition.
Consequently, at a level just beyond the vertex the heights `h + ε y` of the crossings are, for
`|ε| < 1`, ordered as the cyclic order of the edges at the vertex.

## Main definitions

* `Skein.SLnCut.planeDet k v w`: the determinant of `v` and `w` in the coordinates `0` and `k`.
* `Skein.SLnCut.IsNearlyVertical`, `IsForward`, `IsAscending`: conditions at a vertex.
* `Skein.SLnCut.IsStandardVertices ψ U d e`: all vertices at the levels `|x| ≤ d` are standard.

## Main results

* `Skein.SLnCut.IsAscending.height_lt_iff`: the order of the heights.
* `Skein.SLnCut.IsAscending.planeDet_tilt_pos_iff`: the order seen along a tilted framing.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Skein.SLnCut

open KRel Fibred

/-- The determinant of `v` and `w` in the coordinates `0` and `k`. -/
def planeDet (k : Fin 3) (v w : Coords) : ℝ :=
  v 0 * w k - v k * w 0

/-- The planar determinant is antisymmetric. -/
theorem planeDet_comm (k : Fin 3) (v w : Coords) : planeDet k w v = -planeDet k v w := by
  simp only [planeDet]; ring

/-- A framing which is nearly vertical and points up. -/
def IsNearlyVertical (F : Coords) : Prop :=
  16 * |F 0| < F 2 ∧ 16 * |F 1| < F 2

/-- A velocity which points across the wall, in a cone. -/
def IsForward (v : Coords) : Prop :=
  |v 1| < v 0 ∧ |v 2| < 3 * v 0

/-- Seen from above, two velocities differ, and their slope in height is between `1` and `3`. -/
def IsAscending (v w : Coords) : Prop :=
  0 < (planeDet 2 v w - planeDet 1 v w) * (3 * planeDet 1 v w - planeDet 2 v w)

/-- A nearly vertical framing points up. -/
theorem IsNearlyVertical.pos {F : Coords} (h : IsNearlyVertical F) : 0 < F 2 := by
  have := h.1
  linarith [abs_nonneg (F 0)]

/-- A forward velocity crosses in the positive direction. -/
theorem IsForward.pos {v : Coords} (h : IsForward v) : 0 < v 0 :=
  (abs_nonneg _).trans_lt h.1

/-- A positive multiple of a forward velocity is forward. -/
theorem IsForward.smul {v : Coords} (h : IsForward v) {a : ℝ} (ha : 0 < a) :
    IsForward (a • v) := by
  simp only [IsForward, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos ha]
  exact ⟨mul_lt_mul_of_pos_left h.1 ha, by nlinarith [h.2]⟩

/-- Being nearly vertical is open. -/
theorem isOpen_setOf_isNearlyVertical : IsOpen {F : Coords | IsNearlyVertical F} := by
  have hc := fun i : Fin 3 => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  exact (isOpen_lt (continuous_const.mul (hc 0).abs) (hc 2)).inter
    (isOpen_lt (continuous_const.mul (hc 1).abs) (hc 2))

/-- Being forward is open. -/
theorem isOpen_setOf_isForward : IsOpen {v : Coords | IsForward v} := by
  have hc := fun i : Fin 3 => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  exact (isOpen_lt (hc 1).abs (hc 0)).inter
    (isOpen_lt (hc 2).abs (continuous_const.mul (hc 0)))

/-- Being ascending is open. -/
theorem isOpen_setOf_isAscending : IsOpen {p : Coords × Coords | IsAscending p.1 p.2} := by
  have hc := fun i : Fin 3 => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hd : ∀ k, Continuous fun p : Coords × Coords => planeDet k p.1 p.2 := fun k =>
    (((hc 0).comp continuous_fst).mul ((hc k).comp continuous_snd)).sub
      (((hc k).comp continuous_fst).mul ((hc 0).comp continuous_snd))
  exact isOpen_lt continuous_const
    (((hd 2).sub (hd 1)).mul ((continuous_const.mul (hd 1)).sub (hd 2)))

namespace IsAscending

variable {v w : Coords} (h : IsAscending v w)
include h

/-- Being ascending is symmetric. -/
theorem symm : IsAscending w v := by
  unfold IsAscending at h ⊢
  rw [planeDet_comm 1, planeDet_comm 2]
  linarith

/-- The velocities differ seen from above. -/
theorem planeDet_ne_zero : planeDet 1 v w ≠ 0 := fun h0 => by
  unfold IsAscending at h
  rw [h0] at h
  nlinarith [sq_nonneg (planeDet 2 v w)]

/-- If one velocity is to the right of the other, the height increases at a slope in `(1, 3)`. -/
theorem lt_of_pos (hd : 0 < planeDet 1 v w) :
    planeDet 1 v w < planeDet 2 v w ∧ planeDet 2 v w < 3 * planeDet 1 v w := by
  rcases mul_pos_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith

/-- The heights `h + ε y` at equal `x` are ordered as the velocities seen from above. -/
theorem height_lt_iff (hv : 0 < v 0) (hw : 0 < w 0) {ε : ℝ} (hε : |ε| < 1) :
    (v 2 + ε * v 1) / v 0 < (w 2 + ε * w 1) / w 0 ↔ 0 < planeDet 1 v w := by
  rw [abs_lt] at hε
  rw [div_lt_div_iff₀ hv hw]
  have hz : (w 2 + ε * w 1) * v 0 - (v 2 + ε * v 1) * w 0 =
      planeDet 2 v w + ε * planeDet 1 v w := by
    simp only [planeDet]; ring
  rcases h.planeDet_ne_zero.lt_or_gt with hd | hd
  · obtain ⟨h1, -⟩ := h.symm.lt_of_pos (by rw [planeDet_comm]; linarith)
    rw [planeDet_comm 1 v w, planeDet_comm 2 v w] at h1
    exact iff_of_false (by nlinarith) hd.not_gt
  · obtain ⟨h1, -⟩ := h.lt_of_pos hd
    exact iff_of_true (by nlinarith) hd

/-- Seen along a tilted framing `(a, b, 1)` the velocities are ordered as seen from above. -/
theorem planeDet_tilt_pos_iff (hv : IsForward v) (hw : IsForward w) {a b : ℝ}
    (ha : |a| ≤ 1 / 16) (hb : |b| ≤ 1 / 16) :
    0 < (v 0 - a * v 2) * (w 1 - b * w 2) - (v 1 - b * v 2) * (w 0 - a * w 2) ↔
      0 < planeDet 1 v w := by
  -- the determinant is linear in `a` and `b`, with small coefficients
  have hpos : ∀ v w : Coords, IsAscending v w → IsForward v → IsForward w →
      0 < planeDet 1 v w →
      0 < (v 0 - a * v 2) * (w 1 - b * w 2) - (v 1 - b * v 2) * (w 0 - a * w 2) := by
    intro v w h hv hw hd
    obtain ⟨h1, h2⟩ := h.lt_of_pos hd
    have hid : v 0 * ((v 0 - a * v 2) * (w 1 - b * w 2) - (v 1 - b * v 2) * (w 0 - a * w 2)) =
        (v 0 - a * v 2) * planeDet 1 v w + (a * v 1 - b * v 0) * planeDet 2 v w := by
      simp only [planeDet]; ring
    have hp := hv.pos
    have t1 : |a * v 2| ≤ 1 / 16 * (3 * v 0) := by
      rw [abs_mul]; exact mul_le_mul ha hv.2.le (abs_nonneg _) (by norm_num)
    have t2 : |a * v 1| ≤ 1 / 16 * v 0 := by
      rw [abs_mul]; exact mul_le_mul ha hv.1.le (abs_nonneg _) (by norm_num)
    have t3 : |b * v 0| ≤ 1 / 16 * v 0 := by
      rw [abs_mul, abs_of_pos hp]; exact mul_le_mul_of_nonneg_right hb hp.le
    rw [abs_le] at t1 t2 t3
    have k1 : 13 / 16 * v 0 * planeDet 1 v w ≤ (v 0 - a * v 2) * planeDet 1 v w :=
      mul_le_mul_of_nonneg_right (by linarith) hd.le
    have k2 : -(1 / 8 * v 0) * planeDet 2 v w ≤ (a * v 1 - b * v 0) * planeDet 2 v w :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have k3 : 0 < (v 0 - a * v 2) * planeDet 1 v w + (a * v 1 - b * v 0) * planeDet 2 v w := by
      nlinarith [mul_lt_mul_of_pos_left h2 hp, mul_pos hp hd]
    rw [← hid] at k3
    exact (mul_pos_iff_of_pos_left hp).1 k3
  refine ⟨fun hlt => ?_, hpos v w h hv hw⟩
  rcases h.planeDet_ne_zero.lt_or_gt with hd | hd
  · have := hpos w v h.symm hw hv (by rw [planeDet_comm]; linarith)
    linarith
  · exact hd

end IsAscending

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {nE : ℕ}

/-- The velocity at an end of an edge in the coordinates of a chart, directed into the edge. -/
def outCoord (ψ : Coords → S × ℝ)
    (e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) (y : Fin nE × Bool) :
    Coords :=
  endSign y.2 • endCoord ψ e y

/-- All vertices at the levels `|x| ≤ d` of the window are standard. -/
structure IsStandardVertices (ψ : Coords → S × ℝ) (U : Set Coords) (d : ℝ)
    (e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) : Prop where
  /-- The framings at the vertices point up. -/
  framing : ∀ y, InLevels ψ U d (endFrame e y).proj →
    IsNearlyVertical (fibreCoord ψ (endFrame e y).proj (endFrame e y).2)
  /-- The edges go across the wall. -/
  forward : ∀ y, InLevels ψ U d (endFrame e y).proj → IsForward (outCoord ψ e y)
  /-- The edges at one vertex ascend. -/
  ascending : ∀ y z, InLevels ψ U d (endFrame e y).proj →
    (endFrame e z).proj = (endFrame e y).proj → z ≠ y →
    IsAscending (outCoord ψ e y) (outCoord ψ e z)

omit [IsManifold I ∞ S] in
/-- Standard vertices stay standard in a smaller window. -/
theorem IsStandardVertices.mono {ψ : Coords → S × ℝ} {U : Set Coords} {d d' : ℝ}
    {e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    (h : IsStandardVertices ψ U d e) (hd : d' ≤ d) : IsStandardVertices ψ U d' e :=
  ⟨fun y hy => h.framing y (hy.mono hd), fun y hy => h.forward y (hy.mono hd),
    fun y z hy => h.ascending y z (hy.mono hd)⟩

variable [FiniteDimensional ℝ E] {o : Manifold.Orientation I S} {A : Set S}
  {ech : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
  {ψ : Coords → S × ℝ} {χ : Coords → ℝ} {U : Set Coords} {K : Set (S × ℝ)} {d : ℝ}
  {e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}

/-- At standard vertices `x` increases into the edges. -/
theorem IsStandardVertices.isOutward (h : IsStandardVertices ψ U d e)
    (hw : IsSweepWindow o A ech ψ χ U K) (he : ∀ j, IsFramedCurve (e j) (Icc 0 1)) :
    IsOutward ψ U d e := fun y hy => by
  have ht : endTime y.2 ∈ Icc (0 : ℝ) 1 := by cases y.2 <;> simp [endTime]
  rw [hw.derivWithin_coordX (he y.1) (uniqueDiffOn_Icc zero_lt_one) ht
    (image_subset_range _ _ hy.1)]
  exact (h.forward y hy).pos

end Skein.SLnCut
