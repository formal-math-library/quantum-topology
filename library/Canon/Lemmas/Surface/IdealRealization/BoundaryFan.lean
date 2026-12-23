/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Surface.IdealRealization.BoundaryCuspChart
import Canon.Lemmas.Surface.IdealRealization.SmoothTriangulation
import Canon.Lemmas.Surface.IdealTriangulation.SmoothInverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The fan of corners at a cusp on the boundary, and the circles around the cusp

Let `side : F → Fin 3 → E` label the sides of finitely many ideal triangles, no label being used
three times.  At a cusp on the boundary of the glued space `Surface.IdealRealization side` the
corners of the triangles form a fan: they follow each other around the cusp from a boundary
side that leaves the cusp to a boundary side that arrives at it.  In the chart around the cusps
(`Surface.IdealRealization.bCuspMapC`) the fan is a half-disc, the corner at the position `j`
of the `n` corners being the sector of the angles from `π j / n - π / 2` to
`π (j + 1) / n - π / 2`.  So the half-circle of radius `ρ` around the centre of the cusp is cut
by the edges into `n` arcs, one in every corner: the arc of the circle of radius `ρ` around the
vertex of the corner, which joins the two sides of the triangle at this vertex.

## Main definitions

* `Surface.fanPoint ρ i s`: the point of the triangle at the distance `ρ` from the vertex `i`, at
  the angle `π s / 3`.
* `Surface.IdealRealization.IsBoundaryFan hs c₀ n a k`: the corners `(a j, k j)`, `j < n`, are
  the corners at the cusp of `c₀` on the boundary, in their order around the cusp.
* `Surface.IdealRealization.fanArc side f ρ i`: the arc of the circle of radius `ρ` around the
  vertex `i` of the triangle `f`, as a curve of the glued space.

## Main statements

* `Surface.IdealRealization.exists_isBoundaryFan`: the fan of a cusp on the boundary.
* `Surface.IdealRealization.IsBoundaryFan.bCuspMapC_mk_fanPoint`: the arcs of the circles
  around the vertices of the fan, in the chart around the cusps.
* `Surface.IdealRealization.contMDiffOn_fanArc`: the arc of a circle around a vertex is smooth.
-/

open scoped ContDiff Manifold
open Complex Function Topology Set

noncomputable section

namespace Surface

/-- The point of the plane of the triangle at the distance `ρ` from the vertex `i`, in the
direction which makes the angle `π s / 3` with the side from the vertex `i` to the vertex
`i + 1`: for `s` from `0` to `1` these points run through the arc of the circle of radius `ρ`
around the vertex `i` in the corner at this vertex, from the side `i` to the side `i + 2`. -/
def fanPoint (ρ : ℝ) (i : Fin 3) (s : ℝ) : Fin 3 → ℝ :=
  cornerPoint i ((ρ : ℂ) * exp ((Real.pi / 3 * s : ℝ) * I))

theorem cornerCoord_fanPoint (ρ : ℝ) (i : Fin 3) (s : ℝ) :
    cornerCoord i (fanPoint ρ i s) = (ρ : ℂ) * exp ((Real.pi / 3 * s : ℝ) * I) :=
  cornerCoord_cornerPoint i _

theorem norm_cornerCoord_fanPoint {ρ : ℝ} (hρ : 0 ≤ ρ) (i : Fin 3) (s : ℝ) :
    ‖cornerCoord i (fanPoint ρ i s)‖ = ρ := by
  rw [cornerCoord_fanPoint, norm_mul, norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg hρ]

theorem arg_cornerCoord_fanPoint {ρ : ℝ} (hρ : 0 < ρ) (i : Fin 3) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : arg (cornerCoord i (fanPoint ρ i s)) = Real.pi / 3 * s := by
  have hpi := Real.pi_pos
  rw [cornerCoord_fanPoint, Complex.arg_real_mul _ hρ, Complex.arg_exp_mul_I,
    toIocMod_eq_self]
  constructor
  · nlinarith [hs.1]
  · nlinarith [hs.2]

theorem fanPoint_add_one (ρ : ℝ) (i : Fin 3) (s : ℝ) :
    fanPoint ρ i s (i + 1) =
      ρ * (Real.cos (Real.pi / 3 * s) - Real.sin (Real.pi / 3 * s) / √3) := by
  rw [fanPoint, cornerPoint_add_one, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  ring

theorem fanPoint_add_two (ρ : ℝ) (i : Fin 3) (s : ℝ) :
    fanPoint ρ i s (i + 2) = 2 * ρ * Real.sin (Real.pi / 3 * s) / √3 := by
  rw [fanPoint, cornerPoint_add_two, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  ring

theorem fanPoint_self (ρ : ℝ) (i : Fin 3) (s : ℝ) :
    fanPoint ρ i s i =
      1 - ρ * (Real.cos (Real.pi / 3 * s) + Real.sin (Real.pi / 3 * s) / √3) := by
  rw [fanPoint, cornerPoint_self, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  ring

/-- The arc of the circle around a vertex lies in the ideal triangle. -/
theorem fanPoint_mem_idealTriangle {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1 / 4) (i : Fin 3) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : fanPoint ρ i s ∈ idealTriangle := by
  have hpi := Real.pi_pos
  have hne : (ρ : ℂ) * exp ((Real.pi / 3 * s : ℝ) * I) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.2 hρ.ne') (Complex.exp_ne_zero _)
  have harg := arg_cornerCoord_fanPoint hρ i hs
  rw [cornerCoord_fanPoint] at harg
  refine cornerPoint_mem_idealTriangle i hne ?_ ?_ ?_
  · rw [harg]
    nlinarith [hs.1]
  · rw [harg]
    nlinarith [hs.2]
  · have := norm_cornerCoord_fanPoint hρ.le i s
    rw [cornerCoord_fanPoint] at this
    rw [this]
    exact hρ'

theorem fanPoint_zero_add_two (ρ : ℝ) (i : Fin 3) : fanPoint ρ i 0 (i + 2) = 0 := by
  rw [fanPoint_add_two]
  simp

theorem fanPoint_one_add_one (ρ : ℝ) (i : Fin 3) : fanPoint ρ i 1 (i + 1) = 0 := by
  have h3 := sqrt_three_pos
  rw [fanPoint_add_one, mul_one, Real.cos_pi_div_three, Real.sin_pi_div_three]
  field_simp
  ring

/-- The arc of the circle around a vertex is smooth. -/
theorem contDiff_fanPoint (ρ : ℝ) (i : Fin 3) : ContDiff ℝ ∞ (fanPoint ρ i) := by
  have hc : ContDiff ℝ ∞ fun s : ℝ => Real.cos (Real.pi / 3 * s) :=
    Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
  have hsn : ContDiff ℝ ∞ fun s : ℝ => Real.sin (Real.pi / 3 * s) :=
    Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  rw [contDiff_pi]
  intro j
  rcases eq_or_eq_add_one_or_eq_add_two i j with rfl | rfl | rfl
  · simp only [fanPoint_self]
    exact contDiff_const.sub (contDiff_const.mul (hc.add (hsn.div_const _)))
  · simp only [fanPoint_add_one]
    exact contDiff_const.mul (hc.sub (hsn.div_const _))
  · simp only [fanPoint_add_two]
    exact (contDiff_const.mul hsn).div_const _

/-- Between its two ends the arc of the circle around a vertex runs in the open triangle. -/
theorem fanPoint_pos {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1 / 4) (i : Fin 3) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) (j : Fin 3) : 0 < fanPoint ρ i s j := by
  have hpi := Real.pi_pos
  have h3 := sqrt_three_pos
  have hmem := fanPoint_mem_idealTriangle hρ hρ' i ⟨hs.1.le, hs.2.le⟩
  have hθ0 : 0 < Real.pi / 3 * s := by nlinarith [hs.1]
  have hθ1 : Real.pi / 3 * s < Real.pi / 3 := by nlinarith [hs.2]
  rcases eq_or_eq_add_one_or_eq_add_two i j with rfl | rfl | rfl
  · have h := lt_of_norm_cornerCoord_lt hmem j
      (by rw [norm_cornerCoord_fanPoint hρ.le]; exact hρ')
    linarith
  · rw [fanPoint_add_one]
    have h1 : 0 < Real.sin (Real.pi / 3 - Real.pi / 3 * s) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    rw [Real.sin_sub, Real.sin_pi_div_three, Real.cos_pi_div_three] at h1
    have h2 : Real.cos (Real.pi / 3 * s) - Real.sin (Real.pi / 3 * s) / √3 =
        2 / √3 * (√3 / 2 * Real.cos (Real.pi / 3 * s) - 1 / 2 * Real.sin (Real.pi / 3 * s)) := by
      field_simp
    rw [h2]
    positivity
  · rw [fanPoint_add_two]
    have h1 : 0 < Real.sin (Real.pi / 3 * s) :=
      Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith)
    positivity

/-- The points of the arc of the circle around the vertex `i` are nearer to this vertex than to
the two other ones. -/
theorem half_lt_fanPoint_self {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1 / 4) (i : Fin 3) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : 1 / 2 < fanPoint ρ i s i :=
  lt_of_norm_cornerCoord_lt (fanPoint_mem_idealTriangle hρ hρ' i hs) i
    (by rw [norm_cornerCoord_fanPoint hρ.le]; exact hρ')

/-- Two arcs of circles around different vertices are disjoint. -/
theorem eq_of_fanPoint_eq {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1 / 4) {i i' : Fin 3} {s s' : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1)
    (h : fanPoint ρ i s = fanPoint ρ i' s') : i = i' :=
  eq_of_half_lt (fanPoint_mem_idealTriangle hρ hρ' i hs) i (half_lt_fanPoint_self hρ hρ' i hs)
    (h ▸ half_lt_fanPoint_self hρ hρ' i' hs')

/-- The velocity of the coordinate at the vertex `i + 2` along the arc of the circle around the
vertex `i`. -/
theorem hasDerivAt_fanPoint_add_two (ρ : ℝ) (i : Fin 3) (s : ℝ) :
    HasDerivAt (fun s => fanPoint ρ i s (i + 2))
      (2 * ρ * (Real.cos (Real.pi / 3 * s) * (Real.pi / 3)) / √3) s := by
  have h1 : HasDerivAt (fun s : ℝ => Real.pi / 3 * s) (Real.pi / 3) s := by
    simpa using (hasDerivAt_id s).const_mul (Real.pi / 3)
  have h2 := ((Real.hasDerivAt_sin (Real.pi / 3 * s)).comp s h1).const_mul (2 * ρ)
  have h3 := h2.div_const √3
  refine h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s' => ?_)
  simp only [fanPoint_add_two, Function.comp_apply]

/-- The coordinate at the vertex `i + 2` increases along the arc of the circle around the
vertex `i`. -/
theorem strictMonoOn_fanPoint_add_two {ρ : ℝ} (hρ : 0 < ρ) (i : Fin 3) :
    StrictMonoOn (fun s => fanPoint ρ i s (i + 2)) (Icc 0 1) := by
  have hpi := Real.pi_pos
  have h3 := sqrt_three_pos
  intro s hs s' hs' hlt
  simp only [fanPoint_add_two]
  have h1 : Real.sin (Real.pi / 3 * s) < Real.sin (Real.pi / 3 * s') :=
    Real.strictMonoOn_sin ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
      ⟨by nlinarith [hs'.1], by nlinarith [hs'.2]⟩ (by nlinarith)
  have h2 : 2 * ρ * Real.sin (Real.pi / 3 * s) < 2 * ρ * Real.sin (Real.pi / 3 * s') := by
    nlinarith
  exact div_lt_div_of_pos_right h2 h3

/-- The arc of the circle around a vertex is injective. -/
theorem injOn_fanPoint {ρ : ℝ} (hρ : 0 < ρ) (i : Fin 3) : InjOn (fanPoint ρ i) (Icc 0 1) :=
  fun _ hs _ hs' h =>
    (strictMonoOn_fanPoint_add_two hρ i).injOn hs hs' (congrFun h (i + 2))

/-- A number of `[0, 1]` lies in one of `n` equal parts of this interval, and in the last part
if it is the end of a part. -/
theorem exists_eq_add_div {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ j < n, ∃ s ∈ Icc (0 : ℝ) 1, t = (j + s) / n ∧ (s = 1 → j + 1 = n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rcases eq_or_lt_of_le ht.2 with h1 | h1
  · refine ⟨n - 1, by omega, 1, ⟨zero_le_one, le_rfl⟩, ?_, fun _ => by omega⟩
    have e : ((n - 1 : ℕ) : ℝ) = n - 1 := by
      rw [Nat.cast_sub hn, Nat.cast_one]
    rw [e, h1]
    field_simp
    ring
  · have h0 : 0 ≤ n * t := mul_nonneg hn'.le ht.1
    have hfl : ⌊n * t⌋₊ < n := by
      rw [Nat.floor_lt h0]
      nlinarith
    refine ⟨⌊n * t⌋₊, hfl, n * t - ⌊n * t⌋₊, ⟨by linarith [Nat.floor_le h0], ?_⟩, ?_, ?_⟩
    · linarith [Nat.lt_floor_add_one (n * t)]
    · field_simp
      ring
    · intro h2
      linarith [Nat.lt_floor_add_one (n * t)]

namespace IdealRealization

universe u v

variable {F : Type u} {E : Type v} {side : F → Fin 3 → E}

/-- The corners `(a j, k j)`, `j < n`, of the triangles are *the fan of the cusp of the corner
`c₀`* of the double, a cusp on the boundary of the glued space: the corner `j` is at the
position `j` of the cycle of `c₀`, the cycle has `2 n` corners, the side of the first corner
that leaves the cusp and the side of the last corner that arrives at it are boundary sides, and
the side of a corner that arrives at the cusp is glued to the side of the next corner that
leaves it. -/
structure IsBoundaryFan [Finite F] (hs : SideLeTwo side) (c₀ : (F ⊕ F) × Fin 3) (n : ℕ)
    (a : ℕ → F) (k : ℕ → Fin 3) : Prop where
  pos : 0 < n
  per_eq : CuspCycle.per (doublePerm hs) c₀ = 2 * n
  base_eq : ∀ j < n, CuspCycle.base (doublePerm hs) (Sum.inl (a j), k j) =
    CuspCycle.base (doublePerm hs) c₀
  pos_eq : ∀ j < n,
    CuspCycle.pos (doublePerm hs) mirrorCorner (leftCorners F) (Sum.inl (a j), k j) = j
  first : IsBoundarySide side (a 0) (k 0)
  last : IsBoundarySide side (a (n - 1)) (k (n - 1) + 2)
  not_isBoundarySide : ∀ j, j + 1 < n → ¬ IsBoundarySide side (a j) (k j + 2)
  partner_eq : ∀ j, j + 1 < n → partner side (a j) (k j + 2) = (a (j + 1), k (j + 1))

variable [Finite F] (hs : SideLeTwo side)

/-- **The fan of corners at a cusp on the boundary.**  The corners of the original triangles at
a cusp on the boundary of a glued space of ideal triangles follow each other around the cusp,
from a boundary side that leaves the cusp to a boundary side that arrives at it. -/
theorem exists_isBoundaryFan {c₀ : (F ⊕ F) × Fin 3}
    (hm : CuspCycle.IsMixed (doublePerm hs) mirrorCorner (leftCorners F) c₀) :
    ∃ (n : ℕ) (a : ℕ → F) (k : ℕ → Fin 3), IsBoundaryFan hs c₀ n a k := by
  classical
  set σ := doublePerm hs with hσ
  have hr := isReflection_doublePerm hs
  obtain ⟨hbo, hoA, hoσ⟩ := hm.origin_spec
  set o := CuspCycle.origin σ mirrorCorner (leftCorners F) c₀ with ho
  obtain ⟨n, hn, hper, hin, hout⟩ := hr.exists_half hoA hoσ
  have hper' : CuspCycle.per σ c₀ = 2 * n := by
    rw [← hper]
    exact (CuspCycle.per_eq_of_base_eq σ hbo).symm
  have hex : ∀ j, ∃ (f : F) (i : Fin 3), j < n → σ^[j] o = (Sum.inl f, i) := by
    intro j
    by_cases hj : j < n
    · obtain ⟨f, i, e⟩ := exists_eq_inl_of_mem_leftCorners (hin j hj)
      exact ⟨f, i, fun _ => e⟩
    · obtain ⟨f⟩ : Nonempty F := by
        obtain ⟨f, -, -⟩ := exists_eq_inl_of_mem_leftCorners hoA
        exact ⟨f⟩
      exact ⟨f, 0, fun h => absurd h hj⟩
  choose a k hak using hex
  have hds := sideLeTwo_doubleSide hs
  have hdb := not_isBoundarySide_doubleSide hs
  have hstep : ∀ j, j + 1 < n → ¬ IsBoundarySide side (a j) (k j + 2) ∧
      partner side (a j) (k j + 2) = (a (j + 1), k (j + 1)) := by
    intro j hj
    have h0 := hak j (by omega)
    have h1 := hak (j + 1) hj
    rw [iterate_succ_apply', h0] at h1
    have hnb : ¬ IsBoundarySide side (a j) (k j + 2) := by
      intro hb
      have h2 : σ (Sum.inl (a j), k j) = (Sum.inr (a j), 1 - k j) :=
        cornerPerm_doubleSide_inl_of_boundary hs hds hdb hb
      rw [h1] at h2
      exact Sum.inl_ne_inr (Prod.mk.inj h2).1
    refine ⟨hnb, ?_⟩
    have h2 : σ (Sum.inl (a j), k j) = (Sum.inl (partner side (a j) (k j + 2)).1,
        (partner side (a j) (k j + 2)).2) := cornerPerm_doubleSide_inl hs hds hdb hnb
    rw [h1] at h2
    exact Prod.ext (Sum.inl_injective (Prod.mk.inj h2).1).symm (Prod.mk.inj h2).2.symm
  have hbase : ∀ j < n, CuspCycle.base σ (Sum.inl (a j), k j) = CuspCycle.base σ c₀ :=
    fun j hj => by rw [← hak j hj, CuspCycle.base_iterate, hbo]
  refine ⟨n, a, k, hn, hper', hbase, fun j hj => ?_, ?_, ?_, fun j hj => (hstep j hj).1,
    fun j hj => (hstep j hj).2⟩
  · have hb := hbase j hj
    have hm' : CuspCycle.IsMixed σ mirrorCorner (leftCorners F) (Sum.inl (a j), k j) :=
      (CuspCycle.isMixed_congr hb).2 hm
    refine hm'.pos_eq_of_iterate ?_ ?_
    · rw [CuspCycle.per_eq_of_base_eq σ hb, hper']
      omega
    · rw [CuspCycle.origin_congr hb, hak j hj]
  · by_contra hnb
    have h0 := hak 0 hn
    rw [iterate_zero, id] at h0
    have h1 : σ (mirrorCorner o) = (Sum.inr (partner side (a 0) (1 - (1 - k 0))).1,
        -(partner side (a 0) (1 - (1 - k 0))).2) := by
      rw [h0]
      exact cornerPerm_doubleSide_inr hs hds hdb (by rwa [sub_sub_cancel])
    rw [hoσ, h0] at h1
    exact Sum.inl_ne_inr (Prod.mk.inj h1).1
  · by_contra hnb
    have h0 := hak (n - 1) (by omega)
    have h1 : σ (σ^[n - 1] o) ∈ leftCorners F := by
      rw [h0]
      have := cornerPerm_doubleSide_inl hs hds hdb hnb
      rw [hσ]
      exact this ▸ inl_mem_leftCorners _ _
    rw [← iterate_succ_apply' σ] at h1
    exact hout (n - 1).succ (by omega) (by omega) h1

namespace IsBoundaryFan

variable {hs} {c₀ : (F ⊕ F) × Fin 3} {n : ℕ} {a : ℕ → F} {k : ℕ → Fin 3}

/-- The corners of a fan are pairwise different. -/
theorem eq_of_eq (h : IsBoundaryFan hs c₀ n a k) {j j' : ℕ} (hj : j < n) (hj' : j' < n)
    (ha : a j = a j') (hk : k j = k j') : j = j' := by
  rw [← h.pos_eq j hj, ← h.pos_eq j' hj', ha, hk]

/-- The side of a corner of a fan that arrives at the cusp and the side of the next corner that
leaves it are two different sides with the same label. -/
theorem side_eq (h : IsBoundaryFan hs c₀ n a k) {j : ℕ} (hj : j + 1 < n) :
    (a (j + 1), k (j + 1)) ≠ (a j, k j + 2) ∧
      side (a (j + 1)) (k (j + 1)) = side (a j) (k j + 2) := by
  have h1 := partner_spec (h.not_isBoundarySide j hj)
  rw [h.partner_eq j hj] at h1
  exact h1

/-- The cusp of a fan is a cusp on the boundary. -/
theorem isMixed (h : IsBoundaryFan hs c₀ n a k) :
    CuspCycle.IsMixed (doublePerm hs) mirrorCorner (leftCorners F) c₀ := by
  have hr := isReflection_doublePerm hs
  have hb := h.base_eq (n - 1) (by have := h.pos; omega)
  refine (CuspCycle.isMixed_congr hb).1 ?_
  have h1 : doublePerm hs (Sum.inl (a (n - 1)), k (n - 1)) ∉ leftCorners F := by
    have := cornerPerm_doubleSide_inl_of_boundary hs (sideLeTwo_doubleSide hs)
      (not_isBoundarySide_doubleSide hs) h.last
    change cornerPerm _ _ _ ∉ _
    rw [this]
    exact inr_notMem_leftCorners _ _
  exact (hr.two_mul_pos_add_one (inl_mem_leftCorners _ _) h1).1

variable [Nonempty F]

/-- **The arcs of the circles around the vertices of a fan, in the chart around the cusps.**
The point at the distance `ρ` and the angle `π s / 3` in the corner `j` of the fan of a cusp on
the boundary with `n` corners goes to the point at the distance `ρ` from the centre of the cusp
in the direction of the angle `π (j + s) / n - π / 2`. -/
theorem bCuspMapC_mk_fanPoint (h : IsBoundaryFan hs c₀ n a k) {j : ℕ} (hj : j < n) {ρ : ℝ}
    (hρ : 0 < ρ) (hρ' : ρ < 1 / 4) {s : ℝ} (hs' : s ∈ Icc (0 : ℝ) 1) :
    bCuspMapC hs (IdealRealization.mk side (a j)
        ⟨fanPoint ρ (k j) s, fanPoint_mem_idealTriangle hρ hρ' _ hs'⟩) =
      bCuspCentre hs c₀ + ρ * exp ((Real.pi * ((j + s) / n) - Real.pi / 2 : ℝ) * I) := by
  have hb := h.base_eq j hj
  have hm : CuspCycle.IsMixed (doublePerm hs) mirrorCorner (leftCorners F)
      (Sum.inl (a j), k j) := (CuspCycle.isMixed_congr hb).2 h.isMixed
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast h.pos.ne'
  rw [bCuspMapC_mk_of_isMixed hs
    (by rw [norm_cornerCoord_fanPoint hρ.le]; exact hρ') hm, bCuspCentre_congr hb,
    CuspCycle.per_eq_of_base_eq _ hb, h.per_eq, h.pos_eq j hj]
  congr 1
  unfold cuspModel
  rw [norm_cornerCoord_fanPoint hρ.le, arg_cornerCoord_fanPoint hρ _ hs']
  have e1 : (2 * Real.pi * (j : ℝ) + 6 * (Real.pi / 3 * s)) / ((2 * n : ℕ) : ℝ) =
      Real.pi * ((j + s) / n) := by
    push_cast
    field_simp
    ring
  rw [e1, ← exp_neg_pi_div_two_mul_I, mul_left_comm, ← Complex.exp_add]
  congr 2
  push_cast
  ring

end IsBoundaryFan

/-- The arc of the circle of radius `ρ` around the vertex `i` of the triangle `f`, as a curve of
the glued space: the image of `Surface.fanPoint ρ i` in the triangle `f`. -/
def fanArc (side : F → Fin 3 → E) (f : F) (ρ : ℝ) (i : Fin 3) (s : ℝ) : IdealRealization side :=
  planeFace side f (triangleToPlane (fanPoint ρ i s))

omit [Finite F] in
theorem fanArc_apply (f : F) {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1 / 4) (i : Fin 3) {s : ℝ}
    (hs' : s ∈ Icc (0 : ℝ) 1) :
    fanArc side f ρ i s = mk side f ⟨fanPoint ρ i s, fanPoint_mem_idealTriangle hρ hρ' i hs'⟩ := by
  have hmem := fanPoint_mem_idealTriangle hρ hρ' i hs'
  unfold fanArc planeFace
  rw [planeToTriangle_triangleToPlane hmem, mkOfPlane_of_mem f hmem]

omit [Finite F] in
/-- **The arc of a circle around a vertex is a smooth curve** of the glued space, up to its two
ends on the sides of the triangle. -/
theorem contMDiffOn_fanArc [Fact (SideLeTwo side)] (f : F) {ρ : ℝ} (hρ : 0 < ρ)
    (hρ' : ρ < 1 / 4) (i : Fin 3) :
    ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (fanArc side f ρ i) (Icc 0 1) := by
  have hg : ContDiffOn ℝ ∞ (fun s : ℝ => triangleToPlane (fanPoint ρ i s)) (Icc 0 1) := by
    refine ContDiff.contDiffOn ?_
    rw [contDiff_piLp]
    intro l
    have h := contDiff_pi.1 (contDiff_fanPoint ρ i)
    fin_cases l
    · exact h 1
    · exact h 2
  refine (contMDiffOn_planeFace f).comp hg.contMDiffOn fun s hs' => ?_
  change planeToTriangle (triangleToPlane _) ∈ idealTriangle
  rw [planeToTriangle_triangleToPlane (fanPoint_mem_idealTriangle hρ hρ' i hs')]
  exact fanPoint_mem_idealTriangle hρ hρ' i hs'

omit [Finite F] in
/-- Between its two ends the arc of a circle around a vertex lies in the open triangle: only
its two ends are glued to points of other triangles. -/
theorem eq_of_mk_eq_fanArc (hs : SideLeTwo side) {f g : F} {y : idealTriangle} {ρ : ℝ}
    (hρ : 0 < ρ) (hρ' : ρ < 1 / 4) {i : Fin 3} {s : ℝ} (hs' : s ∈ Ioo (0 : ℝ) 1)
    (h : mk side g y = fanArc side f ρ i s) : g = f ∧ (y : Fin 3 → ℝ) = fanPoint ρ i s := by
  rw [fanArc_apply f hρ hρ' i ⟨hs'.1.le, hs'.2.le⟩] at h
  rcases (mk_eq_mk_iff hs).1 h with ⟨h1, h2⟩ | ⟨-, l, -, -, -, h0, -, -⟩
  · exact ⟨h1, congrArg Subtype.val h2⟩
  · exact absurd h0 (fanPoint_pos hρ hρ' i hs' (l + 2)).ne'

namespace IsBoundaryFan

variable {hs} [Nonempty F] {c₀ : (F ⊕ F) × Fin 3} {n : ℕ} {a : ℕ → F} {k : ℕ → Fin 3}

/-- **The half-circle around a cusp on the boundary is made of the arcs of the circles around
the vertices of the fan.**  A curve which, in the chart around the cusps, runs through the
half-circle of radius `ρ` around the centre of the cusp of a fan with `n` corners at constant
speed is, on the `j`-th of `n` equal parts of `[0, 1]`, the arc of the circle around the vertex
of the corner `j`. -/
theorem eq_fanArc (h : IsBoundaryFan hs c₀ n a k) {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1 / 4)
    {γ : ℝ → IdealRealization side}
    (hγ : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ cuspDomain side ∧ bCuspMapC hs (γ t) =
      bCuspCentre hs c₀ + ρ * exp ((Real.pi * t - Real.pi / 2 : ℝ) * I))
    {j : ℕ} (hj : j < n) {s : ℝ} (hs' : s ∈ Icc (0 : ℝ) 1) :
    γ ((j + s) / n) = fanArc side (a j) ρ (k j) s := by
  have hn : (0 : ℝ) < n := by exact_mod_cast h.pos
  have hjn : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
  have ht : ((j : ℝ) + s) / n ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (add_nonneg (Nat.cast_nonneg j) hs'.1) hn.le,
      (div_le_one hn).2 (by linarith [hs'.2])⟩
  obtain ⟨h1, h2⟩ := hγ _ ht
  rw [fanArc_apply (a j) hρ hρ' (k j) hs']
  refine injOn_bCuspMapC hs h1 (mk_mem_cuspDomain_iff.2 ⟨k j, ?_⟩) ?_
  · rw [norm_cornerCoord_fanPoint hρ.le]
    exact hρ'
  · rw [h2, h.bCuspMapC_mk_fanPoint hj hρ hρ' hs']

/-- **The points of the triangles over a point of the half-circle around a cusp on the
boundary.**  A point of a triangle which goes to the point of the half-circle at the time `t`
is the point of the arc of the circle around the vertex of a corner `j` of the fan in this
triangle, at a parameter `s` with `(j + s) / n = t`. -/
theorem exists_eq_fanPoint (h : IsBoundaryFan hs c₀ n a k) {ρ : ℝ} (hρ : 0 < ρ)
    (hρ' : ρ < 1 / 4) {γ : ℝ → IdealRealization side}
    (hγ : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ cuspDomain side ∧ bCuspMapC hs (γ t) =
      bCuspCentre hs c₀ + ρ * exp ((Real.pi * t - Real.pi / 2 : ℝ) * I))
    {g : F} {y : idealTriangle} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hy : IdealRealization.mk side g y = γ t) :
    ∃ j < n, a j = g ∧ ∃ s ∈ Icc (0 : ℝ) 1,
      (y : Fin 3 → ℝ) = fanPoint ρ (k j) s ∧ ((j : ℝ) + s) / n = t := by
  obtain ⟨j, hj, s, hs', rfl, hlast⟩ := exists_eq_add_div h.pos ht
  have h01 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hcur := h.eq_fanArc hρ hρ' hγ hj hs'
  rw [hcur] at hy
  rcases eq_or_lt_of_le hs'.1 with h0 | h0
  · -- the start of the arc of the corner `j`
    subst h0
    rw [fanArc_apply (a j) hρ hρ' (k j) hs'] at hy
    rcases (mk_eq_mk_iff hs).1 hy with ⟨h1, h2⟩ | hgl
    · exact ⟨j, hj, h1.symm, 0, hs', congrArg Subtype.val h2, rfl⟩
    · obtain ⟨k', l', hne, hside, -, hxl, -, -⟩ := id hgl
      obtain rfl : l' = k j := side_unique (fanPoint_mem_idealTriangle hρ hρ' _ hs') hxl
        (fanPoint_zero_add_two ρ (k j))
      rcases Nat.eq_zero_or_pos j with hj0 | hj0
      · subst hj0
        exact absurd (h.first (g, k') hside) hne
      · have hprev := h.eq_fanArc hρ hρ' hγ (j := j - 1) (by omega) h01
        have ht' : (((j - 1 : ℕ) : ℝ) + 1) / n = ((j : ℝ) + 0) / n := by
          rw [Nat.cast_sub hj0, Nat.cast_one]
          ring_nf
        rw [ht', hcur, fanArc_apply _ hρ hρ' _ h01, fanArc_apply _ hρ hρ' _ hs'] at hprev
        rcases (mk_eq_mk_iff hs).1 hprev with ⟨h1, h2⟩ | hgl'
        · exfalso
          have h3 : fanPoint ρ (k j) 0 = fanPoint ρ (k (j - 1)) 1 := congrArg Subtype.val h2
          have h4 := h.eq_of_eq hj (by omega) h1 (eq_of_fanPoint_eq hρ hρ' hs' h01 h3)
          omega
        · have h5 := hgl.eq_of_glued hs hgl'
          obtain ⟨h6, h7⟩ := Sigma.mk.inj_iff.1 h5
          refine ⟨j - 1, by omega, h6.symm, 1, h01, ?_, ht'⟩
          exact congrArg Subtype.val (eq_of_heq h7)
  · rcases eq_or_lt_of_le hs'.2 with h1 | h1
    · -- the end of the arc of the last corner
      subst h1
      have hjn : j = n - 1 := by have := hlast rfl; omega
      subst hjn
      rw [fanArc_apply _ hρ hρ' _ hs'] at hy
      rcases (mk_eq_mk_iff hs).1 hy with ⟨h1, h2⟩ | hgl
      · exact ⟨n - 1, hj, h1.symm, 1, hs', congrArg Subtype.val h2, rfl⟩
      · obtain ⟨k', l', hne, hside, -, hxl, -, -⟩ := hgl
        have e : fanPoint ρ (k (n - 1)) 1 (k (n - 1) + 2 + 2) = 0 := by
          rw [add_two_add_two]
          exact fanPoint_one_add_one ρ _
        obtain rfl : l' = k (n - 1) + 2 :=
          side_unique (fanPoint_mem_idealTriangle hρ hρ' _ hs') hxl e
        exact absurd (h.last (g, k') hside) hne
    · obtain ⟨h2, h3⟩ := eq_of_mk_eq_fanArc hs hρ hρ' ⟨h0, h1⟩ hy
      exact ⟨j, hj, h2.symm, s, hs', h3, rfl⟩

end IsBoundaryFan

end IdealRealization

end Surface
