/-
The bands of the standard smoothings as rectangles, and their edges.
-/
import Canon.Lemmas.Skein.Pictures
import Canon.Lemmas.Knot.GaussLinking
import Canon.Lemmas.Analysis.GaussLinking.Cone

/-!
# The bands of the standard smoothings as rectangles

Each of the two bands `Skein.smoothingArc α β` of a standard smoothing of the standard crossing
is the injective image of the rectangle `[0, 1] × [-1, 1]` under `Skein.arcPiece α β`.  The side
`u = 0` of the rectangle is the end `x = 3α` of the upper band of the crossing, the side `u = 1`
is the end `y = 3β` of its lower band, and between these two sides the band stays away from the
vertical faces of the standard cube.

The two long sides `t = ±1` of the rectangle are the edges of the band.  In coordinates they are
the curves `Skein.smoothingEdge α β a τ`, run forwards (`a = 0`) or backwards (`a = 1`).  One edge
of each of the two bands of a smoothing, together with the two other edges, is an inside pair of
the cube in the sense of `GaussLinking.IsInsidePair`.

## Main results

* `Skein.image_arcPiece`, `Skein.injOn_arcPiece`: the rectangle is mapped bijectively onto the
  band.
* `Skein.arcPiece_zero`, `Skein.arcPiece_one`, `Skein.arcPiece_lt`: the two short sides are ends
  of the bands of the crossing, and the rest of the band lies inside the cube.
* `Skein.isInsidePair_smoothingEdge`: the edges of the two bands of a smoothing form an inside
  pair.
-/

open Set

open scoped ContDiff

noncomputable section

namespace Skein

open Knot (coords3 coords3_apply)

open GaussLinking

/-- The band `smoothingArc α β` of a standard smoothing as a rectangle: `arcPiece α β (u, t)`,
for `u` in `[0, 1]` and `t` in `[-1, 1]`, runs from the end `x = 3α` of the upper band of the
crossing (`u = 0`) to the end `y = 3β` of its lower band (`u = 1`). -/
def arcPiece (α β : ℝ) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  arcParam α β (2 * p.1 - 1, p.2 / 2)

/-- The rectangle parametrising a band of a smoothing is continuous. -/
theorem continuous_arcPiece (α β : ℝ) : Continuous (arcPiece α β) :=
  (continuous_arcParam α β).comp (by fun_prop)

/-- The coordinate along the band of the point `arcPiece α β p`: the difference `β y - α x` of
its coordinates. -/
def arcPieceU (p : ℝ × ℝ) : ℝ := (2 * p.1 - 1) * (3 - p.2 / 4)

/-- The first coordinate of a point of the rectangle. -/
theorem arcPiece_apply_zero (α β : ℝ) (p : ℝ × ℝ) :
    arcPiece α β p 0 = α * ((smoothAbs (arcPieceU p) + p.2 / 2 - arcPieceU p) / 2) := by
  have e : (2 * p.1 - 1) * (3 - p.2 / 2 / 2) = arcPieceU p := by
    unfold arcPieceU
    ring
  simp [arcPiece, arcParam, e]

/-- The second coordinate of a point of the rectangle. -/
theorem arcPiece_apply_one (α β : ℝ) (p : ℝ × ℝ) :
    arcPiece α β p 1 = β * ((arcPieceU p + smoothAbs (arcPieceU p) + p.2 / 2) / 2) := by
  have e : (2 * p.1 - 1) * (3 - p.2 / 2 / 2) = arcPieceU p := by
    unfold arcPieceU
    ring
  simp [arcPiece, arcParam, e]

/-- The third coordinate of a point of the rectangle vanishes. -/
theorem arcPiece_apply_two (α β : ℝ) (p : ℝ × ℝ) : arcPiece α β p 2 = 0 := by
  simp [arcPiece, arcParam]

/-- The rectangle `[0, 1] × [-1, 1]` is mapped onto the band. -/
theorem image_arcPiece {α β : ℝ} (hα : |α| = 1) (hβ : |β| = 1) :
    arcPiece α β '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) = smoothingArc α β := by
  rw [smoothingArc_eq_image hα hβ]
  ext x
  constructor
  · rintro ⟨⟨u, t⟩, ⟨⟨hu1, hu2⟩, ht1, ht2⟩, rfl⟩
    simp only at hu1 hu2 ht1 ht2
    exact ⟨(2 * u - 1, t / 2), ⟨⟨by linarith, by linarith⟩, by simp only; linarith,
      by simp only; linarith⟩, rfl⟩
  · rintro ⟨⟨q1, q2⟩, ⟨⟨h1, h2⟩, h3, h4⟩, rfl⟩
    simp only at h1 h2 h3 h4
    refine ⟨((q1 + 1) / 2, 2 * q2), ⟨⟨by simp only; linarith, by simp only; linarith⟩,
      by simp only; linarith, by simp only; linarith⟩, ?_⟩
    unfold arcPiece
    congr 1
    ext
    · simp only
      ring
    · simp only
      ring

/-- A sign is its own inverse. -/
theorem mul_self_eq_one_of_abs_eq_one {α : ℝ} (hα : |α| = 1) : α * α = 1 := by
  rw [← abs_mul_abs_self, hα, mul_one]

/-- The rectangle is mapped injectively. -/
theorem injOn_arcPiece {α β : ℝ} (hα : |α| = 1) (hβ : |β| = 1) :
    InjOn (arcPiece α β) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
  have hα2 := mul_self_eq_one_of_abs_eq_one hα
  have hβ2 := mul_self_eq_one_of_abs_eq_one hβ
  rintro p ⟨-, hp1, hp2⟩ p' - h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => α * v 0) h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => β * v 1) h
  simp only [arcPiece_apply_zero, arcPiece_apply_one, ← mul_assoc, hα2, hβ2, one_mul] at h0 h1
  have hU : arcPieceU p = arcPieceU p' := by linarith
  rw [hU] at h0
  have h2 : p.2 = p'.2 := by linarith
  have hpos : 0 < 3 - p.2 / 4 := by linarith
  have h3 : (2 * p.1 - 1) * (3 - p.2 / 4) = (2 * p'.1 - 1) * (3 - p.2 / 4) := by
    have := hU
    unfold arcPieceU at this
    rw [this, h2]
  have h4 : 2 * p.1 - 1 = 2 * p'.1 - 1 := mul_right_cancel₀ hpos.ne' h3
  exact Prod.ext (by linarith) h2

/-- At the side `u = 0` the coordinate along the band is `-(3 - t / 4)`. -/
theorem arcPieceU_zero (t : ℝ) : arcPieceU (0, t) = -(3 - t / 4) := by
  unfold arcPieceU
  ring

/-- At the side `u = 1` the coordinate along the band is `3 - t / 4`. -/
theorem arcPieceU_one (t : ℝ) : arcPieceU (1, t) = 3 - t / 4 := by
  unfold arcPieceU
  ring

/-- The side `u = 0` of the rectangle is the end `x = 3α` of the upper band of the crossing. -/
theorem arcPiece_zero {α β : ℝ} (hα : |α| = 1) (hβ : |β| = 1) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    arcPiece α β (0, t) = overStrip (3 * α, β * t) := by
  have _ := hβ
  have hα2 := mul_self_eq_one_of_abs_eq_one hα
  have hh : hill (3 * α) = 0 := hill_eq_zero (by nlinarith)
  have hs : smoothAbs (-(3 - t / 4)) = 3 - t / 4 := by
    rw [smoothAbs_neg, smoothAbs_eq_abs (by nlinarith [ht.1, ht.2]),
      abs_of_nonneg (by linarith [ht.2])]
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, arcPiece_apply_zero, overStrip_apply_zero, arcPieceU_zero, hs]
    ring
  · simp only [Fin.mk_one, arcPiece_apply_one, overStrip_apply_one, arcPieceU_zero, hs]
    ring
  · simp only [Fin.reduceFinMk, arcPiece_apply_two, overStrip_apply_two, hh]

/-- The side `u = 1` of the rectangle is the end `y = 3β` of the lower band of the crossing. -/
theorem arcPiece_one {α β : ℝ} (hα : |α| = 1) (hβ : |β| = 1) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    arcPiece α β (1, t) = underStrip (3 * β, α * t) := by
  have _ := hα
  have hβ2 := mul_self_eq_one_of_abs_eq_one hβ
  have hh : hill (3 * β) = 0 := hill_eq_zero (by nlinarith)
  have hs : smoothAbs (3 - t / 4) = 3 - t / 4 := by
    rw [smoothAbs_eq_abs (by nlinarith [ht.1, ht.2]), abs_of_nonneg (by linarith [ht.2])]
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, arcPiece_apply_zero, underStrip_apply_zero, arcPieceU_one, hs]
    ring
  · simp only [Fin.mk_one, arcPiece_apply_one, underStrip_apply_one, arcPieceU_one, hs]
    ring
  · simp only [Fin.reduceFinMk, arcPiece_apply_two, underStrip_apply_two, hh, neg_zero]

/-- Strictly between its two sides `u = 0` and `u = 1` the rectangle stays away from the vertical
faces of the cube. -/
theorem arcPiece_lt {α β : ℝ} (hα : |α| = 1) (hβ : |β| = 1) {u t : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (ht : t ∈ Icc (-1 : ℝ) 1) :
    max |arcPiece α β (u, t) 0| |arcPiece α β (u, t) 1| < 3 := by
  have hpos : 0 < 3 - t / 4 := by linarith [ht.2]
  have hUlt : |arcPieceU (u, t)| < 3 - t / 4 := by
    show |(2 * u - 1) * (3 - t / 4)| < 3 - t / 4
    rw [abs_mul, abs_of_pos hpos]
    have : |2 * u - 1| < 1 := abs_lt.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
    nlinarith
  have hge := abs_le_smoothAbs (arcPieceU (u, t))
  have hsum : smoothAbs (arcPieceU (u, t)) + |arcPieceU (u, t)| + t / 2 < 6 := by
    rcases le_or_gt 2 (arcPieceU (u, t) * arcPieceU (u, t)) with h | h
    · rw [smoothAbs_eq_abs h]
      linarith
    · have h1 := smoothAbs_le (arcPieceU (u, t))
      have h2 : |arcPieceU (u, t)| ≤ 3 / 2 := by
        rw [abs_le]
        constructor <;> nlinarith
      linarith [ht.2]
  have hule := le_abs_self (arcPieceU (u, t))
  have hule' := neg_abs_le (arcPieceU (u, t))
  rw [max_lt_iff, arcPiece_apply_zero, arcPiece_apply_one, abs_mul, abs_mul, hα, hβ, one_mul,
    one_mul, abs_lt, abs_lt]
  simp only
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [ht.1]

/-- An edge of a band of a smoothing, in coordinates: the curve `v ↦ arcPiece α β (v, τ)` for
`a = 0`, and the same curve run backwards, `v ↦ arcPiece α β (1 - v, τ)`, for `a = 1`. -/
def smoothingEdge (α β a τ : ℝ) (v : ℝ) : ℝ × ℝ × ℝ :=
  coords3 (arcPiece α β (a + (1 - 2 * a) * v, τ))

/-- The edges of the bands of the smoothings are smooth curves. -/
theorem contDiff_smoothingEdge (α β a τ : ℝ) {n : WithTop ℕ∞} (hn : n ≤ ∞) :
    ContDiff ℝ n (smoothingEdge α β a τ) := by
  have hs : ContDiff ℝ n smoothAbs := contDiff_smoothAbs.of_le hn
  have e : smoothingEdge α β a τ = fun v => (arcPiece α β (a + (1 - 2 * a) * v, τ) 0,
      arcPiece α β (a + (1 - 2 * a) * v, τ) 1, arcPiece α β (a + (1 - 2 * a) * v, τ) 2) := rfl
  rw [e]
  simp only [arcPiece_apply_zero, arcPiece_apply_one, arcPiece_apply_two, arcPieceU]
  fun_prop

/-- The edges of the bands of the smoothings lie in the plane `z = 0`. -/
theorem smoothingEdge_apply_thd (α β a τ v : ℝ) : (smoothingEdge α β a τ v).2.2 = 0 :=
  arcPiece_apply_two α β (a + (1 - 2 * a) * v, τ)

/-- The end of an edge on the upper band of the crossing. -/
theorem smoothingEdge_over {α β a τ v : ℝ} (hα : |α| = 1) (hβ : |β| = 1) (hτ : |τ| = 1)
    (h : a + (1 - 2 * a) * v = 0) : smoothingEdge α β a τ v = (3 * α, β * τ / 4, 0) := by
  have hτ' : τ ∈ Icc (-1 : ℝ) 1 := abs_le.mp hτ.le
  have hα2 := mul_self_eq_one_of_abs_eq_one hα
  have hh : hill (3 * α) = 0 := hill_eq_zero (by nlinarith)
  unfold smoothingEdge
  rw [h, arcPiece_zero hα hβ hτ', coords3_apply]
  simp [hh]

/-- The end of an edge on the lower band of the crossing. -/
theorem smoothingEdge_under {α β a τ v : ℝ} (hα : |α| = 1) (hβ : |β| = 1) (hτ : |τ| = 1)
    (h : a + (1 - 2 * a) * v = 1) : smoothingEdge α β a τ v = (α * τ / 4, 3 * β, 0) := by
  have hτ' : τ ∈ Icc (-1 : ℝ) 1 := abs_le.mp hτ.le
  have hβ2 := mul_self_eq_one_of_abs_eq_one hβ
  have hh : hill (3 * β) = 0 := hill_eq_zero (by nlinarith)
  unfold smoothingEdge
  rw [h, arcPiece_one hα hβ hτ', coords3_apply]
  simp [hh]

/-- The parameter of an edge, run forwards or backwards, stays in `[0, 1]`. -/
theorem smoothingEdge_param_mem_Icc {a v : ℝ} (ha : a = 0 ∨ a = 1) (hv : v ∈ Icc (0 : ℝ) 1) :
    a + (1 - 2 * a) * v ∈ Icc (0 : ℝ) 1 := by
  rcases ha with rfl | rfl <;> constructor <;> linarith [hv.1, hv.2]

/-- The parameter of an edge, run forwards or backwards, stays strictly between `0` and `1`. -/
theorem smoothingEdge_param_mem_Ioo {a v : ℝ} (ha : a = 0 ∨ a = 1) (hv : v ∈ Ioo (0 : ℝ) 1) :
    a + (1 - 2 * a) * v ∈ Ioo (0 : ℝ) 1 := by
  rcases ha with rfl | rfl <;> constructor <;> linarith [hv.1, hv.2]

/-- The parameter of an edge, run forwards or backwards, is `0` or `1` at the two ends. -/
theorem smoothingEdge_param_end {a v : ℝ} (ha : a = 0 ∨ a = 1) (hv : v = 0 ∨ v = 1) :
    a + (1 - 2 * a) * v = 0 ∨ a + (1 - 2 * a) * v = 1 := by
  rcases ha with rfl | rfl <;> rcases hv with rfl | rfl <;> norm_num

/-- The points of an edge lie on its band. -/
theorem arcPiece_edge_mem {α β a τ v : ℝ} (hα : |α| = 1) (hβ : |β| = 1) (ha : a = 0 ∨ a = 1)
    (hτ : |τ| ≤ 1) (hv : v ∈ Icc (0 : ℝ) 1) :
    arcPiece α β (a + (1 - 2 * a) * v, τ) ∈ smoothingArc α β := by
  rw [← image_arcPiece hα hβ]
  exact mem_image_of_mem _ ⟨smoothingEdge_param_mem_Icc ha hv, abs_le.mp hτ⟩

/-- The edges lie in the cube, in the slab `|z| ≤ 1`. -/
theorem smoothingEdge_mem_cube {α β a τ v : ℝ} (hα : |α| = 1) (hβ : |β| = 1)
    (ha : a = 0 ∨ a = 1) (hτ : |τ| = 1) (hv : v ∈ Icc (0 : ℝ) 1) :
    smoothingEdge α β a τ v ∈ cube ∧ |(smoothingEdge α β a τ v).2.2| ≤ 1 := by
  have hb := (mem_standardBall_iff _).1
    (smoothingArc_subset_standardBall α β (arcPiece_edge_mem hα hβ ha hτ.le hv))
  refine ⟨hb, ?_⟩
  rw [smoothingEdge_apply_thd]
  norm_num

/-- Between their ends the edges stay away from the vertical faces of the cube. -/
theorem smoothingEdge_lt {α β a τ v : ℝ} (hα : |α| = 1) (hβ : |β| = 1) (ha : a = 0 ∨ a = 1)
    (hτ : |τ| = 1) (hv : v ∈ Ioo (0 : ℝ) 1) :
    max |(smoothingEdge α β a τ v).1| |(smoothingEdge α β a τ v).2.1| < 3 :=
  arcPiece_lt hα hβ (smoothingEdge_param_mem_Ioo ha hv) (abs_le.mp hτ.le)

/-- The ends of the edges lie in the plane `z = 0` on the vertical faces of the cube. -/
theorem smoothingEdge_end {α β a τ v : ℝ} (hα : |α| = 1) (hβ : |β| = 1) (ha : a = 0 ∨ a = 1)
    (hτ : |τ| = 1) (hv : v = 0 ∨ v = 1) :
    (smoothingEdge α β a τ v).2.2 = 0 ∧
      max |(smoothingEdge α β a τ v).1| |(smoothingEdge α β a τ v).2.1| = 3 := by
  refine ⟨smoothingEdge_apply_thd _ _ _ _ _, ?_⟩
  have hβτ : |β * τ / 4| = 1 / 4 := by
    rw [abs_div, abs_mul, hβ, hτ]
    norm_num
  have hατ : |α * τ / 4| = 1 / 4 := by
    rw [abs_div, abs_mul, hα, hτ]
    norm_num
  rcases smoothingEdge_param_end ha hv with h | h
  · rw [smoothingEdge_over hα hβ hτ h]
    simp only
    rw [abs_mul, hα, hβτ]
    norm_num
  · rw [smoothingEdge_under hα hβ hτ h]
    simp only
    rw [hατ, abs_mul, hβ]
    norm_num

/-- Two edges of one band at different levels do not meet. -/
theorem smoothingEdge_ne_of_ne {α β a a' τ τ' u v : ℝ} (hα : |α| = 1) (hβ : |β| = 1)
    (ha : a = 0 ∨ a = 1) (ha' : a' = 0 ∨ a' = 1) (hτ : |τ| ≤ 1) (hτ' : |τ'| ≤ 1) (hne : τ ≠ τ')
    (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) :
    smoothingEdge α β a τ u ≠ smoothingEdge α β a' τ' v := by
  intro h
  have h' := injOn_arcPiece hα hβ ⟨smoothingEdge_param_mem_Icc ha hu, abs_le.mp hτ⟩
    ⟨smoothingEdge_param_mem_Icc ha' hv, abs_le.mp hτ'⟩ (Knot.coords3_injective h)
  exact hne (congrArg Prod.snd h')

/-- Edges of the two bands of a smoothing do not meet. -/
theorem smoothingEdge_ne_opp {α β α' β' a a' τ τ' u v : ℝ} (hα : |α| = 1) (hβ : |β| = 1)
    (hα' : α' = -α) (hβ' : β' = -β) (ha : a = 0 ∨ a = 1) (ha' : a' = 0 ∨ a' = 1)
    (hτ : |τ| ≤ 1) (hτ' : |τ'| ≤ 1) (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) :
    smoothingEdge α β a τ u ≠ smoothingEdge α' β' a' τ' v := by
  subst hα' hβ'
  intro h
  have h1 := arcPiece_edge_mem hα hβ ha hτ hu
  have h2 := arcPiece_edge_mem (α := -α) (β := -β) (by rwa [abs_neg]) (by rwa [abs_neg]) ha' hτ' hv
  rw [← Knot.coords3_injective h] at h2
  exact Set.disjoint_left.mp (disjoint_smoothingArc α β) h1 h2

/-- **The edges of a smoothing form an inside pair.**  For the two bands `smoothingArc α β` and
`smoothingArc (-α) (-β)` of a standard smoothing, take one edge of each (`τ`, `τ'`), in either
direction (`a`, `a'`), as the first pair of arcs and the two other edges, in the same directions,
as the second pair.  This is an inside pair of the cube. -/
theorem isInsidePair_smoothingEdge {α β a a' τ τ' : ℝ} (hα : |α| = 1) (hβ : |β| = 1)
    (ha : a = 0 ∨ a = 1) (ha' : a' = 0 ∨ a' = 1) (hτ : |τ| = 1) (hτ' : |τ'| = 1) :
    IsInsidePair ![smoothingEdge α β a τ, smoothingEdge (-α) (-β) a' τ']
      ![smoothingEdge α β a (-τ), smoothingEdge (-α) (-β) a' (-τ')] := by
  have hα' : |-α| = 1 := by rwa [abs_neg]
  have hβ' : |-β| = 1 := by rwa [abs_neg]
  have hτn : |-τ| = 1 := by rwa [abs_neg]
  have hτn' : |-τ'| = 1 := by rwa [abs_neg]
  have hne : τ ≠ -τ := by
    intro h
    have h0 : τ = 0 := by linarith
    rw [h0] at hτ
    norm_num at hτ
  have hne' : τ' ≠ -τ' := by
    intro h
    have h0 : τ' = 0 := by linarith
    rw [h0] at hτ'
    norm_num at hτ'
  have h2 : (2 : WithTop ℕ∞) ≤ ∞ :=
    (WithTop.coe_le_coe.2 le_top : ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))
  have key : ∀ r r', ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
      ![smoothingEdge α β a τ, smoothingEdge (-α) (-β) a' τ'] r u ≠
        ![smoothingEdge α β a (-τ), smoothingEdge (-α) (-β) a' (-τ')] r' v := by
    intro r r' u hu v hv
    fin_cases r <;> fin_cases r'
    · exact smoothingEdge_ne_of_ne hα hβ ha ha hτ.le hτn.le hne hu hv
    · exact smoothingEdge_ne_opp hα hβ rfl rfl ha ha' hτ.le hτn'.le hu hv
    · exact smoothingEdge_ne_opp hα' hβ' (neg_neg α).symm (neg_neg β).symm ha' ha hτ'.le hτn.le
        hu hv
    · exact smoothingEdge_ne_of_ne hα' hβ' ha' ha' hτ'.le hτn'.le hne' hu hv
  have hzP : ∀ (r : Fin 2) (v : ℝ),
      (![smoothingEdge α β a τ, smoothingEdge (-α) (-β) a' τ'] r v).2.2 = 0 := by
    intro r v
    fin_cases r <;> exact smoothingEdge_apply_thd _ _ _ _ _
  have hzN : ∀ (r : Fin 2) (v : ℝ),
      (![smoothingEdge α β a (-τ), smoothingEdge (-α) (-β) a' (-τ')] r v).2.2 = 0 := by
    intro r v
    fin_cases r <;> exact smoothingEdge_apply_thd _ _ _ _ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, key, ?_⟩
  · intro r
    fin_cases r <;> exact contDiff_smoothingEdge _ _ _ _ h2
  · intro r
    fin_cases r <;> exact contDiff_smoothingEdge _ _ _ _ h2
  · intro r v hv
    fin_cases r
    · exact smoothingEdge_mem_cube hα hβ ha hτ hv
    · exact smoothingEdge_mem_cube hα' hβ' ha' hτ' hv
  · intro r v hv
    fin_cases r
    · exact smoothingEdge_mem_cube hα hβ ha hτn hv
    · exact smoothingEdge_mem_cube hα' hβ' ha' hτn' hv
  · intro r v hv
    fin_cases r
    · exact smoothingEdge_lt hα hβ ha hτ hv
    · exact smoothingEdge_lt hα' hβ' ha' hτ' hv
  · intro r v hv
    fin_cases r
    · exact smoothingEdge_lt hα hβ ha hτn hv
    · exact smoothingEdge_lt hα' hβ' ha' hτn' hv
  · intro r v hv
    fin_cases r
    · exact smoothingEdge_end hα hβ ha hτ hv
    · exact smoothingEdge_end hα' hβ' ha' hτ' hv
  · intro r v hv
    fin_cases r
    · exact smoothingEdge_end hα hβ ha hτn hv
    · exact smoothingEdge_end hα' hβ' ha' hτn' hv
  · intro r r' u v hu hv h
    have hu' : u ∈ Icc (0 : ℝ) 1 := by
      rcases hu with rfl | rfl <;> simp
    have hv' : v ∈ Icc (0 : ℝ) 1 := by
      rcases hv with rfl | rfl <;> simp
    have h' := Prod.mk.inj h
    refine key r r' u hu' v hv' (Prod.ext h'.1 (Prod.ext h'.2 ?_))
    rw [hzP, hzN]

end Skein
