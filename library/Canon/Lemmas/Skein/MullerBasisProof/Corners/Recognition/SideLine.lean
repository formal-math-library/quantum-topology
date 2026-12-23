/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Surface.IdealRealization.BoundaryFan

/-!
# The lines of the boundary sides of a glued space of ideal triangles

Each side glued to no other side is an open interval of the boundary: it is parametrised by the
barycentric coordinate at its second vertex, different boundary sides are disjoint, and near one
of its points the boundary consists of points of this side only.

## Main definitions and statements

* `Surface.IdealRealization.sidePt side f k t`: the point at the parameter `t` of the side `k` of
  the triangle `f`.
* `Surface.IdealRealization.image_sidePt_mem_nhdsWithin_boundary`: the boundary near a point of a
  boundary side.
-/

open scoped Manifold Topology
open Set

noncomputable section

namespace Surface.IdealRealization

variable {F E : Type*} {side : F → Fin 3 → E}

/-- The point at the parameter `t` of the side `k` of the triangle `f`. -/
def sidePt (side : F → Fin 3 → E) (f : F) (k : Fin 3) (t : ℝ) : IdealRealization side :=
  mkOfPlane side f (sideAt k t)

theorem sidePt_eq_mk (f : F) (k : Fin 3) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    sidePt side f k t = mk side f ⟨sideAt k t, sideAt_mem k ht.1 ht.2⟩ :=
  mkOfPlane_of_mem f (sideAt_mem k ht.1 ht.2)

/-- A point of a triangle on its side `k` is the point of this side at its coordinate at the
second vertex. -/
theorem mk_eq_sidePt (f : F) {k : Fin 3} {x : idealTriangle} (hx : (x : Fin 3 → ℝ) (k + 2) = 0) :
    mk side f x = sidePt side f k ((x : Fin 3 → ℝ) (k + 1)) := by
  rw [sidePt, ← eq_sideAt x.2 hx, mkOfPlane_coe]

/-- The coordinate at the second vertex of a point of a side is a parameter of the side. -/
theorem coord_mem_Ioo {k : Fin 3} {x : idealTriangle} (hx : (x : Fin 3 → ℝ) (k + 2) = 0) :
    (x : Fin 3 → ℝ) (k + 1) ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨-, h1⟩ := idealTriangle_pos_of_side x.2 hx
  exact ⟨h1, idealTriangle_lt_one x.2 _⟩

/-- The side is parametrised continuously. -/
theorem continuousOn_sidePt (f : F) (k : Fin 3) :
    ContinuousOn (sidePt side f k) (Ioo 0 1) :=
  (continuousOn_mkOfPlane side f).comp (by
    refine continuousOn_pi.2 fun i => ?_
    rcases eq_or_eq_add_one_or_eq_add_two k i with rfl | rfl | rfl
    · simpa only [sideAt_self] using
        (show Continuous fun t : ℝ => 1 - t by fun_prop).continuousOn
    · simpa only [sideAt_add_one] using
        (show Continuous fun t : ℝ => t by fun_prop).continuousOn
    · simpa only [sideAt_add_two] using continuous_const.continuousOn)
    fun t ht => sideAt_mem k ht.1 ht.2

variable [hs : Fact (SideLeTwo side)]

/-- A boundary side lies in the boundary. -/
theorem sidePt_mem_boundary {f : F} {k : Fin 3} (hb : IsBoundarySide side f k) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) : sidePt side f k t ∈ (𝓡∂ 2).boundary (IdealRealization side) := by
  rw [sidePt_eq_mk f k ht, mk_mem_boundary_iff]
  exact ⟨k, sideAt_add_two k t, hb⟩

/-- A point of a triangle which is a point of a boundary side lies on this side of this
triangle, at the same parameter. -/
theorem eq_of_mk_eq_sidePt {f g : F} {k : Fin 3} (hb : IsBoundarySide side f k) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) {x : idealTriangle} (h : mk side g x = sidePt side f k t) :
    g = f ∧ (x : Fin 3 → ℝ) = sideAt k t := by
  rw [sidePt_eq_mk f k ht] at h
  rcases (mk_eq_mk_iff hs.out).1 h with ⟨rfl, rfl⟩ | ⟨i, l, hne, hil, -, hl, -, -⟩
  · exact ⟨rfl, rfl⟩
  · obtain rfl : l = k := side_unique (sideAt_mem k ht.1 ht.2) hl (sideAt_add_two k t)
    exact absurd (hb (g, i) hil) hne

/-- Different parameters or different boundary sides give different points. -/
theorem eq_of_sidePt_eq {f g : F} {k l : Fin 3} (hb : IsBoundarySide side f k)
    {t u : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hu : u ∈ Ioo (0 : ℝ) 1)
    (h : sidePt side g l u = sidePt side f k t) : (g, l) = (f, k) ∧ u = t := by
  rw [sidePt_eq_mk g l hu] at h
  obtain ⟨rfl, hx⟩ := eq_of_mk_eq_sidePt hb ht h
  have hx' : sideAt l u = sideAt k t := hx
  have e : l = k := side_unique (sideAt_mem k ht.1 ht.2) (by rw [← hx']; exact sideAt_add_two l u)
    (sideAt_add_two k t)
  subst e
  exact ⟨rfl, by rw [← sideAt_add_one l u, hx', sideAt_add_one]⟩

/-- **The boundary near a point of a boundary side.**  Near the point at the parameter `t` of a
boundary side, every boundary point is a point of this side at a parameter near `t`. -/
theorem image_sidePt_mem_nhdsWithin_boundary {f : F} {k : Fin 3} (hb : IsBoundarySide side f k)
    {a b t : ℝ} (ht : t ∈ Ioo a b) (h0 : 0 ≤ a) (h1 : b ≤ 1) :
    sidePt side f k '' Ioo a b ∈
      𝓝[(𝓡∂ 2).boundary (IdealRealization side)] (sidePt side f k t) := by
  have ht01 : t ∈ Ioo (0 : ℝ) 1 := ⟨h0.trans_lt ht.1, ht.2.trans_le h1⟩
  have hN : IsOpen (edgeNhd side (side f k) ∩
      edgeChartMap hs.out f k ⁻¹' {v | v 1 ∈ Ioo (-b) (-a)}) :=
    (continuousOn_edgeChartMap hs.out f k).isOpen_inter_preimage (isOpen_edgeNhd hs.out _)
      (isOpen_Ioo.preimage (by fun_prop))
  have hmem : sidePt side f k t ∈ edgeNhd side (side f k) ∩
      edgeChartMap hs.out f k ⁻¹' {v | v 1 ∈ Ioo (-b) (-a)} := by
    rw [sidePt_eq_mk f k ht01]
    have hn := nearSide_of_side (sideAt_mem k ht01.1 ht01.2) (sideAt_add_two k t)
    refine ⟨(mk_mem_edgeNhd_iff hs.out).2 ⟨k, hn, rfl⟩, ?_⟩
    rw [mem_preimage, edgeChartMap_mk, edgeChartFun_self (x := ⟨_, sideAt_mem k ht01.1 ht01.2⟩) hn,
      edgeShift_of_boundary hb, add_zero]
    show sideCoord k (sideAt k t) 1 ∈ Ioo (-b) (-a)
    rw [sideCoord_one, sideAt_add_one]
    exact ⟨neg_lt_neg ht.2, neg_lt_neg ht.1⟩
  refine mem_nhdsWithin.2 ⟨_, hN, hmem, ?_⟩
  rintro z ⟨⟨⟨g, x, j, rfl, hj, he⟩, hv⟩, hz⟩
  obtain ⟨i, hi, -⟩ := (mk_mem_boundary_iff g x).1 hz
  obtain rfl : i = j := (nearSide_of_side x.2 hi).unique hj
  have hgi : (g, i) = (f, k) := hb (g, i) he
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hgi
  rw [mem_preimage, edgeChartMap_mk, edgeChartFun_self hj, edgeShift_of_boundary hb,
    add_zero] at hv
  have hv' : -(x : Fin 3 → ℝ) (i + 1) ∈ Ioo (-b) (-a) := by
    have := hv
    simpa [sideCoord_one] using this
  exact ⟨(x : Fin 3 → ℝ) (i + 1), ⟨by linarith [hv'.2], by linarith [hv'.1]⟩,
    (mk_eq_sidePt g hi).symm⟩

omit hs in
/-- The first end of the arc of a circle around a vertex, on the side which leaves it. -/
theorem mk_fanPoint_zero (f : F) (k : Fin 3) {r : ℝ} (hr : 0 < r) (hr' : r < 1 / 4) :
    mk side f ⟨fanPoint r k 0, fanPoint_mem_idealTriangle hr hr' k ⟨le_rfl, zero_le_one⟩⟩ =
      sidePt side f k r := by
  have hx : fanPoint r k 0 (k + 2) = 0 := fanPoint_zero_add_two r k
  rw [mk_eq_sidePt f (x := ⟨_, fanPoint_mem_idealTriangle hr hr' k ⟨le_rfl, zero_le_one⟩⟩) hx]
  show sidePt side f k (fanPoint r k 0 (k + 1)) = _
  rw [fanPoint_add_one]
  simp

omit hs in
/-- The last end of the arc of a circle around a vertex, on the side which arrives at it. -/
theorem mk_fanPoint_one (f : F) (k : Fin 3) {r : ℝ} (hr : 0 < r) (hr' : r < 1 / 4) :
    mk side f ⟨fanPoint r k 1, fanPoint_mem_idealTriangle hr hr' k ⟨zero_le_one, le_rfl⟩⟩ =
      sidePt side f (k + 2) (1 - r) := by
  have h1 : k + 2 + 2 = k + 1 := (by decide : ∀ k : Fin 3, k + 2 + 2 = k + 1) k
  have h2 : k + 2 + 1 = k := (by decide : ∀ k : Fin 3, k + 2 + 1 = k) k
  have hx : fanPoint r k 1 (k + 2 + 2) = 0 := by rw [h1]; exact fanPoint_one_add_one r k
  rw [mk_eq_sidePt f (x := ⟨_, fanPoint_mem_idealTriangle hr hr' k ⟨zero_le_one, le_rfl⟩⟩) hx]
  show sidePt side f (k + 2) (fanPoint r k 1 (k + 2 + 1)) = _
  rw [h2, fanPoint_self, mul_one, Real.cos_pi_div_three, Real.sin_pi_div_three]
  congr 1
  have := sqrt_three_pos
  field_simp
  ring

end Surface.IdealRealization
