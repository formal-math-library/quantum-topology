/-
The plane of a trisection: coordinates along the sides of the triangle.
-/
import Canon.Lemmas.Trisection.Proofs.Glued.Basic
import Canon.Lemmas.Trisection.SphereTrisection

/-!
# Coordinates in the plane of a trisection

Each side of the triangle has two coordinates: the height of a point above the side, and its place
along the side, which runs from `-1` to `1`.  In these coordinates the triangle, the sectors and
the half strips are given by linear inequalities.

## Main definitions and results

* `HandleCalculus.above`, `HandleCalculus.along`: the two coordinates.
* `HandleCalculus.stripPoint_above_along`: they determine the point.
* `HandleCalculus.above_add_one`: the coordinates of one side in terms of those along two sides.
* `HandleCalculus.mem_sector_iff_along`, `HandleCalculus.mem_triangle_iff_above`,
  `HandleCalculus.mem_halfStrip_iff_above`.
-/

open Set Metric Topology Function
open scoped Manifold ContDiff Real

noncomputable section

namespace HandleCalculus

open Trisection (polar sector halfDisc model)
open Trisection.SphereTrisection (startAngle side side_polar side_sum sin_cos_third)

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- The height of a point above the side `c` of the triangle. -/
def above (c : Fin 3) (w : E2) : ℝ :=
  inner ℝ w (polar 1 (2 * π * (c : ℝ) / 3)) - 1

/-- The place of a point along the side `c` of the triangle, which runs from `-1` to `1`. -/
def along (c : Fin 3) (w : E2) : ℝ :=
  inner ℝ w (polar 1 (2 * π * (c : ℝ) / 3 + π / 2)) / √3

theorem norm_polar_one (θ : ℝ) : ‖polar 1 θ‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp [polar]

theorem continuous_above (c : Fin 3) : Continuous (above c) := by
  unfold above
  fun_prop

theorem continuous_along (c : Fin 3) : Continuous (along c) := by
  unfold along
  fun_prop

theorem sqrt_three_mul_along (c : Fin 3) (w : E2) : √3 * along c w = side c w := by
  rw [along, mul_div_cancel₀ _ (by positivity)]
  simp [side, startAngle, polar, PiLp.inner_apply, Real.cos_add_pi_div_two,
    Real.sin_add_pi_div_two]

/-- The places along the three sides have sum zero. -/
theorem along_sum (c : Fin 3) (w : E2) : along c w + along (c + 1) w + along (c + 2) w = 0 := by
  have h : √3 * (along c w + along (c + 1) w + along (c + 2) w) = 0 := by
    rw [mul_add, mul_add, sqrt_three_mul_along, sqrt_three_mul_along, sqrt_three_mul_along,
      ← side_sum w]
    fin_cases c <;> simp <;> ring
  exact (mul_eq_zero.1 h).resolve_left (by positivity)

/-- The height above a side in terms of the places along it and the next. -/
theorem above_add_one (c : Fin 3) (w : E2) :
    above c w + 1 = -2 * along (c + 1) w - along c w := by
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  refine mul_left_cancel₀ (show √3 ≠ 0 by positivity) ?_
  rw [mul_sub, mul_left_comm, sqrt_three_mul_along, sqrt_three_mul_along, above, sub_add_cancel]
  obtain ⟨h1, h2, h4, h5⟩ := sin_cos_third
  rw [show (4 : ℝ) * π / 3 = 2 * π * 2 / 3 by ring] at h4 h5
  fin_cases c
  · simp [side, startAngle, polar, PiLp.inner_apply, h1, h2]
    ring
  · simp [side, startAngle, polar, PiLp.inner_apply, h1, h2, h4, h5]
    linear_combination (w 1 / 2) * h3
  · simp [side, startAngle, polar, PiLp.inner_apply, h4, h5]
    linear_combination (-(w 1) / 2) * h3

/-- The height above the next side. -/
theorem above_succ_add_one (c : Fin 3) (w : E2) :
    above (c + 1) w + 1 = 2 * along c w + along (c + 1) w := by
  have h := above_add_one (c + 1) w
  rw [show c + 1 + 1 = c + 2 by fin_cases c <;> rfl] at h
  linarith [along_sum c w]

/-- The height above the third side. -/
theorem above_add_two_add_one (c : Fin 3) (w : E2) :
    above (c + 2) w + 1 = along (c + 1) w - along c w := by
  have h := above_succ_add_one (c + 1) w
  rw [show c + 1 + 1 = c + 2 by fin_cases c <;> rfl] at h
  linarith [along_sum c w]

/-- The places along two sides determine the point. -/
theorem eq_of_along_eq {c : Fin 3} {v w : E2} (h : along c v = along c w)
    (h' : along (c + 1) v = along (c + 1) w) : v = w := by
  have hall : ∀ d, along d (v - w) = 0 := by
    have hsub : ∀ d, along d (v - w) = along d v - along d w := fun d => by
      rw [along, inner_sub_left, sub_div]
      rfl
    have h2 : along (c + 2) v = along (c + 2) w := by linarith [along_sum c v, along_sum c w]
    intro d
    rw [hsub, sub_eq_zero]
    fin_cases c <;> fin_cases d <;> first | exact h | exact h' | exact h2
  have hs : ∀ d, side d (v - w) = 0 := fun d => by rw [← sqrt_three_mul_along, hall, mul_zero]
  exact sub_eq_zero.1 ((Trisection.SphereTrisection.side_zero_iff _).1 ⟨hs 0, hs 1⟩)

theorem above_stripPoint (c : Fin 3) (s t : ℝ) : above c (stripPoint c s t) = s := by
  rw [above, stripPoint, inner_add_left]
  simp [polar, PiLp.inner_apply, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  linear_combination (1 + s) * Real.sin_sq_add_cos_sq (2 * π * (c : ℝ) / 3)

theorem along_stripPoint (c : Fin 3) (s t : ℝ) : along c (stripPoint c s t) = t := by
  rw [along, stripPoint, inner_add_left, div_eq_iff (by positivity)]
  simp [polar, PiLp.inner_apply, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  linear_combination t * √3 * Real.sin_sq_add_cos_sq (2 * π * (c : ℝ) / 3)

/-- **The two coordinates determine the point.** -/
theorem stripPoint_above_along (c : Fin 3) (w : E2) :
    stripPoint c (above c w) (along c w) = w := by
  refine eq_of_along_eq (c := c) (along_stripPoint c _ _) ?_
  linarith [above_add_one c w, above_add_one c (stripPoint c (above c w) (along c w)),
    above_stripPoint c (above c w) (along c w), along_stripPoint c (above c w) (along c w)]

theorem mem_sector_iff_along (c : Fin 3) (w : E2) :
    w ∈ sector c ↔ 0 ≤ along c w ∧ along (c + 1) w ≤ 0 := by
  have h3 : (0 : ℝ) < √3 := by positivity
  rw [Trisection.SphereTrisection.mem_sector_iff, ← sqrt_three_mul_along, ← sqrt_three_mul_along,
    mul_nonneg_iff_of_pos_left h3]
  exact and_congr_right' ⟨fun h => by nlinarith, fun h => by nlinarith⟩

theorem mem_triangle_iff_above (w : E2) : w ∈ triangle ↔ ∀ c, above c w ≤ 0 :=
  forall_congr' fun _ => sub_nonpos.symm

theorem mem_halfStrip_iff_above (c : Fin 3) (w : E2) :
    w ∈ halfStrip c ↔ 0 ≤ above c w ∧ |along c w| ≤ 1 := by
  refine and_congr sub_nonneg.symm ?_
  rw [along, abs_div, abs_of_pos (show 0 < √3 by positivity), div_le_one (by positivity)]

theorem above_add_smul_vertex (c : Fin 3) (w : E2) (r : ℝ) :
    above c (w + r • vertex c) = above c w + r := by
  have h : inner ℝ (vertex c) (polar 1 (2 * π * (c : ℝ) / 3)) = (1 : ℝ) := by
    have := Real.cos_sub (2 * π * (c : ℝ) / 3 + π / 3) (2 * π * (c : ℝ) / 3)
    rw [add_sub_cancel_left, Real.cos_pi_div_three] at this
    simp [vertex, polar, PiLp.inner_apply]
    linarith
  rw [above, inner_add_left, real_inner_smul_left, h, above]
  ring

theorem along_add_smul_vertex (c : Fin 3) (w : E2) (r : ℝ) :
    along c (w + r • vertex c) = along c w + r := by
  have h : inner ℝ (vertex c) (polar 1 (2 * π * (c : ℝ) / 3 + π / 2)) = √3 := by
    have := Real.cos_sub (2 * π * (c : ℝ) / 3 + π / 3) (2 * π * (c : ℝ) / 3 + π / 2)
    rw [show 2 * π * (c : ℝ) / 3 + π / 3 - (2 * π * (c : ℝ) / 3 + π / 2) = -(π / 6) by ring,
      Real.cos_neg, Real.cos_pi_div_six] at this
    simp only [vertex, polar, PiLp.inner_apply, Fin.sum_univ_two]
    simp
    linarith
  rw [along, inner_add_left, real_inner_smul_left, h, along, add_div,
    mul_div_cancel_right₀ _ (by positivity)]

theorem along_succ_add_smul_vertex (c : Fin 3) (w : E2) (r : ℝ) :
    along (c + 1) (w + r • vertex c) = along (c + 1) w - r := by
  linarith [above_add_one c w, above_add_one c (w + r • vertex c), above_add_smul_vertex c w r,
    along_add_smul_vertex c w r]

theorem above_succ_add_smul_vertex (c : Fin 3) (w : E2) (r : ℝ) :
    above (c + 1) (w + r • vertex c) = above (c + 1) w + r := by
  linarith [above_succ_add_one c w, above_succ_add_one c (w + r • vertex c),
    along_add_smul_vertex c w r, along_succ_add_smul_vertex c w r]

/-- A point of a half strip is in the sector on its side. -/
theorem stripPoint_mem_sector_iff_eq {c d : Fin 3} {s t : ℝ} (hs : 0 ≤ s)
    (ht : t ∈ Icc (-1 : ℝ) 1) :
    stripPoint c s t ∈ sector d ↔ (d = c ∧ 0 ≤ t) ∨ (d = c + 2 ∧ t ≤ 0) := by
  have h1 := above_stripPoint c s t
  have h2 := along_stripPoint c s t
  have a1 := above_add_one c (stripPoint c s t)
  have a4 := along_sum c (stripPoint c s t)
  obtain ⟨ht1, ht2⟩ := ht
  rw [mem_sector_iff_along]
  have hd : d = c ∨ d = c + 1 ∨ d = c + 2 := by
    clear * -
    revert c d
    decide
  have e1 : c + 1 + 1 = c + 2 := by
    clear * -
    revert c
    decide
  have e2 : c + 2 + 1 = c := by
    clear * -
    revert c
    decide
  have n1 : c + 1 ≠ c ∧ c + 2 ≠ c ∧ c + 1 ≠ c + 2 := by
    clear * -
    revert c
    decide
  rcases hd with rfl | rfl | rfl
  · refine ⟨fun h => .inl ⟨rfl, by linarith⟩, ?_⟩
    rintro (⟨-, h⟩ | ⟨h, -⟩)
    · constructor <;> linarith
    · exact absurd h.symm n1.2.1
  · rw [e1]
    refine ⟨fun h => ?_, ?_⟩
    · linarith
    · rintro (⟨h, -⟩ | ⟨h, -⟩)
      exacts [absurd h n1.1, absurd h n1.2.2]
  · rw [e2]
    refine ⟨fun h => .inr ⟨rfl, by linarith⟩, ?_⟩
    rintro (⟨h, -⟩ | ⟨-, h⟩)
    · exact absurd h n1.2.1
    · constructor <;> linarith

theorem abs_above_sub_le (c : Fin 3) (v w : E2) : |above c v - above c w| ≤ ‖v - w‖ := by
  have h := abs_real_inner_le_norm (v - w) (polar 1 (2 * π * (c : ℝ) / 3))
  rwa [norm_polar_one, mul_one, inner_sub_left, ← sub_sub_sub_cancel_right _ _ (1 : ℝ)] at h

theorem above_vertex (c : Fin 3) : above c (vertex c) = 0 ∧ above (c + 1) (vertex c) = 0 := by
  have h1 := above_add_smul_vertex c 0 1
  have h2 := above_succ_add_smul_vertex c 0 1
  rw [zero_add, one_smul] at h1 h2
  rw [h1, h2]
  simp [above]

/-- Near a vertex the places along its two sides are near the ends of these. -/
theorem near_vertex {c : Fin 3} {w : E2} (hw : w ∈ ball (vertex c) (1 / 2)) :
    |above c w| < 1 / 2 ∧ |above (c + 1) w| < 1 / 2 ∧ 1 / 2 < along c w ∧
      along (c + 1) w < -(1 / 2) := by
  rw [mem_ball, dist_eq_norm] at hw
  obtain ⟨h1, h2⟩ := above_vertex c
  have h3 := (abs_above_sub_le c w (vertex c)).trans_lt hw
  have h4 := (abs_above_sub_le (c + 1) w (vertex c)).trans_lt hw
  rw [h1, sub_zero] at h3
  rw [h2, sub_zero] at h4
  obtain ⟨h5, h6⟩ := abs_lt.1 h3
  obtain ⟨h7, h8⟩ := abs_lt.1 h4
  have a1 := above_add_one c w
  have a2 := above_succ_add_one c w
  exact ⟨h3, h4, by linarith, by linarith⟩

/-- Near a vertex the plane is one sector. -/
theorem mem_sector_iff_eq_of_near_vertex {c d : Fin 3} {w : E2}
    (hw : w ∈ ball (vertex c) (1 / 2)) : w ∈ sector d ↔ d = c := by
  obtain ⟨-, -, h1, h2⟩ := near_vertex hw
  have a4 := along_sum c w
  rw [mem_sector_iff_along]
  refine ⟨fun h => ?_, fun h => h ▸ ⟨by linarith, by linarith⟩⟩
  have hd : d = c ∨ d = c + 1 ∨ (d = c + 2 ∧ d + 1 = c) := by
    clear * -
    revert c d
    decide
  rcases hd with rfl | rfl | ⟨-, hd⟩
  · rfl
  · linarith [h.1]
  · linarith [hd ▸ h.2]

/-- Near a vertex the plane consists of the triangle, two half strips and a moved sector. -/
theorem cases_near_vertex {c : Fin 3} {w : E2} (hw : w ∈ ball (vertex c) (1 / 2)) :
    w ∈ triangle ∨ (∃ s t, 0 ≤ s ∧ s < 1 ∧ 0 < t ∧ t ≤ 1 ∧ stripPoint c s t = w) ∨
      (∃ s t, 0 ≤ s ∧ s < 1 ∧ -1 ≤ t ∧ t < 0 ∧ stripPoint (c + 1) s t = w) ∨
      ∃ r θ, 0 ≤ r ∧ r < 1 ∧ 0 ≤ θ ∧ θ ≤ π ∧
        vertex c + polar r (2 * π * (c : ℝ) / 3 + 2 * θ / 3) = w := by
  obtain ⟨h1, h2, h3, h4⟩ := near_vertex hw
  obtain ⟨h5, h6⟩ := abs_lt.1 h1
  obtain ⟨h7, h8⟩ := abs_lt.1 h2
  have a1 := above_add_one c w
  have a2 := above_succ_add_one c w
  have a3 := above_add_two_add_one c w
  by_cases hs : 0 ≤ above c w ∧ along c w ≤ 1
  · exact .inr (.inl ⟨_, _, hs.1, by linarith, by linarith, hs.2, stripPoint_above_along c w⟩)
  by_cases hs' : 0 ≤ above (c + 1) w ∧ -1 ≤ along (c + 1) w
  · exact .inr (.inr (.inl ⟨_, _, hs'.1, by linarith, hs'.2, by linarith,
      stripPoint_above_along (c + 1) w⟩))
  by_cases hv : w - vertex c ∈ sector c
  · obtain ⟨r, θ, hr, hθ, hθ', he⟩ := hv
    refine .inr (.inr (.inr ⟨r, (θ - 2 * π * (c : ℝ) / 3) * 3 / 2, hr, ?_, ?_, ?_, ?_⟩))
    · rw [mem_ball, dist_eq_norm, he] at hw
      have : ‖polar r θ‖ = r := by
        rw [show polar r θ = r • polar 1 θ by ext i; fin_cases i <;> simp [polar], norm_smul,
          norm_polar_one, mul_one, Real.norm_eq_abs, abs_of_nonneg hr]
      linarith
    · linarith
    · have : 2 * π * ((c : ℝ) + 1) / 3 = 2 * π * (c : ℝ) / 3 + 2 * π / 3 := by ring
      linarith
    · rw [show 2 * π * (c : ℝ) / 3 + 2 * ((θ - 2 * π * (c : ℝ) / 3) * 3 / 2) / 3 = θ by ring, ← he,
        add_sub_cancel]
  · left
    have e1 := along_add_smul_vertex c (w - vertex c) 1
    have e2 := along_succ_add_smul_vertex c (w - vertex c) 1
    rw [one_smul, sub_add_cancel] at e1 e2
    rw [mem_sector_iff_along] at hv
    rw [mem_triangle_iff_above]
    have hall : above c w ≤ 0 ∧ above (c + 1) w ≤ 0 ∧ above (c + 2) w ≤ 0 := by
      rw [not_and_or, not_le, not_le] at hs hs' hv
      refine ⟨?_, ?_, by linarith⟩ <;>
        rcases hs with hs | hs <;> rcases hs' with hs' | hs' <;> rcases hv with hv | hv <;>
          linarith
    intro d
    have hd : d = c ∨ d = c + 1 ∨ d = c + 2 := by
      clear * -
      revert c d
      decide
    rcases hd with rfl | rfl | rfl
    exacts [hall.1, hall.2.1, hall.2.2]

theorem isClosed_sector (c : Fin 3) : IsClosed (sector c) := by
  have : sector c = {w | 0 ≤ along c w} ∩ {w | along (c + 1) w ≤ 0} :=
    Set.ext fun w => mem_sector_iff_along c w
  rw [this]
  exact (isClosed_le continuous_const (continuous_along c)).inter
    (isClosed_le (continuous_along _) continuous_const)

theorem isCompact_triangle : IsCompact triangle := by
  have hcl : IsClosed triangle := by
    have : triangle = ⋂ c, {w | above c w ≤ 0} := by
      ext w
      rw [mem_iInter]
      exact mem_triangle_iff_above w
    rw [this]
    exact isClosed_iInter fun c => isClosed_le (continuous_above c) continuous_const
  have hc : Continuous fun p : ℝ × ℝ => stripPoint 0 p.1 p.2 := by
    have : ∀ α : ℝ, Continuous fun r => polar r α := fun α => by
      simp only [polar]
      fun_prop
    exact ((this _).comp (continuous_const.add continuous_fst)).add
      ((this _).comp (continuous_const.mul continuous_snd))
  refine (((isCompact_Icc (a := (-3 : ℝ)) (b := 0)).prod
    (isCompact_Icc (a := (-1 : ℝ)) (b := 1))).image hc).of_isClosed_subset hcl fun w hw => ?_
  rw [mem_triangle_iff_above] at hw
  have a1 := above_add_one 0 w
  have a2 := above_succ_add_one 0 w
  have a3 := above_add_two_add_one 0 w
  have h0 := hw 0
  have h1 := hw (0 + 1)
  have h2 := hw (0 + 2)
  exact ⟨(above 0 w, along 0 w), ⟨⟨by linarith, h0⟩, by constructor <;> linarith⟩,
    stripPoint_above_along 0 w⟩

/-- The boundary rays of the sector moved to a vertex are the ends of the half strips. -/
theorem vertex_add_polar (c : Fin 3) (r : ℝ) :
    vertex c + polar r (2 * π * (c : ℝ) / 3 + 2 * 0 / 3) = stripPoint c r 1 ∧
      vertex c + polar r (2 * π * (c : ℝ) / 3 + 2 * π / 3) = stripPoint (c + 1) r (-1) := by
  obtain ⟨e1, e2, -, -⟩ := sin_cos_third
  have h3 : (0 : ℝ) < √3 := by positivity
  have h33 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hv : ∀ v, vertex c + v = v + (1 : ℝ) • vertex c := fun v => by rw [one_smul, add_comm]
  have hs : ∀ t, √3 * along c (polar r (2 * π * (c : ℝ) / 3 + t)) = r * Real.sin t ∧
      √3 * along (c + 1) (polar r (2 * π * (c : ℝ) / 3 + t)) = r * Real.sin (t - 2 * π / 3) :=
    fun t => by
      rw [sqrt_three_mul_along, sqrt_three_mul_along]
      exact ⟨by rw [side_polar, startAngle, add_sub_cancel_left],
        Trisection.SphereTrisection.side_succ_polar c r t⟩
  constructor
  · obtain ⟨h1, h2⟩ := hs (2 * 0 / 3)
    set p := polar r (2 * π * (c : ℝ) / 3 + 2 * 0 / 3)
    have h1' : along c p = 0 := by
      refine (mul_eq_zero.1 (h1.trans ?_)).resolve_left h3.ne'
      norm_num
    have h2' : along (c + 1) p = -(r / 2) := by
      refine mul_left_cancel₀ h3.ne' (h2.trans ?_)
      rw [mul_zero, zero_div, zero_sub, Real.sin_neg, e1]
      ring
    rw [← stripPoint_above_along c (vertex c + p), hv, above_add_smul_vertex,
      along_add_smul_vertex, h1']
    have := above_add_one c p
    rw [show above c p + 1 = r by linarith, zero_add]
  · obtain ⟨h1, h2⟩ := hs (2 * π / 3)
    set p := polar r (2 * π * (c : ℝ) / 3 + 2 * π / 3)
    have h2' : along (c + 1) p = 0 := by
      refine (mul_eq_zero.1 (h2.trans ?_)).resolve_left h3.ne'
      rw [sub_self, Real.sin_zero, mul_zero]
    have h1' : along c p = r / 2 := by
      refine mul_left_cancel₀ h3.ne' (h1.trans ?_)
      rw [e1]
      ring
    rw [← stripPoint_above_along (c + 1) (vertex c + p), hv, above_succ_add_smul_vertex,
      along_succ_add_smul_vertex, h2']
    have := above_succ_add_one c p
    rw [show above (c + 1) p + 1 = r by linarith, zero_sub]

end HandleCalculus

end
