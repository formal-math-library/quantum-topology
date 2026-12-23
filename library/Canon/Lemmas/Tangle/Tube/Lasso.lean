/-
Lassos around the end points of a string link: circles in the top and in the bottom face.
-/
import Canon.Tangle.Longitude
import Canon.Lemmas.Topology.SquarePath
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Lassos around the end points of a string link

In the top face and in the bottom face of the box of a string link, a small circle around the
end point `p j` of the `j`-th string lies in the complement.  The lasso of radius `r` at the
distance `d` runs from the point at the distance `d` in front of the end point straight to the
circle of radius `r`, once around it, clockwise when seen from above (the sense of the meridian
loops), and straight back.  The end points of a parallel of the string are base points of such
lassos, one in the top and one in the bottom face.

## Main definitions

* `TangleB.facePoint x r z θ`: the point at the time `θ` of the horizontal circle of radius `r`
  around `(x, 0, z)`.
* `TangleB.IsStringLink.faceCircle`: the circle of radius `r` around an end point as a loop in the
  complement.
* `TangleB.IsStringLink.faceStem`: the straight path in a face between two points in front of an
  end point.
* `TangleB.IsStringLink.lasso`: the lasso.
* `TangleB.IsParallel.path`: a parallel as a path in the complement.

## Main statements

* `TangleB.IsStringLink.lasso_homotopic`: the class of the lasso does not depend on its radius.
-/

open Set unitInterval

open scoped Real

noncomputable section

namespace TangleB

/-- The point at the time `θ` of the horizontal circle of radius `r` around `(x, 0, z)`: the
circle starts at the point `(x, -r, z)` in front of its centre and runs clockwise when seen from
above. -/
def facePoint (x r z θ : ℝ) : ℝ × ℝ × ℝ :=
  (x - r * Real.sin (2 * π * θ), -(r * Real.cos (2 * π * θ)), z)

/-- At the time `0` the circle is at the point `(x, -r, z)` in front of its centre. -/
@[simp]
theorem facePoint_zero (x r z : ℝ) : facePoint x r z 0 = (x, -r, z) := by
  simp [facePoint]

/-- At the time `1` the circle is back at the point `(x, -r, z)` in front of its centre. -/
@[simp]
theorem facePoint_one (x r z : ℝ) : facePoint x r z 1 = (x, -r, z) := by
  simp [facePoint]

/-- The circle depends continuously on its radius and on the time. -/
theorem continuous_facePoint {X : Type*} [TopologicalSpace X] (x z : ℝ) {r θ : X → ℝ}
    (hr : Continuous r) (hθ : Continuous θ) :
    Continuous fun a => facePoint x (r a) z (θ a) := by
  unfold facePoint
  fun_prop

namespace IsStringLink

variable {n : ℕ} {p : Fin n → ℝ} {L : TangleB n 0} {j : Fin n}

/-- A point of the top face or of the bottom face of the box of a string link other than the end
points of the strings lies in the complement. -/
theorem mem_complement_face (hL : L.IsStringLink p) {q : ℝ × ℝ × ℝ}
    (hq : q ∈ Icc (0 : ℝ) L.width ×ˢ (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) L.height))
    (hz : q.2.2 = 0 ∨ q.2.2 = L.height) (hne : q.2.1 ≠ 0 ∨ ∀ l, q.1 ≠ p l) :
    q ∈ L.complement := by
  rcases hne with hne | hne
  · exact L.mem_complement_of_face hq (Or.inr ⟨hz, hne⟩)
  refine ⟨hq, ?_⟩
  rintro (hm | hm)
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hm
    obtain ⟨t, ht, rfl⟩ := hi
    rcases eq_or_lt_of_le ht.1 with h0 | h0
    · rw [← h0, (hL.2 i).1] at hne
      exact hne i rfl
    rcases eq_or_lt_of_le ht.2 with h1 | h1
    · rw [h1, (hL.2 i).2] at hne
      exact hne i rfl
    · have := L.arc_mem_openBox i t ⟨h0, h1⟩
      rcases hz with hz | hz
      · linarith [this.2.2.2.2.1]
      · linarith [this.2.2.2.2.2]
  · obtain ⟨j, -⟩ := mem_iUnion.1 hm
    exact j.elim0

/-- The radius of a circle around an end point that misses the other end points is less than a
half. -/
theorem lt_half_of_lt_gap (hL : L.IsStringLink p) (j : Fin n) {r : ℝ} (hrg : r < gap p j) :
    r < 1 / 2 := by
  have h := gap_le p j (x := 0) (Or.inl rfl)
  have hp := hL.point_mem j
  rw [zero_sub, abs_neg, abs_of_pos hp.1] at h
  linarith [hp.2]

/-- The radius of a circle around an end point that misses the other end points is at most `1`. -/
theorem le_one_of_lt_gap (hL : L.IsStringLink p) (j : Fin n) {r : ℝ} (hrg : r < gap p j) :
    r ≤ 1 :=
  (hL.lt_half_of_lt_gap j hrg).le.trans (by norm_num)

/-- The points of a small circle around an end point of a string link, in the top or in the
bottom face, lie in the complement. -/
theorem facePoint_mem_complement (hL : L.IsStringLink p) (j : Fin n) {r z : ℝ} (hr : 0 < r)
    (hrg : r < gap p j) (hz : z = 0 ∨ z = L.height) (θ : ℝ) :
    facePoint (p j) r z θ ∈ L.complement := by
  have hw : L.width = 1 := hL.1
  have hgl := hL.gap_lt_left j
  have hgr := hL.gap_lt_right j
  have hs := Real.sin_le_one (2 * π * θ)
  have hs' := Real.neg_one_le_sin (2 * π * θ)
  have hc := Real.cos_le_one (2 * π * θ)
  have hc' := Real.neg_one_le_cos (2 * π * θ)
  have hcs := Real.sin_sq_add_cos_sq (2 * π * θ)
  have hr1 := hL.lt_half_of_lt_gap j hrg
  refine hL.mem_complement_face ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ hz ?_
  · change 0 ≤ p j - r * Real.sin (2 * π * θ)
    nlinarith
  · change p j - r * Real.sin (2 * π * θ) ≤ L.width
    rw [hw]
    nlinarith
  · change -1 ≤ -(r * Real.cos (2 * π * θ))
    nlinarith
  · change -(r * Real.cos (2 * π * θ)) ≤ 1
    nlinarith
  · change z ∈ Icc 0 L.height
    rcases hz with rfl | rfl
    · exact ⟨le_refl _, L.height_pos.le⟩
    · exact ⟨L.height_pos.le, le_refl _⟩
  · by_cases h0 : Real.cos (2 * π * θ) = 0
    · right
      intro l hl
      change p j - r * Real.sin (2 * π * θ) = p l at hl
      rw [h0] at hcs
      have hprod : (Real.sin (2 * π * θ) - 1) * (Real.sin (2 * π * θ) + 1) = 0 := by
        nlinarith
      have habs : |p l - p j| = r := by
        rcases mul_eq_zero.1 hprod with h | h
        · have : p l - p j = -r := by
            rw [← hl, sub_eq_zero.1 h]
            ring
          rw [this, abs_neg, abs_of_pos hr]
        · have : p l - p j = r := by
            rw [← hl, eq_neg_of_add_eq_zero_left h]
            ring
          rw [this, abs_of_pos hr]
      by_cases hlj : l = j
      · rw [hlj, sub_self, abs_zero] at habs
        exact hr.ne habs
      · have := gap_le p j (x := p l) (Or.inr (Or.inr ⟨l, hlj, rfl⟩))
        rw [habs] at this
        linarith
    · left
      change -(r * Real.cos (2 * π * θ)) ≠ 0
      exact neg_ne_zero.2 (mul_ne_zero hr.ne' h0)

/-- The points in front of an end point of a string link, in the top or in the bottom face, lie
in the complement. -/
theorem frontPoint_mem_complement (hL : L.IsStringLink p) (j : Fin n) {d z : ℝ} (hd : 0 < d)
    (hd1 : d ≤ 1) (hz : z = 0 ∨ z = L.height) : ((p j, -d, z) : ℝ × ℝ × ℝ) ∈ L.complement := by
  have hw : L.width = 1 := hL.1
  have hp := hL.point_mem j
  refine L.mem_complement_of_face ⟨⟨hp.1.le, ?_⟩, ⟨?_, ?_⟩, ?_⟩ (Or.inr ⟨hz, ?_⟩)
  · change p j ≤ L.width
    rw [hw]
    exact hp.2.le
  · change -1 ≤ -d
    linarith
  · change -d ≤ 1
    linarith
  · change z ∈ Icc 0 L.height
    rcases hz with rfl | rfl
    · exact ⟨le_refl _, L.height_pos.le⟩
    · exact ⟨L.height_pos.le, le_refl _⟩
  · change -d ≠ 0
    exact neg_ne_zero.2 hd.ne'

/-- The segment between two points in front of an end point of a string link, in the top or in
the bottom face, lies in the complement. -/
theorem segPoint_front_mem_complement (hL : L.IsStringLink p) (j : Fin n) {d r z : ℝ}
    (hd : 0 < d) (hd1 : d ≤ 1) (hr : 0 < r) (hr1 : r ≤ 1) (hz : z = 0 ∨ z = L.height) (t : I) :
    segPoint (p j, -d, z) (p j, -r, z) t ∈ L.complement := by
  have h1 := hL.frontPoint_mem_complement j hd hd1 hz
  have h2 := hL.frontPoint_mem_complement j hr hr1 hz
  refine L.mem_complement_of_face (segPoint_mem_box h1.1 h2.1 t.2) (Or.inr ⟨?_, ?_⟩)
  · have : (segPoint (p j, -d, z) (p j, -r, z) t).2.2 = z := by
      change (1 - (t : ℝ)) * z + t * z = z
      ring
    rw [this]
    exact hz
  · change (1 - (t : ℝ)) * (-d) + t * (-r) ≠ 0
    have h3 := mul_le_mul_of_nonneg_left (min_le_left d r) (sub_nonneg.2 t.2.2)
    have h4 := mul_le_mul_of_nonneg_left (min_le_right d r) t.2.1
    have h5 := lt_min hd hr
    intro h
    linarith

/-- The circle of radius `r` around the end point of the `j`-th string of a string link in the
top face (`z = L.height`) or in the bottom face (`z = 0`), as a loop in the complement: it is
based at the point in front of the end point and runs clockwise when seen from above, as the
meridian loops do. -/
def faceCircle (hL : L.IsStringLink p) (j : Fin n) {r z : ℝ} (hr : 0 < r) (hrg : r < gap p j)
    (hz : z = 0 ∨ z = L.height) :
    Path (⟨(p j, -r, z), hL.frontPoint_mem_complement j hr (hL.le_one_of_lt_gap j hrg) hz⟩ :
        L.complement)
      ⟨(p j, -r, z), hL.frontPoint_mem_complement j hr (hL.le_one_of_lt_gap j hrg) hz⟩ where
  toFun θ := ⟨facePoint (p j) r z θ, hL.facePoint_mem_complement j hr hrg hz θ⟩
  continuous_toFun :=
    (continuous_facePoint (p j) z continuous_const continuous_subtype_val).subtype_mk _
  source' := Subtype.ext (by simp)
  target' := Subtype.ext (by simp)

/-- The straight path, in the top or in the bottom face, from the point at the distance `d` in
front of the end point of the `j`-th string to the point at the distance `r` in front of it. -/
def faceStem (hL : L.IsStringLink p) (j : Fin n) {d r z : ℝ} (hd : 0 < d) (hd1 : d ≤ 1)
    (hr : 0 < r) (hr1 : r ≤ 1) (hz : z = 0 ∨ z = L.height) :
    Path (⟨(p j, -d, z), hL.frontPoint_mem_complement j hd hd1 hz⟩ : L.complement)
      ⟨(p j, -r, z), hL.frontPoint_mem_complement j hr hr1 hz⟩ :=
  segPath (p j, -d, z) (p j, -r, z) (hL.segPoint_front_mem_complement j hd hd1 hr hr1 hz)

/-- The lasso of radius `r` around the end point of the `j`-th string of a string link in the top
face (`z = L.height`) or in the bottom face (`z = 0`), based at the point at the distance `d` in
front of the end point: straight to the circle of radius `r`, once around it clockwise, and
straight back. -/
def lasso (hL : L.IsStringLink p) (j : Fin n) {d r z : ℝ} (hd : 0 < d) (hd1 : d ≤ 1)
    (hr : 0 < r) (hrg : r < gap p j) (hz : z = 0 ∨ z = L.height) :
    Path (⟨(p j, -d, z), hL.frontPoint_mem_complement j hd hd1 hz⟩ : L.complement)
      ⟨(p j, -d, z), hL.frontPoint_mem_complement j hd hd1 hz⟩ :=
  (hL.faceStem j hd hd1 hr (hL.le_one_of_lt_gap j hrg) hz).trans
    ((hL.faceCircle j hr hrg hz).trans
      (hL.faceStem j hd hd1 hr (hL.le_one_of_lt_gap j hrg) hz).symm)

/-- The lasso depends on its radius only through the value of the radius. -/
theorem lasso_congr (hL : L.IsStringLink p) (j : Fin n) {d r r' z : ℝ} (hd : 0 < d) (hd1 : d ≤ 1)
    (hr : 0 < r) (hrg : r < gap p j) (hr' : 0 < r') (hrg' : r' < gap p j)
    (hz : z = 0 ∨ z = L.height) (h : r = r') :
    hL.lasso j hd hd1 hr hrg hz = hL.lasso j hd hd1 hr' hrg' hz := by
  subst h
  rfl

/-- **The class of a lasso does not depend on its radius.**  Two lassos around one end point of a
string link, in one face and with one base point, are homotopic in the complement. -/
theorem lasso_homotopic (hL : L.IsStringLink p) (j : Fin n) {d r r' z : ℝ} (hd : 0 < d)
    (hd1 : d ≤ 1) (hr : 0 < r) (hrg : r < gap p j) (hr' : 0 < r') (hrg' : r' < gap p j)
    (hz : z = 0 ∨ z = L.height) :
    (hL.lasso j hd hd1 hr hrg hz).Homotopic (hL.lasso j hd hd1 hr' hrg' hz) := by
  have hρ : ∀ u : I, 0 < (1 - (u : ℝ)) * r + u * r' := fun u => by
    have h3 := mul_le_mul_of_nonneg_left (min_le_left r r') (sub_nonneg.2 u.2.2)
    have h4 := mul_le_mul_of_nonneg_left (min_le_right r r') u.2.1
    have h5 := lt_min hr hr'
    linarith
  have hρg : ∀ u : I, (1 - (u : ℝ)) * r + u * r' < gap p j := fun u => by
    have h3 := mul_le_mul_of_nonneg_left (le_max_left r r') (sub_nonneg.2 u.2.2)
    have h4 := mul_le_mul_of_nonneg_left (le_max_right r r') u.2.1
    have h5 := max_lt hrg hrg'
    linarith
  have hρ1 : ∀ u : I, (1 - (u : ℝ)) * r + u * r' ≤ 1 := fun u => hL.le_one_of_lt_gap j (hρg u)
  have hstem : Continuous ↿(fun u : I => hL.faceStem j hd hd1 (hρ u) (hρ1 u) hz) := by
    refine Continuous.subtype_mk ?_ _
    unfold segPoint
    fun_prop
  have hcirc : Continuous ↿(fun u : I => hL.faceCircle j (hρ u) (hρg u) hz) := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_facePoint (p j) z (by fun_prop) (by fun_prop)
  have hfam : Continuous ↿(fun u : I => hL.lasso j hd hd1 (hρ u) (hρg u) hz) :=
    Path.trans_continuous_family _ hstem _
      (Path.trans_continuous_family _ hcirc _ (Path.symm_continuous_family _ hstem))
  have h := Path.Homotopic.of_continuous_family
    (fun u : I => hL.lasso j hd hd1 (hρ u) (hρg u) hz) hfam 0 1
  rw [hL.lasso_congr j hd hd1 (hρ 0) (hρg 0) hr hrg hz (by simp),
    hL.lasso_congr j hd hd1 (hρ 1) (hρg 1) hr' hrg' hz (by simp)] at h
  exact h

end IsStringLink

namespace IsParallel

variable {n : ℕ} {p : Fin n → ℝ} {L : TangleB n 0} {j : Fin n} {d : ℝ} {c : C(I, ℝ × ℝ × ℝ)}

/-- A parallel of a string of a string link as a path in the complement, from the point in
front of the top end of the string to the point in front of its bottom end. -/
def path (hc : L.IsParallel p j d c) :
    Path (⟨(p j, -d, L.height), hc.apply_zero ▸ hc.mem_complement 0⟩ : L.complement)
      ⟨(p j, -d, 0), hc.apply_one ▸ hc.mem_complement 1⟩ where
  toFun t := ⟨c t, hc.mem_complement t⟩
  continuous_toFun := by fun_prop
  source' := Subtype.ext hc.apply_zero
  target' := Subtype.ext hc.apply_one

end IsParallel

end TangleB
