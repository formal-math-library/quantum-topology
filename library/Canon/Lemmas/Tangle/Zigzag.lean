/-
The zigzag relation of tangles: a cap and a cup joined into a zigzag form a tangle that is
isotopic with free ends to one vertical strand (Turaev's moves `T4` and `T4'` of
Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev knot invariants, §1.7.7).
-/
import Canon.Lemmas.Tangle.ElementaryWords
import Canon.Lemmas.Tangle.CarrierReparam

/-!
# The zigzag relation

A zigzag is the arc obtained by putting a cap with a vertical strand next to it on top of a
vertical strand with a cup next to it, so that the strand, the cap, the cup and the other strand
are run through one after the other.  This file draws it by a closed formula, shows that the
resulting tangle is such a product, and straightens it.

## Main definitions

* `TangleB.Curve.zigzag a d`: the zigzag from `(a, 0, 0)` to `(a + 2 * d, 0, 2)`, made of the
  arches of `TangleB.Curve.bendArc`.
* `TangleB.Curve.slant p q h`: the straight segment from `(p, 0, 0)` to `(q, 0, h)`.
* `TangleB.zigzagStrand`, `TangleB.slantStrand`: the tangles of one zigzag and of one straight
  strand, directed upwards or downwards; `TangleB.zigzagRight` and `TangleB.zigzagLeft` are the
  zigzags in the box of width `3` that start at the lower left and at the lower right.

## Main results

* `TangleB.slantStrand_fixedEndIsotopic_zigzagStrand`: a zigzag is fixed-end isotopic to the
  straight strand between its end points; the isotopy moves every point along a straight
  segment.
* `TangleB.slantStrand_freeEndIsotopic`: two straight strands with the same direction are isotopic
  with free ends.
* `TangleB.isProduct_zigzagRight`, `TangleB.isProduct_zigzagLeft`: the two zigzags are the products
  `(cap ⊗ strand) · (strand ⊗ cup)` and `(strand ⊗ cap) · (cup ⊗ strand)`.
* `TangleB.freeEndIsotopic_strands_of_isProduct_cap_cup`,
  `TangleB.freeEndIsotopic_strands_of_isProduct_cup_cap`: every such product is isotopic with free
  ends to one vertical strand.
-/

open Set
open scoped ContDiff

namespace TangleB

namespace Curve

/-! ### The zigzag -/

/-- The zigzag in the plane `y = 0` from `(a, 0, 0)` to `(a + 2 * d, 0, 2)`: it rises over `a`
to the height `1`, passes over an arch above that height to the point over `a + d`, descends
there, passes under an arch below the height `1` to the point over `a + 2 * d`, and rises there
to the height `2`. -/
noncomputable def zigzag (a d : ℝ) (t : ℝ) : ℝ × ℝ × ℝ :=
  (a + d * (smoothStep (4 * t - 1) + smoothStep (4 * t - 2)), 0,
    4 * t + (3 - 8 * t) * smoothStep (4 * t - 1) + (8 * t - 5) * smoothStep (4 * t - 2))

/-- The zigzag is smooth. -/
theorem zigzag_contDiff (a d : ℝ) : ContDiff ℝ ∞ (zigzag a d) := by
  have h1 : ContDiff ℝ ∞ fun t : ℝ => smoothStep (4 * t - 1) :=
    smoothStep_contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have h2 : ContDiff ℝ ∞ fun t : ℝ => smoothStep (4 * t - 2) :=
    smoothStep_contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  unfold zigzag
  fun_prop

/-- Up to the parameter `7/12` the zigzag is its first strand followed by the arch above the
height `1`, run at four times the speed. -/
theorem zigzag_of_le (a d : ℝ) {t : ℝ} (h : t ≤ 7 / 12) :
    zigzag a d t = bendArc a d false (4 * t - 1) + (0, 0, 1) := by
  have h2 : smoothStep (4 * t - 2) = 0 := smoothStep_of_le (by linarith)
  simp only [zigzag, bendArc, smoothHump, h2, add_zero, mul_zero, Bool.false_eq_true, if_false,
    Prod.mk_add_mk, Prod.mk.injEq]
  refine ⟨trivial, trivial, by ring⟩

/-- From the parameter `5/12` on the zigzag is the arch below the height `1` followed by its last
strand, run at four times the speed. -/
theorem zigzag_of_ge (a d : ℝ) {t : ℝ} (h : 5 / 12 ≤ t) :
    zigzag a d t = bendArc (a + d) d true (4 * t - 2) := by
  have h1 : smoothStep (4 * t - 1) = 1 := smoothStep_of_ge (by linarith)
  simp only [zigzag, bendArc, smoothHump, h1, if_true, Prod.mk.injEq]
  refine ⟨by ring, trivial, by ring⟩

/-- Up to the parameter `1/3` the zigzag rises along the vertical line over `a`. -/
theorem zigzag_of_le_third (a d : ℝ) {t : ℝ} (h : t ≤ 1 / 3) : zigzag a d t = (a, 0, 4 * t) := by
  have h1 : smoothStep (4 * t - 1) = 0 := smoothStep_of_le (by linarith)
  have h2 : smoothStep (4 * t - 2) = 0 := smoothStep_of_le (by linarith)
  simp [zigzag, h1, h2]

/-- From the parameter `2/3` on the zigzag rises along the vertical line over `a + 2 * d`. -/
theorem zigzag_of_ge_two_thirds (a d : ℝ) {t : ℝ} (h : 2 / 3 ≤ t) :
    zigzag a d t = (a + 2 * d, 0, 4 * t - 2) := by
  have h1 : smoothStep (4 * t - 1) = 1 := smoothStep_of_ge (by linarith)
  have h2 : smoothStep (4 * t - 2) = 1 := smoothStep_of_ge (by linarith)
  simp only [zigzag, h1, h2, Prod.mk.injEq]
  refine ⟨by ring, trivial, by ring⟩

/-- The initial point of the zigzag. -/
theorem zigzag_zero (a d : ℝ) : zigzag a d 0 = (a, 0, 0) := by
  rw [zigzag_of_le_third a d (by norm_num)]; simp

/-- The final point of the zigzag. -/
theorem zigzag_one (a d : ℝ) : zigzag a d 1 = (a + 2 * d, 0, 2) := by
  rw [zigzag_of_ge_two_thirds a d (by norm_num)]; norm_num

/-- The velocity of a curve run at the affine time `m * t + b` and translated. -/
theorem deriv_comp_affine_add (γ : ℝ → ℝ × ℝ × ℝ) (m b : ℝ) (v : ℝ × ℝ × ℝ) (t : ℝ) :
    deriv (fun u => γ (m * u + b) + v) t = m • deriv γ (m * t + b) := by
  rw [deriv_add_const]
  have h1 : deriv (fun u => γ (m * u + b)) t = m • deriv (fun u => γ (u + b)) (m * t) :=
    deriv_comp_mul_left m (fun u => γ (u + b)) t
  rw [h1, deriv_comp_add_const]

/-- Before the parameter `7/12` the velocity of the zigzag is four times that of its first
arch. -/
theorem deriv_zigzag_of_lt (a d : ℝ) {t : ℝ} (h : t < 7 / 12) :
    deriv (zigzag a d) t = (4 : ℝ) • deriv (bendArc a d false) (4 * t + -1) := by
  rw [← deriv_comp_affine_add (bendArc a d false) 4 (-1) (0, 0, 1) t]
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [Iio_mem_nhds h] with s hs
  rw [zigzag_of_le a d (le_of_lt hs), sub_eq_add_neg]

/-- After the parameter `5/12` the velocity of the zigzag is four times that of its second
arch. -/
theorem deriv_zigzag_of_gt (a d : ℝ) {t : ℝ} (h : 5 / 12 < t) :
    deriv (zigzag a d) t = (4 : ℝ) • deriv (bendArc (a + d) d true) (4 * t + -2) := by
  have e := deriv_comp_affine_add (bendArc (a + d) d true) 4 (-2) 0 t
  rw [← e]
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [Ioi_mem_nhds h] with s hs
  rw [zigzag_of_ge a d (le_of_lt hs), sub_eq_add_neg, add_zero]

/-- A zigzag of non-zero span has non-zero velocity. -/
theorem zigzag_deriv_ne_zero (a : ℝ) {d : ℝ} (hd : d ≠ 0) (t : ℝ) : deriv (zigzag a d) t ≠ 0 := by
  rcases lt_or_ge t (1 / 2) with h | h
  · rw [deriv_zigzag_of_lt a d (by linarith)]
    exact smul_ne_zero (by norm_num) (bendArc_deriv_ne_zero a hd false _)
  · rw [deriv_zigzag_of_gt a d (by linarith)]
    exact smul_ne_zero (by norm_num) (bendArc_deriv_ne_zero (a + d) hd true _)

/-- A zigzag of non-zero span is injective. -/
theorem zigzag_injective (a : ℝ) {d : ℝ} (hd : d ≠ 0) (s t : ℝ)
    (h : zigzag a d s = zigzag a d t) : s = t := by
  wlog hst : s ≤ t generalizing s t
  · exact (this t s h.symm (le_of_not_ge hst)).symm
  have hx : a + d * (smoothStep (4 * s - 1) + smoothStep (4 * s - 2)) =
      a + d * (smoothStep (4 * t - 1) + smoothStep (4 * t - 2)) :=
    congrArg (fun p : ℝ × ℝ × ℝ => p.1) h
  have hz : 4 * s + (3 - 8 * s) * smoothStep (4 * s - 1) + (8 * s - 5) * smoothStep (4 * s - 2) =
      4 * t + (3 - 8 * t) * smoothStep (4 * t - 1) + (8 * t - 5) * smoothStep (4 * t - 2) :=
    congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h
  have hsum : smoothStep (4 * s - 1) + smoothStep (4 * s - 2) =
      smoothStep (4 * t - 1) + smoothStep (4 * t - 2) := mul_left_cancel₀ hd (by linarith)
  have m1 : smoothStep (4 * s - 1) ≤ smoothStep (4 * t - 1) := smoothStep_monotone (by linarith)
  have m2 : smoothStep (4 * s - 2) ≤ smoothStep (4 * t - 2) := smoothStep_monotone (by linarith)
  have e1 : smoothStep (4 * s - 1) = smoothStep (4 * t - 1) := by linarith
  have e2 : smoothStep (4 * s - 2) = smoothStep (4 * t - 2) := by linarith
  rw [e1, e2] at hz
  have key : (s - t) * (1 - 2 * smoothStep (4 * t - 1) + 2 * smoothStep (4 * t - 2)) = 0 := by
    linear_combination hz / 4
  rcases mul_eq_zero.1 key with h0 | h0
  · linarith
  by_cases hc : smoothStep (4 * t - 2) = 0
  · have h12 : smoothStep (4 * t - 1) = 1 / 2 := by linarith
    have a1 := smoothStep_eq_half_iff.1 h12
    have a2 := smoothStep_eq_half_iff.1 (e1.trans h12)
    linarith
  · have hgt : 1 / 3 < 4 * t - 2 := by
      by_contra hle
      exact hc (smoothStep_of_le (not_lt.1 hle))
    have h11 : smoothStep (4 * t - 1) = 1 := smoothStep_of_ge (by linarith)
    have h12 : smoothStep (4 * t - 2) = 1 / 2 := by linarith
    have a1 := smoothStep_eq_half_iff.1 h12
    have a2 := smoothStep_eq_half_iff.1 (e2.trans h12)
    linarith

/-- The hump is nonnegative on `[0, 1]`. -/
theorem smoothHump_nonneg {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : 0 ≤ smoothHump t := by
  rw [smoothHump_eq]
  exact add_nonneg (mul_nonneg h0 (by linarith [smoothStep_le_one t]))
    (mul_nonneg (by linarith) (smoothStep_nonneg t))

/-- The hump is at most `1/2`. -/
theorem smoothHump_le_half (t : ℝ) : smoothHump t ≤ 1 / 2 := by
  rcases eq_or_ne t (1 / 2) with rfl | h
  · exact smoothHump_half.le
  · exact (smoothHump_lt_half h).le

/-- Between its end points the zigzag lies strictly between the heights `0` and `2`. -/
theorem zigzag_height_mem (a d : ℝ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    0 < (zigzag a d t).2.2 ∧ (zigzag a d t).2.2 < 2 := by
  rcases le_total t (1 / 3) with h | h
  · rw [zigzag_of_le_third a d h]
    exact ⟨by show 0 < 4 * t; linarith [ht.1], by show 4 * t < 2; linarith⟩
  rcases le_total t (1 / 2) with h' | h'
  · rw [zigzag_of_le a d (by linarith)]
    have n := smoothHump_nonneg (t := 4 * t - 1) (by linarith) (by linarith)
    have m := smoothHump_le_half (4 * t - 1)
    have e : (bendArc a d false (4 * t - 1) + (0, 0, 1)).2.2 = smoothHump (4 * t - 1) + 1 := by
      simp [bendArc]
    rw [e]
    constructor <;> linarith
  rcases le_total t (2 / 3) with h'' | h''
  · rw [zigzag_of_ge a d (by linarith)]
    have n := smoothHump_nonneg (t := 4 * t - 2) (by linarith) (by linarith)
    have m := smoothHump_le_half (4 * t - 2)
    have e : (bendArc (a + d) d true (4 * t - 2)).2.2 = 1 - smoothHump (4 * t - 2) := by
      simp [bendArc]
    rw [e]
    constructor <;> linarith
  · rw [zigzag_of_ge_two_thirds a d h'']
    exact ⟨by show 0 < 4 * t - 2; linarith, by show 4 * t - 2 < 2; linarith [ht.2]⟩

/-- The zigzag lies over the segment between `a` and `a + 2 * d`. -/
theorem zigzag_fst_mem {a d l u : ℝ} (ha : l < a) (hau : a < u) (hb : l < a + 2 * d)
    (hbu : a + 2 * d < u) (t : ℝ) : l < (zigzag a d t).1 ∧ (zigzag a d t).1 < u := by
  have n1 := smoothStep_nonneg (4 * t - 1)
  have n2 := smoothStep_nonneg (4 * t - 2)
  have m1 := smoothStep_le_one (4 * t - 1)
  have m2 := smoothStep_le_one (4 * t - 2)
  have e : a + d * (smoothStep (4 * t - 1) + smoothStep (4 * t - 2)) =
      a + 2 * d * ((smoothStep (4 * t - 1) + smoothStep (4 * t - 2)) / 2) := by ring
  show l < a + d * (smoothStep (4 * t - 1) + smoothStep (4 * t - 2)) ∧
    a + d * (smoothStep (4 * t - 1) + smoothStep (4 * t - 2)) < u
  rw [e]
  exact add_mul_mem_Ioo ha hau hb hbu (by linarith) (by linarith)

/-- Between its end points a zigzag stays in the open box of width `w` and height `2`, when its
two end points lie over points strictly between `0` and `w`. -/
theorem zigzag_mem_box {a d w : ℝ} (ha : a ∈ Ioo 0 w) (hb : a + 2 * d ∈ Ioo 0 w) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    0 < (zigzag a d t).1 ∧ (zigzag a d t).1 < w ∧ -1 < (zigzag a d t).2.1 ∧
      (zigzag a d t).2.1 < 1 ∧ 0 < (zigzag a d t).2.2 ∧ (zigzag a d t).2.2 < 2 := by
  have hx := zigzag_fst_mem ha.1 ha.2 hb.1 hb.2 t
  have hz := zigzag_height_mem a d ht
  exact ⟨hx.1, hx.2, by norm_num [zigzag], by norm_num [zigzag], hz.1, hz.2⟩

/-- The two end points of a zigzag lie on the lines `y = 0` of the bottom and top faces of the
box of width `w` and height `2`, when they lie over points strictly between `0` and `w`. -/
theorem zigzag_mem_ends {a d w : ℝ} (ha : a ∈ Ioo 0 w) (hb : a + 2 * d ∈ Ioo 0 w) {t : ℝ}
    (ht : t = 0 ∨ t = 1) :
    0 < (zigzag a d t).1 ∧ (zigzag a d t).1 < w ∧ (zigzag a d t).2.1 = 0 ∧
      ((zigzag a d t).2.2 = 0 ∨ (zigzag a d t).2.2 = 2) := by
  rcases ht with rfl | rfl
  · rw [zigzag_zero]; exact ⟨ha.1, ha.2, rfl, Or.inl rfl⟩
  · rw [zigzag_one]; exact ⟨hb.1, hb.2, rfl, Or.inr rfl⟩

/-! ### Straight strands -/

/-- The straight segment in the plane `y = 0` from `(p, 0, 0)` to `(q, 0, h)`. -/
def slant (p q h : ℝ) (t : ℝ) : ℝ × ℝ × ℝ :=
  (p + (q - p) * t, 0, h * t)

/-- A straight segment is smooth, jointly in its two feet and its parameter. -/
theorem slant_contDiff_of {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p q τ : E → ℝ}
    (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q) (hτ : ContDiff ℝ ∞ τ) (h : ℝ) :
    ContDiff ℝ ∞ fun x => slant (p x) (q x) h (τ x) := by
  unfold slant
  fun_prop

/-- A straight segment is smooth. -/
theorem slant_contDiff (p q h : ℝ) : ContDiff ℝ ∞ (slant p q h) :=
  slant_contDiff_of contDiff_const contDiff_const contDiff_id h

/-- The velocity of a straight segment. -/
theorem slant_hasDerivAt (p q h t : ℝ) : HasDerivAt (slant p q h) (q - p, 0, h) t := by
  have h1 : HasDerivAt (fun t : ℝ => p + (q - p) * t) (q - p) t := by
    simpa using ((hasDerivAt_id t).const_mul (q - p)).const_add p
  have h3 : HasDerivAt (fun t : ℝ => h * t) h t := by
    simpa using (hasDerivAt_id t).const_mul h
  exact h1.prodMk ((hasDerivAt_const t (0 : ℝ)).prodMk h3)

/-- A straight segment of non-zero height has non-zero velocity. -/
theorem slant_deriv_ne_zero (p q : ℝ) {h : ℝ} (hh : h ≠ 0) (t : ℝ) :
    deriv (slant p q h) t ≠ 0 := by
  rw [(slant_hasDerivAt p q h t).deriv]
  intro h0
  exact hh (congrArg (fun v : ℝ × ℝ × ℝ => v.2.2) h0)

/-- A straight segment of non-zero height is injective. -/
theorem slant_injective (p q : ℝ) {h : ℝ} (hh : h ≠ 0) (s t : ℝ)
    (e : slant p q h s = slant p q h t) : s = t :=
  mul_left_cancel₀ hh (congrArg (fun v : ℝ × ℝ × ℝ => v.2.2) e)

/-- Between its end points a straight segment stays in the open box of width `w` and height
`h`, when both feet lie strictly between `0` and `w`. -/
theorem slant_mem_box {p q w h : ℝ} (hh : 0 < h) (hp : p ∈ Ioo 0 w) (hq : q ∈ Ioo 0 w) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    0 < (slant p q h t).1 ∧ (slant p q h t).1 < w ∧ -1 < (slant p q h t).2.1 ∧
      (slant p q h t).2.1 < 1 ∧ 0 < (slant p q h t).2.2 ∧ (slant p q h t).2.2 < h := by
  have hx := add_mul_mem_Ioo (a := p) (d := q - p) hp.1 hp.2 (by linarith [hq.1])
    (by linarith [hq.2]) ht.1.le ht.2.le
  exact ⟨hx.1, hx.2, by norm_num [slant], by norm_num [slant], mul_pos hh ht.1,
    by show h * t < h; nlinarith [ht.2]⟩

/-- The two end points of a straight segment lie on the lines `y = 0` of the bottom and top
faces of the box of width `w` and height `h`, when both feet lie strictly between `0` and `w`. -/
theorem slant_mem_ends {p q w : ℝ} (h : ℝ) (hp : p ∈ Ioo 0 w) (hq : q ∈ Ioo 0 w) {t : ℝ}
    (ht : t = 0 ∨ t = 1) :
    0 < (slant p q h t).1 ∧ (slant p q h t).1 < w ∧ (slant p q h t).2.1 = 0 ∧
      ((slant p q h t).2.2 = 0 ∨ (slant p q h t).2.2 = h) := by
  rcases ht with rfl | rfl
  · exact ⟨by simpa [slant] using hp.1, by simpa [slant] using hp.2, rfl, Or.inl (by simp [slant])⟩
  · exact ⟨by simpa [slant] using hq.1, by simpa [slant] using hq.2, rfl, Or.inr (by simp [slant])⟩

/-! ### The straight-line path from a straight strand to a zigzag -/

/-- The `x`-coordinate of the velocity of a zigzag is `d` times a nonnegative number. -/
theorem exists_deriv_zigzag_fst (a d t : ℝ) :
    ∃ c : ℝ, 0 ≤ c ∧ HasDerivAt (fun u => (zigzag a d u).1) (d * c) t := by
  have hin : ∀ b : ℝ, HasDerivAt (fun u : ℝ => 4 * u - b) 4 t := fun b => by
    simpa using ((hasDerivAt_id t).const_mul 4).sub_const b
  have h1 : HasDerivAt (smoothStep ∘ fun u : ℝ => 4 * u - 1)
      (deriv smoothStep (4 * t - 1) * 4) t :=
    (smoothStep_differentiableAt (4 * t - 1)).hasDerivAt.comp t (hin 1)
  have h2 : HasDerivAt (smoothStep ∘ fun u : ℝ => 4 * u - 2)
      (deriv smoothStep (4 * t - 2) * 4) t :=
    (smoothStep_differentiableAt (4 * t - 2)).hasDerivAt.comp t (hin 2)
  exact ⟨deriv smoothStep (4 * t - 1) * 4 + deriv smoothStep (4 * t - 2) * 4,
    add_nonneg (mul_nonneg (deriv_smoothStep_nonneg _) (by norm_num))
      (mul_nonneg (deriv_smoothStep_nonneg _) (by norm_num)),
    ((h1.add h2).const_mul d).const_add a⟩

/-- Every stage of the straight-line path from the straight strand between the end points of a
zigzag to that zigzag has non-zero velocity. -/
theorem pushPath_slant_zigzag_deriv_ne_zero (a : ℝ) {d : ℝ} (hd : d ≠ 0) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    deriv (pushPath 0 (slant a (a + 2 * d) 2) (zigzag a d) s) t ≠ 0 := by
  rcases eq_or_lt_of_le hs.2 with rfl | h1
  · rw [pushPath_one]
    exact zigzag_deriv_ne_zero a hd t
  intro h0
  have hx := deriv_pushPath_fst 0 (slant_contDiff a (a + 2 * d) 2) (zigzag_contDiff a d) s t
  obtain ⟨c, hc, hz⟩ := exists_deriv_zigzag_fst a d t
  have hsl : HasDerivAt (fun u => (slant a (a + 2 * d) 2 u).1) (a + 2 * d - a) t :=
    (slant_hasDerivAt a (a + 2 * d) 2 t).fst
  rw [h0, hz.deriv, hsl.deriv] at hx
  have e : ((0 : ℝ × ℝ × ℝ)).1 = 0 := rfl
  rw [e] at hx
  have key : d * ((1 - s) * 2 + s * c) = 0 := by linear_combination -hx
  rcases mul_eq_zero.1 key with h | h
  · exact hd h
  · nlinarith [mul_nonneg hs.1 hc]

/-- Every stage of the straight-line path from the straight strand between the end points of a
zigzag to that zigzag is injective. -/
theorem pushPath_slant_zigzag_injective (a : ℝ) {d : ℝ} (hd : d ≠ 0) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (t t' : ℝ)
    (h : pushPath 0 (slant a (a + 2 * d) 2) (zigzag a d) s t =
      pushPath 0 (slant a (a + 2 * d) 2) (zigzag a d) s t') : t = t' := by
  rcases eq_or_lt_of_le hs.2 with rfl | h1
  · rw [pushPath_one] at h
    exact zigzag_injective a hd t t' h
  wlog htt : t ≤ t' generalizing t t'
  · exact (this t' t h.symm (le_of_not_ge htt)).symm
  have hx : (1 - s) * (a + (a + 2 * d - a) * t) +
        s * (a + d * (smoothStep (4 * t - 1) + smoothStep (4 * t - 2))) =
      (1 - s) * (a + (a + 2 * d - a) * t') +
        s * (a + d * (smoothStep (4 * t' - 1) + smoothStep (4 * t' - 2))) :=
    congrArg (fun p : ℝ × ℝ × ℝ => p.1) h
  have m1 : smoothStep (4 * t - 1) ≤ smoothStep (4 * t' - 1) := smoothStep_monotone (by linarith)
  have m2 : smoothStep (4 * t - 2) ≤ smoothStep (4 * t' - 2) := smoothStep_monotone (by linarith)
  have key : d * ((1 - s) * 2 * (t' - t) +
      s * (smoothStep (4 * t' - 1) - smoothStep (4 * t - 1) +
        (smoothStep (4 * t' - 2) - smoothStep (4 * t - 2)))) = 0 := by
    linear_combination -hx
  rcases mul_eq_zero.1 key with h | h
  · exact absurd h hd
  · have h2 : 0 ≤ s * (smoothStep (4 * t' - 1) - smoothStep (4 * t - 1) +
        (smoothStep (4 * t' - 2) - smoothStep (4 * t - 2))) :=
      mul_nonneg hs.1 (by linarith)
    have h3 : (1 - s) * 2 * (t' - t) ≤ 0 := by linarith
    have h4 : 0 < (1 - s) * 2 := by linarith
    nlinarith

/-! ### Symmetries of the arches and the strands -/

/-- The step is symmetric about the point `1/2`. -/
theorem smoothStep_one_sub (t : ℝ) : smoothStep (1 - t) = 1 - smoothStep t := by
  unfold smoothStep
  rw [← Real.smoothTransition_one_sub]
  congr 1
  ring

/-- The hump is symmetric about the point `1/2`. -/
theorem smoothHump_one_sub (t : ℝ) : smoothHump (1 - t) = smoothHump t := by
  unfold smoothHump
  rw [smoothStep_one_sub]
  ring

/-- An arch run backwards is the arch from its second foot to its first. -/
theorem bendArc_neg (a d : ℝ) (top : Bool) :
    bendArc (a + d) (-d) top = directed false (bendArc a d top) := by
  funext t
  show bendArc (a + d) (-d) top t = bendArc a d top (1 - t)
  simp only [bendArc, smoothStep_one_sub, smoothHump_one_sub, Prod.mk.injEq, and_true]
  ring

end Curve

/-! ### The tangles of a straight strand and of a zigzag -/

/-- The tangle of one straight strand in the box of width `w` and height `h`, from the point
over `p` of the bottom line to the point over `q` of the top line; it is directed upwards for
`up = true` and downwards otherwise. -/
noncomputable def slantStrand (w h : ℝ) (hw : 0 < w) (hh : 0 < h) (p q : ℝ) (hp : p ∈ Ioo 0 w)
    (hq : q ∈ Ioo 0 w) (up : Bool) : TangleB 1 0 :=
  ofStrands w h hw hh (fun _ => Curve.directed up (Curve.slant p q h))
    (fun _ => Curve.directed_contDiff _ (Curve.slant_contDiff p q h))
    (fun _ => Curve.directed_deriv_ne_zero _ fun t _ => Curve.slant_deriv_ne_zero p q hh.ne' t)
    (fun _ _ _ _ _ _ e =>
      ⟨Subsingleton.elim _ _, Curve.directed_injective _ (Curve.slant_injective p q hh.ne') e⟩)
    (fun _ _ ht => Curve.slant_mem_box hh hp hq (Curve.directed_param_mem_Ioo _ ht))
    (fun _ => Curve.slant_mem_ends h hp hq (Curve.directed_param_zero _))
    (fun _ => Curve.slant_mem_ends h hp hq (Curve.directed_param_one _))

/-- The tangle of one zigzag in the box of width `w` and height `2`, from the point over `a` of
the bottom line to the point over `a + 2 * d` of the top line; it is directed upwards for
`up = true` and downwards otherwise. -/
noncomputable def zigzagStrand (w a d : ℝ) (ha : a ∈ Ioo 0 w) (hb : a + 2 * d ∈ Ioo 0 w)
    (hd : d ≠ 0) (up : Bool) : TangleB 1 0 :=
  ofStrands w 2 (ha.1.trans ha.2) two_pos (fun _ => Curve.directed up (Curve.zigzag a d))
    (fun _ => Curve.directed_contDiff _ (Curve.zigzag_contDiff a d))
    (fun _ => Curve.directed_deriv_ne_zero _ fun t _ => Curve.zigzag_deriv_ne_zero a hd t)
    (fun _ _ _ _ _ _ e =>
      ⟨Subsingleton.elim _ _, Curve.directed_injective _ (Curve.zigzag_injective a hd) e⟩)
    (fun _ _ ht => Curve.zigzag_mem_box ha hb (Curve.directed_param_mem_Ioo _ ht))
    (fun _ => Curve.zigzag_mem_ends ha hb (Curve.directed_param_zero _))
    (fun _ => Curve.zigzag_mem_ends ha hb (Curve.directed_param_one _))

/-- A zigzag is fixed-end isotopic to the straight strand between its end points: every point
moves along a straight segment, and at every earlier time the `x`-coordinate is strictly
monotone along the curve. -/
theorem slantStrand_fixedEndIsotopic_zigzagStrand (w a d : ℝ) (ha : a ∈ Ioo 0 w)
    (hb : a + 2 * d ∈ Ioo 0 w) (hd : d ≠ 0) (up : Bool) :
    (slantStrand w 2 (ha.1.trans ha.2) two_pos a (a + 2 * d) ha hb up).FixedEndIsotopic
      (zigzagStrand w a d ha hb hd up) := by
  have e0 : Curve.slant a (a + 2 * d) 2 0 = Curve.zigzag a d 0 := by
    rw [Curve.zigzag_zero]; simp [Curve.slant]
  have e1 : Curve.slant a (a + 2 * d) 2 1 = Curve.zigzag a d 1 := by
    rw [Curve.zigzag_one]; simp [Curve.slant]
  refine fixedEndIsotopic_of_path
    (fun s _ => Curve.directed up
      (Curve.pushPath 0 (Curve.slant a (a + 2 * d) 2) (Curve.zigzag a d) s))
    rfl rfl (fun _ => ?_) (fun s hs _ => ?_) (fun s hs _ _ t ht t' ht' e => ?_)
    (fun s hs _ t ht => ?_) (fun s hs _ => ?_) (fun s hs _ => ?_) (fun _ t ht => ?_)
    (fun _ t ht => ?_)
  · have hP := Curve.pushPath_contDiff 0 (Curve.slant_contDiff a (a + 2 * d) 2)
      (Curve.zigzag_contDiff a d)
    cases up
    · exact hP.comp (contDiff_fst.prodMk (contDiff_const.sub contDiff_snd))
    · exact hP
  · exact Curve.directed_deriv_ne_zero up
      fun t _ => Curve.pushPath_slant_zigzag_deriv_ne_zero a hd hs t
  · exact ⟨Subsingleton.elim _ _,
      Curve.directed_injective up (Curve.pushPath_slant_zigzag_injective a hd hs) e⟩
  · have hm := Curve.directed_param_mem_Ioo up ht
    exact Curve.pushPath_mem_box (by norm_num) hs ⟨hm.1.le, hm.2.le⟩
      (Curve.slant_mem_box two_pos ha hb hm) (Curve.zigzag_mem_box ha hb hm)
  · cases up
    · show Curve.pushPath 0 _ _ s (1 - 0) = Curve.slant a (a + 2 * d) 2 (1 - 0)
      rw [sub_zero]
      exact Curve.pushPath_apply_one 0 e1 s
    · exact Curve.pushPath_apply_zero 0 e0 s
  · cases up
    · show Curve.pushPath 0 _ _ s (1 - 1) = Curve.slant a (a + 2 * d) 2 (1 - 1)
      rw [sub_self]
      exact Curve.pushPath_apply_zero 0 e0 s
    · exact Curve.pushPath_apply_one 0 e1 s
  · rw [Curve.pushPath_zero]
    rfl
  · rw [Curve.pushPath_one]
    rfl

/-- Multiplication by a positive number is an increasing diffeomorphism of the line. -/
theorem isIncrDiffeo_mul_left {c : ℝ} (hc : 0 < c) : IsIncrDiffeo fun x : ℝ => c * x :=
  ⟨contDiff_const.mul contDiff_id, fun t => by
    rw [deriv_const_mul _ differentiableAt_id, deriv_id'']
    simpa using hc, fun y => ⟨y / c, mul_div_cancel₀ y hc.ne'⟩⟩

/-- A point between two points of an open interval lies in that interval. -/
theorem lerp_mem_Ioo {l u x y ρ : ℝ} (hx : x ∈ Ioo l u) (hy : y ∈ Ioo l u) (h0 : 0 ≤ ρ)
    (h1 : ρ ≤ 1) : (1 - ρ) * x + ρ * y ∈ Ioo l u := by
  have h := (convex_Ioo l u) hx hy (sub_nonneg.2 h1) h0 (sub_add_cancel 1 ρ)
  simpa using h

/-- Two straight strands with the same direction, in any two boxes, are isotopic with free
ends: after a rescaling of the box the two feet slide along the bottom and top lines. -/
theorem slantStrand_freeEndIsotopic (w h : ℝ) (hw : 0 < w) (hh : 0 < h) (p q : ℝ)
    (hp : p ∈ Ioo 0 w) (hq : q ∈ Ioo 0 w) (w' h' : ℝ) (hw' : 0 < w') (hh' : 0 < h') (p' q' : ℝ)
    (hp' : p' ∈ Ioo 0 w') (hq' : q' ∈ Ioo 0 w') (up : Bool) :
    (slantStrand w h hw hh p q hp hq up).FreeEndIsotopic
      (slantStrand w' h' hw' hh' p' q' hp' hq' up) := by
  have hcw : 0 < w' / w := div_pos hw' hw
  have hch : 0 < h' / h := div_pos hh' hh
  have hf := isIncrDiffeo_mul_left hcw
  have hg := isIncrDiffeo_mul_left hch
  have hww : w' / w * w = w' := div_mul_cancel₀ w' hw.ne'
  have hhh : h' / h * h = h' := div_mul_cancel₀ h' hh.ne'
  have hmem : ∀ {x : ℝ}, x ∈ Ioo 0 w → w' / w * x ∈ Ioo 0 w' := fun {x} hx =>
    ⟨mul_pos hcw hx.1, by
      have := mul_lt_mul_of_pos_left hx.2 hcw
      rwa [hww] at this⟩
  have hρ0 : ∀ s, 0 ≤ Real.smoothTransition s := Real.smoothTransition.nonneg
  have hρ1 : ∀ s, Real.smoothTransition s ≤ 1 := Real.smoothTransition.le_one
  have hρ : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hlerp : ∀ x y : ℝ, ContDiff ℝ ∞ fun z : ℝ × ℝ =>
      (1 - Real.smoothTransition z.1) * x + Real.smoothTransition z.1 * y := fun x y => by
    have : ContDiff ℝ ∞ fun z : ℝ × ℝ => Real.smoothTransition z.1 := hρ.comp contDiff_fst
    fun_prop
  let F : ℝ → TangleB 1 0 := fun s =>
    slantStrand w' h' hw' hh'
      ((1 - Real.smoothTransition s) * (w' / w * p) + Real.smoothTransition s * p')
      ((1 - Real.smoothTransition s) * (w' / w * q) + Real.smoothTransition s * q')
      (lerp_mem_Ioo (hmem hp) hp' (hρ0 s) (hρ1 s)) (lerp_mem_Ioo (hmem hq) hq' (hρ0 s) (hρ1 s)) up
  refine ⟨(slantStrand w h hw hh p q hp hq up).rescale (fun x => w' / w * x) (fun z => h' / h * z)
    hf hg (mul_zero _) (mul_zero _), ⟨_, _, isRescalingVia_rescale _ _ _ _ _⟩, F,
    IsSmoothFamily.of_forall (fun _ => rfl) (fun _ => rfl) (fun _ => ?_) (fun j => j.elim0),
    isReparam_of_eqOn hww hhh (fun _ t _ => ?_) (fun j => j.elim0),
    isReparam_of_eqOn rfl rfl (fun _ t _ => ?_) (fun j => j.elim0)⟩
  · cases up
    · exact Curve.slant_contDiff_of (hlerp _ _) (hlerp _ _) (contDiff_const.sub contDiff_snd) h'
    · exact Curve.slant_contDiff_of (hlerp _ _) (hlerp _ _) contDiff_snd h'
  · show Curve.directed up (Curve.slant _ _ h') t =
      (w' / w * (Curve.directed up (Curve.slant p q h) t).1,
        (Curve.directed up (Curve.slant p q h) t).2.1,
        h' / h * (Curve.directed up (Curve.slant p q h) t).2.2)
    simp only [Curve.directed, Curve.slant, Real.smoothTransition.zero, sub_zero, one_mul,
      zero_mul, add_zero, Prod.mk.injEq]
    refine ⟨by ring, trivial, ?_⟩
    rw [← mul_assoc, hhh]
  · show Curve.directed up (Curve.slant p' q' h') t = Curve.directed up (Curve.slant _ _ h') t
    simp only [Real.smoothTransition.one, sub_self, zero_mul, one_mul, zero_add]

/-- The point `1/2` lies strictly between `0` and `1`. -/
theorem half_mem_Ioo_one : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 :=
  mem_Ioo.2 ⟨by norm_num, by norm_num⟩

/-- The vertical straight strand over the point `1/2` in the box of width `1` and height `1` is
the tangle of one parallel strand, up to a change of parametrisation. -/
theorem slantStrand_isReparam_strands (up : Bool) :
    (slantStrand 1 1 one_pos one_pos (1 / 2) (1 / 2) half_mem_Ioo_one half_mem_Ioo_one
      up).IsReparam (strands [!up]) := by
  refine isReparam_of_eqOn ?_ rfl (fun i t _ => ?_) (fun j => j.elim0)
  · show (1 : ℝ) = max 1 ((1 : ℕ) : ℝ)
    norm_num
  · rw [strands_arc]
    have hi : (i : ℕ) = 0 := by
      have h := i.2
      change (i : ℕ) < 1 at h
      omega
    have hg : [!up].get i = !up := by
      have : i = (⟨0, Nat.zero_lt_one⟩ : Fin [!up].length) := Fin.ext hi
      rw [this]
      rfl
    rw [hi, hg]
    show (_ : ℝ × ℝ × ℝ) = Curve.directed up (Curve.slant (1 / 2) (1 / 2) 1) t
    cases up <;> simp [Curve.directed, Curve.slant]

/-- A zigzag is isotopic with free ends to one vertical strand with the same direction: the
relation `T4` of Turaev, and `T4'` for the other direction. -/
theorem zigzagStrand_freeEndIsotopic_strands (w a d : ℝ) (ha : a ∈ Ioo 0 w)
    (hb : a + 2 * d ∈ Ioo 0 w) (hd : d ≠ 0) (up : Bool) :
    (zigzagStrand w a d ha hb hd up).FreeEndIsotopic (strands [!up]) :=
  (slantStrand_fixedEndIsotopic_zigzagStrand w a d ha hb hd
    up).symm.isotopic.freeEndIsotopic.trans
    ((slantStrand_freeEndIsotopic w 2 (ha.1.trans ha.2) two_pos a (a + 2 * d) ha hb 1 1 one_pos
      one_pos (1 / 2) (1 / 2) half_mem_Ioo_one half_mem_Ioo_one up).trans
      (slantStrand_isReparam_strands up).fixedEndIsotopic.isotopic.freeEndIsotopic)

/-- The zigzag from the lower left to the upper right in the box of width `3` and height `2`:
it starts over `x = 1/2` and ends over `x = 5/2`; it is directed upwards for `up = true` and
downwards otherwise. -/
noncomputable def zigzagRight (up : Bool) : TangleB 1 0 :=
  zigzagStrand 3 (1 / 2) 1 (mem_Ioo.2 ⟨by norm_num, by norm_num⟩)
    (mem_Ioo.2 ⟨by norm_num, by norm_num⟩) one_ne_zero up

/-- The zigzag from the lower right to the upper left in the box of width `3` and height `2`:
it starts over `x = 5/2` and ends over `x = 1/2`; it is directed upwards for `up = true` and
downwards otherwise. -/
noncomputable def zigzagLeft (up : Bool) : TangleB 1 0 :=
  zigzagStrand 3 (5 / 2) (-1) (mem_Ioo.2 ⟨by norm_num, by norm_num⟩)
    (mem_Ioo.2 ⟨by norm_num, by norm_num⟩) (by norm_num) up

/-- The zigzag from the lower left to the upper right is isotopic with free ends to one vertical
strand with the same direction. -/
theorem zigzagRight_freeEndIsotopic_strands (up : Bool) :
    (zigzagRight up).FreeEndIsotopic (strands [!up]) :=
  zigzagStrand_freeEndIsotopic_strands _ _ _ _ _ _ up

/-- The zigzag from the lower right to the upper left is isotopic with free ends to one vertical
strand with the same direction. -/
theorem zigzagLeft_freeEndIsotopic_strands (up : Bool) :
    (zigzagLeft up).FreeEndIsotopic (strands [!up]) :=
  zigzagStrand_freeEndIsotopic_strands _ _ _ _ _ _ up

/-! ### The oriented image of a zigzag -/

/-- The oriented image of a zigzag: those of the vertical strand over its initial point and of
the arch below the height `1`, and those of the arch above the height `1` and of the vertical
strand under its final point, both moved up by `1`. -/
theorem curveRays_zigzag (a d : ℝ) :
    curveRays (Curve.zigzag a d) (Icc 0 1) =
      (curveRays (Curve.strand a 1 false) (Icc 0 1) ∪
        curveRays (Curve.bendArc (a + d) d true) (Icc 0 1)) ∪
      (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1 + (0, 0, 1), q.2)) ''
        (curveRays (Curve.bendArc a d false) (Icc 0 1) ∪
          curveRays (Curve.strand (a + 2 * d) 1 false) (Icc 0 1)) := by
  have h4 : (0 : ℝ) < 4 := by norm_num
  have p1 : curveRays (Curve.zigzag a d) (Icc 0 (1 / 4)) =
      curveRays (Curve.strand a 1 false) (Icc 0 1) := by
    have e : ∀ t : ℝ, t ≤ 1 / 3 →
        Curve.zigzag a d t = Curve.strand a 1 false (4 * t + 0) := fun t ht => by
      rw [Curve.zigzag_of_le_third a d ht]
      simp [Curve.strand]
    rw [curveRays_congr (γ := fun u => Curve.strand a 1 false (4 * u + 0))
      (fun t ht => e t (by linarith [ht.2]))
      (fun t ht => Filter.EventuallyEq.deriv_eq (by
        filter_upwards [Iio_mem_nhds (show t < 1 / 3 by linarith [ht.2])] with s hs
        exact e s (le_of_lt hs))),
      curveRays_comp_affine (Curve.strand a 1 false) h4 0, image_affine_Icc' h4]
    norm_num
  have p2 : curveRays (Curve.zigzag a d) (Icc (1 / 4) (1 / 2)) =
      (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1 + (0, 0, 1), q.2)) ''
        curveRays (Curve.bendArc a d false) (Icc 0 1) := by
    have e : ∀ t : ℝ, t ≤ 7 / 12 → Curve.zigzag a d t =
        (fun v => Curve.bendArc a d false v + (0, 0, 1)) (4 * t + -1) := fun t ht => by
      rw [Curve.zigzag_of_le a d ht, sub_eq_add_neg]
    rw [image_add_curveRays, curveRays_congr
      (γ := fun u => (fun v => Curve.bendArc a d false v + (0, 0, 1)) (4 * u + -1))
      (fun t ht => e t (by linarith [ht.2]))
      (fun t ht => Filter.EventuallyEq.deriv_eq (by
        filter_upwards [Iio_mem_nhds (show t < 7 / 12 by linarith [ht.2])] with s hs
        exact e s (le_of_lt hs))),
      curveRays_comp_affine (fun v => Curve.bendArc a d false v + (0, 0, 1)) h4 (-1),
      image_affine_Icc' h4]
    norm_num
  have p3 : curveRays (Curve.zigzag a d) (Icc (1 / 2) (3 / 4)) =
      curveRays (Curve.bendArc (a + d) d true) (Icc 0 1) := by
    have e : ∀ t : ℝ, 5 / 12 ≤ t → Curve.zigzag a d t =
        Curve.bendArc (a + d) d true (4 * t + -2) := fun t ht => by
      rw [Curve.zigzag_of_ge a d ht, sub_eq_add_neg]
    rw [curveRays_congr (γ := fun u => Curve.bendArc (a + d) d true (4 * u + -2))
      (fun t ht => e t (by linarith [ht.1]))
      (fun t ht => Filter.EventuallyEq.deriv_eq (by
        filter_upwards [Ioi_mem_nhds (show 5 / 12 < t by linarith [ht.1])] with s hs
        exact e s (le_of_lt hs))),
      curveRays_comp_affine (Curve.bendArc (a + d) d true) h4 (-2), image_affine_Icc' h4]
    norm_num
  have p4 : curveRays (Curve.zigzag a d) (Icc (3 / 4) 1) =
      (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1 + (0, 0, 1), q.2)) ''
        curveRays (Curve.strand (a + 2 * d) 1 false) (Icc 0 1) := by
    have e : ∀ t : ℝ, 2 / 3 ≤ t → Curve.zigzag a d t =
        (fun v => Curve.strand (a + 2 * d) 1 false v + (0, 0, 1)) (4 * t + -3) := fun t ht => by
      rw [Curve.zigzag_of_ge_two_thirds a d ht]
      simp only [Curve.strand, Bool.false_eq_true, if_false, one_mul, Prod.mk_add_mk, add_zero,
        Prod.mk.injEq, true_and]
      ring
    rw [image_add_curveRays, curveRays_congr
      (γ := fun u => (fun v => Curve.strand (a + 2 * d) 1 false v + (0, 0, 1)) (4 * u + -3))
      (fun t ht => e t (by linarith [ht.1]))
      (fun t ht => Filter.EventuallyEq.deriv_eq (by
        filter_upwards [Ioi_mem_nhds (show 2 / 3 < t by linarith [ht.1])] with s hs
        exact e s (le_of_lt hs))),
      curveRays_comp_affine (fun v => Curve.strand (a + 2 * d) 1 false v + (0, 0, 1)) h4 (-3),
      image_affine_Icc' h4]
    norm_num
  have hsplit : Icc (0 : ℝ) 1 =
      (Icc 0 (1 / 4) ∪ Icc (1 / 4) (1 / 2)) ∪ (Icc (1 / 2) (3 / 4) ∪ Icc (3 / 4) 1) := by
    rw [Icc_union_Icc_eq_Icc (by norm_num) (by norm_num),
      Icc_union_Icc_eq_Icc (by norm_num) (by norm_num),
      Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]
  conv_lhs => rw [hsplit]
  rw [curveRays_union, curveRays_union, curveRays_union, p1, p2, p3, p4, image_union]
  ac_rfl

/-! ### Oriented images and the direction of a curve -/

/-- An oriented image with its rays kept (`up = true`) or reversed (`up = false`). -/
def flipRays (up : Bool) (S : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))) :
    Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :=
  if up then S else (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1, -q.2)) '' S

/-- The oriented image of a curve run forwards or backwards over `[0, 1]`. -/
theorem curveRays_directed (up : Bool) (γ : ℝ → ℝ × ℝ × ℝ) :
    curveRays (Curve.directed up γ) (Icc 0 1) = flipRays up (curveRays γ (Icc 0 1)) := by
  cases up
  · have e : Curve.directed false γ = fun t => γ (1 - t) := rfl
    rw [e, curveRays_comp_one_sub, image_const_sub_Icc]
    simp [flipRays]
  · rfl

/-- Reversing the rays of a union. -/
theorem flipRays_union (up : Bool) (S T : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))) :
    flipRays up (S ∪ T) = flipRays up S ∪ flipRays up T := by
  cases up
  · exact image_union _ _ _
  · rfl

/-- Reversing the rays commutes with translations. -/
theorem flipRays_image_add (up : Bool) (u : ℝ × ℝ × ℝ)
    (S : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))) :
    flipRays up ((fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1 + u, q.2)) '' S) =
      (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1 + u, q.2)) '' flipRays up S := by
  cases up
  · simp only [flipRays, Bool.false_eq_true, if_false, image_image]
  · rfl

/-- Membership in an oriented image with reversed rays. -/
theorem mem_flipRays {up : Bool} {S : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))} {p v : ℝ × ℝ × ℝ} :
    (p, v) ∈ flipRays up S ↔ (p, if up then v else -v) ∈ S := by
  cases up
  · show (p, v) ∈ (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1, -q.2)) '' S ↔ (p, -v) ∈ S
    constructor
    · rintro ⟨q, hq, e⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      simpa using hq
    · intro h
      exact ⟨(p, -v), h, by simp⟩
  · rfl

/-- A vertical strand run downwards is the strand run upwards, backwards. -/
theorem Curve.strand_eq_directed (x h : ℝ) (down : Bool) :
    Curve.strand x h down = Curve.directed (!down) (Curve.strand x h false) := by
  funext t
  cases down <;> simp [Curve.strand, Curve.directed]

/-- Moving an arch sideways. -/
theorem Curve.bendArc_add (a d c : ℝ) (top : Bool) :
    (fun t => Curve.bendArc a d top t + (c, 0, 0)) = Curve.bendArc (a + c) d top := by
  funext t
  simp only [Curve.bendArc, Prod.mk_add_mk, add_zero, Prod.mk.injEq, and_true]
  ring

/-- Moving a vertical strand sideways. -/
theorem Curve.strand_add (x h c : ℝ) (down : Bool) :
    (fun t => Curve.strand x h down t + (c, 0, 0)) = Curve.strand (x + c) h down := by
  funext t
  simp [Curve.strand]

/-- The oriented image of a cap. -/
theorem orientedCarrier_cap (r : Bool) :
    (cap r).orientedCarrier =
      flipRays r (curveRays (Curve.bendArc (1 / 2) 1 false) (Icc 0 1)) := by
  rw [orientedCarrier_of_one_arc]
  exact curveRays_directed r (Curve.bendArc (1 / 2) 1 false)

/-- The oriented image of a cup. -/
theorem orientedCarrier_cup (r : Bool) :
    (cup r).orientedCarrier =
      flipRays r (curveRays (Curve.bendArc (1 / 2) 1 true) (Icc 0 1)) := by
  rw [orientedCarrier_of_one_arc]
  exact curveRays_directed r (Curve.bendArc (1 / 2) 1 true)

/-- The oriented image of one vertical strand. -/
theorem orientedCarrier_strands_singleton (b : Bool) :
    (strands [b]).orientedCarrier =
      flipRays (!b) (curveRays (Curve.strand (1 / 2) 1 false) (Icc 0 1)) := by
  have e : (strands [b]).arc 0 = Curve.strand (1 / 2) 1 b := by
    funext t
    show Curve.strand (1 / 2 + ((0 : ℕ) : ℝ)) 1 b t = _
    simp
  rw [← curveRays_directed, ← Curve.strand_eq_directed, ← e]
  exact orientedCarrier_of_one_arc _

/-- The oriented image of the tangle of a zigzag. -/
theorem orientedCarrier_zigzagStrand (w a d : ℝ) (ha : a ∈ Ioo 0 w) (hb : a + 2 * d ∈ Ioo 0 w)
    (hd : d ≠ 0) (up : Bool) :
    (zigzagStrand w a d ha hb hd up).orientedCarrier =
      flipRays up (curveRays (Curve.zigzag a d) (Icc 0 1)) := by
  rw [orientedCarrier_of_one_arc]
  exact curveRays_directed up (Curve.zigzag a d)

/-! ### The feet of a cap, of a cup and of a strand, with their directions -/

/-- The positive multiples of the upward vertical vector. -/
theorem exists_pos_smul_up_iff (v : ℝ × ℝ × ℝ) :
    (∃ k : ℝ, 0 < k ∧ v = k • ((0 : ℝ), (0 : ℝ), (1 : ℝ))) ↔ v.1 = 0 ∧ v.2.1 = 0 ∧ 0 < v.2.2 := by
  constructor
  · rintro ⟨k, hk, rfl⟩
    simpa using hk
  · rintro ⟨h1, h2, h3⟩
    exact ⟨v.2.2, h3, Prod.ext (by simpa using h1) (Prod.ext (by simpa using h2) (by simp))⟩

/-- The positive multiples of the downward vertical vector. -/
theorem exists_pos_smul_down_iff (v : ℝ × ℝ × ℝ) :
    (∃ k : ℝ, 0 < k ∧ v = k • ((0 : ℝ), (0 : ℝ), (-1 : ℝ))) ↔ v.1 = 0 ∧ v.2.1 = 0 ∧ v.2.2 < 0 := by
  constructor
  · rintro ⟨k, hk, rfl⟩
    simpa using hk
  · rintro ⟨h1, h2, h3⟩
    exact ⟨-v.2.2, by linarith,
      Prod.ext (by simpa using h1) (Prod.ext (by simpa using h2) (by simp))⟩

/-- The points of the oriented image of a cap on the bottom face: its two feet; it rises at
the foot where it starts and descends at the foot where it ends. -/
theorem cap_mem_orientedCarrier_bottom (r : Bool) (x : ℝ) (v : ℝ × ℝ × ℝ) :
    ((x, 0, 0), v) ∈ (cap r).orientedCarrier ↔ v.1 = 0 ∧ v.2.1 = 0 ∧
      ((x = 1 / 2 ∧ if r then 0 < v.2.2 else v.2.2 < 0) ∨
        (x = 3 / 2 ∧ if r then v.2.2 < 0 else 0 < v.2.2)) := by
  have key : ∀ u : ℝ × ℝ × ℝ, ((x, 0, 0), u) ∈ (cap true).orientedCarrier ↔
      u.1 = 0 ∧ u.2.1 = 0 ∧ ((x = 1 / 2 ∧ 0 < u.2.2) ∨ (x = 3 / 2 ∧ u.2.2 < 0)) := by
    intro u
    have a0 : (cap true).arc 0 0 = (1 / 2, 0, 0) :=
      (Curve.bendArc_zero (1 / 2) 1 false).trans (by simp)
    have a1 : (cap true).arc 0 1 = (3 / 2, 0, 0) :=
      (Curve.bendArc_one (1 / 2) 1 false).trans (by norm_num)
    have d0 : deriv ((cap true).arc 0) 0 = (0, 0, 1) :=
      (Curve.deriv_bendArc_of_lt (1 / 2) 1 false (by norm_num)).trans (by simp)
    have d1 : deriv ((cap true).arc 0) 1 = (0, 0, -1) :=
      (Curve.deriv_bendArc_of_gt (1 / 2) 1 false (by norm_num)).trans (by simp)
    rw [mem_orientedCarrier_face_iff_of_one_arc (cap true) (Or.inl rfl), a0, a1, d0, d1,
      exists_pos_smul_up_iff, exists_pos_smul_down_iff]
    simp only [Prod.mk.injEq, and_true]
    constructor
    · rintro (⟨h, h1, h2, h3⟩ | ⟨h, h1, h2, h3⟩)
      · exact ⟨h1, h2, Or.inl ⟨h.symm, h3⟩⟩
      · exact ⟨h1, h2, Or.inr ⟨h.symm, h3⟩⟩
    · rintro ⟨h1, h2, ⟨h, h3⟩ | ⟨h, h3⟩⟩
      · exact Or.inl ⟨h.symm, h1, h2, h3⟩
      · exact Or.inr ⟨h.symm, h1, h2, h3⟩
  have e : (cap true).orientedCarrier = curveRays (Curve.bendArc (1 / 2) 1 false) (Icc 0 1) :=
    orientedCarrier_cap true
  rw [orientedCarrier_cap, mem_flipRays, ← e, key]
  cases r <;> simp

/-- The points of the oriented image of a cup on the top face: its two end points; it descends
at the end point where it starts and rises at the end point where it ends. -/
theorem cup_mem_orientedCarrier_top (r : Bool) (x : ℝ) (v : ℝ × ℝ × ℝ) :
    ((x, 0, 1), v) ∈ (cup r).orientedCarrier ↔ v.1 = 0 ∧ v.2.1 = 0 ∧
      ((x = 1 / 2 ∧ if r then v.2.2 < 0 else 0 < v.2.2) ∨
        (x = 3 / 2 ∧ if r then 0 < v.2.2 else v.2.2 < 0)) := by
  have key : ∀ u : ℝ × ℝ × ℝ, ((x, 0, 1), u) ∈ (cup true).orientedCarrier ↔
      u.1 = 0 ∧ u.2.1 = 0 ∧ ((x = 1 / 2 ∧ u.2.2 < 0) ∨ (x = 3 / 2 ∧ 0 < u.2.2)) := by
    intro u
    have a0 : (cup true).arc 0 0 = (1 / 2, 0, 1) :=
      (Curve.bendArc_zero (1 / 2) 1 true).trans (by simp)
    have a1 : (cup true).arc 0 1 = (3 / 2, 0, 1) :=
      (Curve.bendArc_one (1 / 2) 1 true).trans (by norm_num)
    have d0 : deriv ((cup true).arc 0) 0 = (0, 0, -1) :=
      (Curve.deriv_bendArc_of_lt (1 / 2) 1 true (by norm_num)).trans (by simp)
    have d1 : deriv ((cup true).arc 0) 1 = (0, 0, 1) :=
      (Curve.deriv_bendArc_of_gt (1 / 2) 1 true (by norm_num)).trans (by simp)
    rw [mem_orientedCarrier_face_iff_of_one_arc (cup true) (Or.inr rfl), a0, a1, d0, d1,
      exists_pos_smul_up_iff, exists_pos_smul_down_iff]
    simp only [Prod.mk.injEq, and_true]
    constructor
    · rintro (⟨h, h1, h2, h3⟩ | ⟨h, h1, h2, h3⟩)
      · exact ⟨h1, h2, Or.inl ⟨h.symm, h3⟩⟩
      · exact ⟨h1, h2, Or.inr ⟨h.symm, h3⟩⟩
    · rintro ⟨h1, h2, ⟨h, h3⟩ | ⟨h, h3⟩⟩
      · exact Or.inl ⟨h.symm, h1, h2, h3⟩
      · exact Or.inr ⟨h.symm, h1, h2, h3⟩
  have e : (cup true).orientedCarrier = curveRays (Curve.bendArc (1 / 2) 1 true) (Icc 0 1) :=
    orientedCarrier_cup true
  rw [orientedCarrier_cup, mem_flipRays, ← e, key]
  cases r <;> simp

/-- The points of the oriented image of one vertical strand, with their directions. -/
theorem mem_orientedCarrier_strands_singleton (b : Bool) (q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :
    q ∈ (strands [b]).orientedCarrier ↔ q.1.1 = 1 / 2 ∧ q.1.2.1 = 0 ∧ q.1.2.2 ∈ Icc (0 : ℝ) 1 ∧
      q.2.1 = 0 ∧ q.2.2.1 = 0 ∧ if b then q.2.2.2 < 0 else 0 < q.2.2.2 := by
  rw [mem_orientedCarrier_strands]
  constructor
  · rintro ⟨n, hn, h⟩
    have hn0 : n = 0 := by
      have : n < 1 := hn
      omega
    subst hn0
    simpa using h
  · intro h
    exact ⟨0, Nat.zero_lt_one, by simpa using h⟩

/-! ### The zigzag as a product -/

/-- The width of the tangle of one vertical strand. -/
theorem strands_singleton_width (b : Bool) : (strands [b]).width = 1 := by
  show max 1 ((1 : ℕ) : ℝ) = 1
  norm_num

/-- The zigzag from the lower left to the upper right is a product: a cap with a vertical
strand to its right, on top of a vertical strand with a cup to its right. -/
theorem isProduct_zigzagRight (up : Bool) {a₁ c₁ a₂ c₂ : ℕ} {A : TangleB a₁ c₁}
    {B : TangleB a₂ c₂} (hA : (cap up).IsTensor (strands [!up]) A)
    (hB : (strands [!up]).IsTensor (cup up) B) :
    A.IsProduct B (zigzagRight up) := by
  have hws := strands_singleton_width (!up)
  have hcw : (cap up).width = 2 := rfl
  have hAw : A.width = 3 := by
    rw [hA.width_eq, hws, hcw]
    norm_num
  have hBw : B.width = 3 := by
    rw [hB.width_eq, hws]
    show (1 : ℝ) + 2 = 3
    norm_num
  have hAh : A.height = 1 := hA.height_left
  have hBh : B.height = 1 := hB.height_left
  refine ⟨hAw.trans hBw.symm, hBw.symm, ?_, fun x v => ?_, ?_⟩
  · show (2 : ℝ) = A.height + B.height
    rw [hAh, hBh]
    norm_num
  · have s1 : ((x, 0, 0) : ℝ × ℝ × ℝ) - (2, 0, 0) = (x - 2, 0, 0) := by simp [Prod.ext_iff]
    have s2 : ((x, 0, 1) : ℝ × ℝ × ℝ) - (1, 0, 0) = (x - 1, 0, 1) := by simp
    have e1 : x - 2 = 1 / 2 ↔ x = 5 / 2 := ⟨fun h => by linarith, fun h => by linarith⟩
    have e2 : x - 1 = 1 / 2 ↔ x = 3 / 2 := ⟨fun h => by linarith, fun h => by linarith⟩
    have e3 : x - 1 = 3 / 2 ↔ x = 5 / 2 := ⟨fun h => by linarith, fun h => by linarith⟩
    have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    rw [hBh, hA.mem_orientedCarrier_iff, hB.mem_orientedCarrier_iff, hws, hcw, s1, s2,
      cap_mem_orientedCarrier_bottom, cup_mem_orientedCarrier_top,
      mem_orientedCarrier_strands_singleton, mem_orientedCarrier_strands_singleton]
    simp only [e1, e2, e3, m0, m1, true_and]
    cases up <;> simp <;> tauto
  · have hb : (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1 + ((1 : ℝ), (0 : ℝ), (0 : ℝ)), q.2)) ''
          flipRays up (curveRays (Curve.bendArc (1 / 2) 1 true) (Icc 0 1)) =
        flipRays up (curveRays (Curve.bendArc (1 / 2 + 1) 1 true) (Icc 0 1)) := by
      rw [← flipRays_image_add, image_add_curveRays, Curve.bendArc_add]
    have hs : (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1 + ((2 : ℝ), (0 : ℝ), (0 : ℝ)), q.2)) ''
          flipRays up (curveRays (Curve.strand (1 / 2) 1 false) (Icc 0 1)) =
        flipRays up (curveRays (Curve.strand (1 / 2 + 2 * 1) 1 false) (Icc 0 1)) := by
      rw [← flipRays_image_add, image_add_curveRays, Curve.strand_add, mul_one]
    rw [hBh, zigzagRight, orientedCarrier_zigzagStrand, curveRays_zigzag,
      hB.orientedCarrier_eq_union, hA.orientedCarrier_eq_union, hws, hcw, orientedCarrier_cap,
      orientedCarrier_cup, orientedCarrier_strands_singleton, Bool.not_not, hb, hs,
      ← flipRays_union, ← flipRays_union, ← flipRays_image_add, ← flipRays_union]

/-- Reversing the rays twice. -/
theorem flipRays_flipRays_false (up : Bool) (S : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))) :
    flipRays up (flipRays false S) = flipRays (!up) S := by
  cases up
  · show (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1, -q.2)) ''
      ((fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1, -q.2)) '' S) = S
    rw [image_image]
    simp
  · rfl

/-- The zigzag from the lower right to the upper left is a product: a vertical strand with a
cap to its right, on top of a cup with a vertical strand to its right. -/
theorem isProduct_zigzagLeft (up : Bool) {a₁ c₁ a₂ c₂ : ℕ} {A : TangleB a₁ c₁}
    {B : TangleB a₂ c₂} (hA : (strands [!up]).IsTensor (cap (!up)) A)
    (hB : (cup (!up)).IsTensor (strands [!up]) B) :
    A.IsProduct B (zigzagLeft up) := by
  have hws := strands_singleton_width (!up)
  have hcw : (cup (!up)).width = 2 := rfl
  have hAw : A.width = 3 := by
    rw [hA.width_eq, hws]
    show (1 : ℝ) + 2 = 3
    norm_num
  have hBw : B.width = 3 := by
    rw [hB.width_eq, hws, hcw]
    norm_num
  have hAh : A.height = 1 := hA.height_left
  have hBh : B.height = 1 := hB.height_left
  refine ⟨hAw.trans hBw.symm, hBw.symm, ?_, fun x v => ?_, ?_⟩
  · show (2 : ℝ) = A.height + B.height
    rw [hAh, hBh]
    norm_num
  · have s1 : ((x, 0, 0) : ℝ × ℝ × ℝ) - (1, 0, 0) = (x - 1, 0, 0) := by simp [Prod.ext_iff]
    have s2 : ((x, 0, 1) : ℝ × ℝ × ℝ) - (2, 0, 0) = (x - 2, 0, 1) := by simp
    have e1 : x - 2 = 1 / 2 ↔ x = 5 / 2 := ⟨fun h => by linarith, fun h => by linarith⟩
    have e2 : x - 1 = 1 / 2 ↔ x = 3 / 2 := ⟨fun h => by linarith, fun h => by linarith⟩
    have e3 : x - 1 = 3 / 2 ↔ x = 5 / 2 := ⟨fun h => by linarith, fun h => by linarith⟩
    have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    rw [hBh, hA.mem_orientedCarrier_iff, hB.mem_orientedCarrier_iff, hws, hcw, s1, s2,
      cap_mem_orientedCarrier_bottom, cup_mem_orientedCarrier_top,
      mem_orientedCarrier_strands_singleton, mem_orientedCarrier_strands_singleton]
    simp only [e1, e2, e3, m0, m1, true_and]
    cases up <;> simp <;> tauto
  · have n1 : (5 / 2 : ℝ) + -1 = 1 / 2 + 1 := by norm_num
    have n2 : (5 / 2 : ℝ) = 1 / 2 + 1 + 1 := by norm_num
    have n3 : (1 / 2 : ℝ) + 1 + 1 + 2 * -1 = 1 / 2 := by norm_num
    have n4 : (1 / 2 : ℝ) + 1 + 1 = 1 / 2 + 2 := by norm_num
    have hb : curveRays (Curve.bendArc (1 / 2 + 1) (-1) true) (Icc 0 1) =
        flipRays false (curveRays (Curve.bendArc (1 / 2) 1 true) (Icc 0 1)) := by
      rw [Curve.bendArc_neg, curveRays_directed]
    have hc : curveRays (Curve.bendArc (1 / 2 + 1 + 1) (-1) false) (Icc 0 1) =
        (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1 + ((1 : ℝ), (0 : ℝ), (0 : ℝ)), q.2)) ''
          flipRays false (curveRays (Curve.bendArc (1 / 2) 1 false) (Icc 0 1)) := by
      rw [Curve.bendArc_neg, curveRays_directed, ← flipRays_image_add, image_add_curveRays,
        Curve.bendArc_add]
    have hs : curveRays (Curve.strand (1 / 2 + 2) 1 false) (Icc 0 1) =
        (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1 + ((2 : ℝ), (0 : ℝ), (0 : ℝ)), q.2)) ''
          curveRays (Curve.strand (1 / 2) 1 false) (Icc 0 1) := by
      rw [image_add_curveRays, Curve.strand_add]
    rw [hBh, zigzagLeft, orientedCarrier_zigzagStrand, curveRays_zigzag, n1, hb]
    rw [n2, hc, n3, n4, hs]
    rw [hB.orientedCarrier_eq_union, hA.orientedCarrier_eq_union, hws, hcw, orientedCarrier_cap,
      orientedCarrier_cup, orientedCarrier_strands_singleton, Bool.not_not]
    simp only [flipRays_union, flipRays_image_add, flipRays_flipRays_false, image_union]
    ac_rfl

/-! ### The relation `T4` -/

/-- A cap with a vertical strand to its right can be put on top of a vertical strand with a cup
to its right, for either direction of the resulting arc: the zigzag from the lower left to the
upper right is such a product. -/
theorem exists_isProduct_cap_cup (up : Bool) :
    ∃ (A B : TangleB 2 0) (Z : TangleB 1 0), (cap up).IsTensor (strands [!up]) A ∧
      (strands [!up]).IsTensor (cup up) B ∧ A.IsProduct B Z := by
  obtain ⟨A, hA⟩ := exists_isTensor (cap up) (strands [!up]) rfl
  obtain ⟨B, hB⟩ := exists_isTensor (strands [!up]) (cup up) rfl
  exact ⟨A, B, zigzagRight up, hA, hB, isProduct_zigzagRight up hA hB⟩

/-- A vertical strand with a cap to its right can be put on top of a cup with a vertical strand
to its right, for either direction of the resulting arc: the zigzag from the lower right to the
upper left is such a product. -/
theorem exists_isProduct_cup_cap (up : Bool) :
    ∃ (A B : TangleB 2 0) (Z : TangleB 1 0), (strands [!up]).IsTensor (cap (!up)) A ∧
      (cup (!up)).IsTensor (strands [!up]) B ∧ A.IsProduct B Z := by
  obtain ⟨A, hA⟩ := exists_isTensor (strands [!up]) (cap (!up)) rfl
  obtain ⟨B, hB⟩ := exists_isTensor (cup (!up)) (strands [!up]) rfl
  exact ⟨A, B, zigzagLeft up, hA, hB, isProduct_zigzagLeft up hA hB⟩

/-- The zigzag relation `(max ⊗ id) · (id ⊗ min) = id`: every product of a cap with a vertical
strand to its right, on top of a vertical strand with a cup to its right, is isotopic with free
ends to one vertical strand. -/
theorem freeEndIsotopic_strands_of_isProduct_cap_cup (up : Bool) {a₁ c₁ a₂ c₂ : ℕ}
    {A : TangleB a₁ c₁} {B : TangleB a₂ c₂} {Z : TangleB 1 0}
    (hA : (cap up).IsTensor (strands [!up]) A) (hB : (strands [!up]).IsTensor (cup up) B)
    (hZ : A.IsProduct B Z) : Z.FreeEndIsotopic (strands [!up]) :=
  ((isReparam_iff_orientedCarrier_eq.2
    (hZ.unique (isProduct_zigzagRight up hA hB))).fixedEndIsotopic.isotopic.freeEndIsotopic).trans
    (zigzagRight_freeEndIsotopic_strands up)

/-- The zigzag relation `(id ⊗ max) · (min ⊗ id) = id`: every product of a vertical strand with a
cap to its right, on top of a cup with a vertical strand to its right, is isotopic with free
ends to one vertical strand. -/
theorem freeEndIsotopic_strands_of_isProduct_cup_cap (up : Bool) {a₁ c₁ a₂ c₂ : ℕ}
    {A : TangleB a₁ c₁} {B : TangleB a₂ c₂} {Z : TangleB 1 0}
    (hA : (strands [!up]).IsTensor (cap (!up)) A) (hB : (cup (!up)).IsTensor (strands [!up]) B)
    (hZ : A.IsProduct B Z) : Z.FreeEndIsotopic (strands [!up]) :=
  ((isReparam_iff_orientedCarrier_eq.2
    (hZ.unique (isProduct_zigzagLeft up hA hB))).fixedEndIsotopic.isotopic.freeEndIsotopic).trans
    (zigzagLeft_freeEndIsotopic_strands up)

end TangleB
