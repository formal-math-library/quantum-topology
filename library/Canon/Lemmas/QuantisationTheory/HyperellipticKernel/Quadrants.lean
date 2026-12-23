/-
The four quadrants of the standard surface of genus two.
-/
import Canon.Lemmas.Surface.StandardHalfTurn

/-!
# The four quadrants of the standard surface of genus two

The surface lies over the disc with two holes in the `(x, y)`-plane, and the signs of `y` and `z`
cut it into four quadrants.  Over every `x` in `[-1, 1]` a quadrant is an interval, between the
heights `lowerEdge x` and `upperEdge x` of `|y|`, so that it is the image of a rectangle.

## Main definitions

* `QuantisationTheory.HyperellipticKernel.quadrant`: the rectangle mapped onto a quadrant.

## Main results

* `QuantisationTheory.HyperellipticKernel.exists_quadrant_eq`: the quadrants cover the surface.
* `QuantisationTheory.HyperellipticKernel.standardRot_quadrant`: the half turn exchanges opposite
  quadrants.
-/

open Set

noncomputable section

namespace QuantisationTheory.HyperellipticKernel

/-- The least `|y|` over `x`: the height of the hole boundary, zero off the holes. -/
def lowerEdge (x : ℝ) : ℝ := √(max 0 (1 / 36 - (|x| - 1 / 2) ^ 2))

/-- The largest `|y|` over `x`: the height of the unit circle. -/
def upperEdge (x : ℝ) : ℝ := √(1 - x ^ 2)

/-- The rectangle over which the quadrants are parametrised. -/
def rect : Set (ℝ × ℝ) := Icc (-1) 1 ×ˢ Icc 0 1

/-- The rectangle is convex. -/
theorem convex_rect : Convex ℝ rect := (convex_Icc _ _).prod (convex_Icc _ _)

/-- The rectangle is compact. -/
theorem isCompact_rect : IsCompact rect := isCompact_Icc.prod isCompact_Icc

/-- The value of `|y|` at a point of the rectangle. -/
def ordinate (r : ℝ × ℝ) : ℝ := lowerEdge r.1 + r.2 * (upperEdge r.1 - lowerEdge r.1)

/-- The equation of the surface of genus two, as a function of `x` and `u = y²`. -/
def profileTwo (x u : ℝ) : ℝ :=
  (1 - x ^ 2 - u) * ((|x| - 1 / 2) ^ 2 + u - 1 / 36) * ((|x| + 1 / 2) ^ 2 + u - 1 / 36)

/-- The product of the two hole factors, symmetric in `x`. -/
theorem standardEq_two_iff (x y z : ℝ) :
    Surface.StandardEq 2 x y z ↔ z ^ 2 = profileTwo x (y ^ 2) := by
  unfold Surface.StandardEq Surface.standardHole Surface.standardCentre Surface.standardRadius
    profileTwo
  rw [Fin.prod_univ_two]
  rcases abs_choice x with h | h <;> rw [h] <;> norm_num <;> ring_nf

/-- The edges are in order, and strictly so inside the disc. -/
theorem lowerEdge_le_upperEdge {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    lowerEdge x ≤ upperEdge x ∧ (x ^ 2 < 1 → lowerEdge x < upperEdge x) := by
  have h0 : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have h1 : 1 / 36 - (|x| - 1 / 2) ^ 2 < 1 - x ^ 2 := by
    have : |x| ≤ 1 := abs_le.2 hx
    nlinarith [sq_abs x]
  refine ⟨Real.sqrt_le_sqrt (max_le h0 h1.le), fun h => ?_⟩
  exact Real.sqrt_lt_sqrt (le_max_left _ _) (max_lt (by linarith) h1)

/-- The square of `|y|` lies between the squares of the edges. -/
theorem ordinate_mem {r : ℝ × ℝ} (hr : r ∈ rect) :
    lowerEdge r.1 ≤ ordinate r ∧ ordinate r ≤ upperEdge r.1 := by
  have h := (lowerEdge_le_upperEdge hr.1).1
  have hs := hr.2
  unfold ordinate
  constructor <;> nlinarith [hs.1, hs.2]

/-- The profile is non-negative on the rectangle. -/
theorem profileTwo_nonneg {r : ℝ × ℝ} (hr : r ∈ rect) : 0 ≤ profileTwo r.1 (ordinate r ^ 2) := by
  obtain ⟨hl, hu⟩ := ordinate_mem hr
  have hx := hr.1
  have h0 : 0 ≤ lowerEdge r.1 := Real.sqrt_nonneg _
  have hu2 : ordinate r ^ 2 ≤ 1 - r.1 ^ 2 := by
    rw [← Real.sq_sqrt (show (0 : ℝ) ≤ 1 - r.1 ^ 2 by nlinarith [hx.1, hx.2])]
    exact pow_le_pow_left₀ (h0.trans hl) hu 2
  have hl2 : 1 / 36 - (|r.1| - 1 / 2) ^ 2 ≤ ordinate r ^ 2 := by
    refine le_trans (le_max_right 0 _) ?_
    rw [← Real.sq_sqrt (le_max_left 0 (1 / 36 - (|r.1| - 1 / 2) ^ 2))]
    exact pow_le_pow_left₀ h0 hl 2
  exact mul_nonneg (mul_nonneg (by linarith) (by linarith))
    (by nlinarith [abs_nonneg r.1, sq_nonneg (ordinate r)])

/-- The sign of a quadrant. -/
def signOf (ε : Bool) : ℝ := if ε then 1 else -1

/-- The sign squares to one. -/
theorem signOf_sq (ε : Bool) : signOf ε ^ 2 = 1 := by cases ε <;> simp [signOf]

/-- The quadrant of the signs `ε` of `y` and `δ` of `z`, parametrised by the rectangle. -/
def quadrant (ε δ : Bool) : C(rect, Surface.standard 2) where
  toFun r := ⟨!₂[r.1.1, signOf ε * ordinate r, signOf δ * √(profileTwo r.1.1 (ordinate r ^ 2))],
    (standardEq_two_iff _ _ _).2 (by
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, mul_pow, signOf_sq, one_mul, Real.sq_sqrt (profileTwo_nonneg r.2)])⟩
  continuous_toFun := by
    unfold ordinate profileTwo lowerEdge upperEdge
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
    fin_cases i <;> simp <;> fun_prop

/-- Two points of quadrants are equal when their three coordinates are. -/
theorem quadrant_eq_iff {ε δ ε' δ' : Bool} {r r' : rect} :
    quadrant ε δ r = quadrant ε' δ' r' ↔ r.1.1 = r'.1.1 ∧
      signOf ε * ordinate r = signOf ε' * ordinate r' ∧
      signOf δ * √(profileTwo r.1.1 (ordinate r ^ 2)) =
        signOf δ' * √(profileTwo r'.1.1 (ordinate r' ^ 2)) := by
  refine ⟨fun h => ?_, fun ⟨h0, h1, h2⟩ => Subtype.ext (PiLp.ext fun i => ?_)⟩
  · have e := fun i : Fin 3 => congrArg (fun q : Surface.standard 2 =>
      (q : EuclideanSpace ℝ (Fin 3)) i) h
    exact ⟨by simpa [quadrant] using e 0, by simpa [quadrant] using e 1,
      by simpa [quadrant] using e 2⟩
  · fin_cases i
    exacts [h0, h1, h2]

/-- The quadrants cover the surface. -/
theorem exists_quadrant_eq (q : Surface.standard 2) : ∃ ε δ r, quadrant ε δ r = q := by
  set x := (q : EuclideanSpace ℝ (Fin 3)) 0
  set y := (q : EuclideanSpace ℝ (Fin 3)) 1
  set z := (q : EuclideanSpace ℝ (Fin 3)) 2
  have h : Surface.StandardEq 2 x y z := q.2
  have hd := h.disc_nonneg
  have hx : x ∈ Icc (-1 : ℝ) 1 := by
    have := h.sq_le_one
    constructor <;> nlinarith
  have hyu : |y| ≤ upperEdge x := Real.abs_le_sqrt (by linarith)
  have hyl : lowerEdge x ≤ |y| := by
    refine Real.sqrt_le_iff.2 ⟨abs_nonneg y, max_le (sq_nonneg _) ?_⟩
    have h0 := h.standardHole_nonneg 0
    have h1 := h.standardHole_nonneg 1
    unfold Surface.standardHole Surface.standardCentre Surface.standardRadius at h0 h1
    norm_num at h0 h1
    rw [sq_abs]
    rcases abs_choice x with e | e <;> rw [e] <;> nlinarith
  obtain ⟨s, hs, he⟩ : ∃ s ∈ Icc (0 : ℝ) 1, ordinate (x, s) = |y| := by
    rcases (lowerEdge_le_upperEdge hx).1.eq_or_lt with e | e
    · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      simp only [ordinate, zero_mul, add_zero]
      exact le_antisymm hyl (e ▸ hyu)
    · refine ⟨(|y| - lowerEdge x) / (upperEdge x - lowerEdge x),
        ⟨div_nonneg (by linarith) (by linarith), ?_⟩, ?_⟩
      · rw [div_le_one (by linarith)]
        linarith
      · simp only [ordinate]
        rw [div_mul_cancel₀ _ (by linarith : upperEdge x - lowerEdge x ≠ 0)]
        ring
  have hsign : ∀ w : ℝ, ∃ ε, signOf ε * |w| = w := fun w => by
    rcases abs_choice w with e | e
    exacts [⟨true, by simp [signOf, e]⟩, ⟨false, by simp [signOf, e]⟩]
  obtain ⟨ε, hε⟩ := hsign y
  obtain ⟨δ, hδ⟩ := hsign z
  refine ⟨ε, δ, ⟨(x, s), hx, hs⟩, Subtype.ext (PiLp.ext fun i => ?_)⟩
  fin_cases i
  · rfl
  · show signOf ε * ordinate (x, s) = y
    rw [he, hε]
  · show signOf δ * √(profileTwo x (ordinate (x, s) ^ 2)) = z
    rw [he, sq_abs, ← (standardEq_two_iff x y z).1 h, Real.sqrt_sq_eq_abs, hδ]

/-- The half turn exchanges opposite quadrants. -/
theorem standardRot_quadrant (ε δ : Bool) (r : rect) :
    Surface.Hyperelliptic.standardRot 2 (quadrant ε δ r) = quadrant (!ε) (!δ) r := by
  apply Subtype.ext
  ext i
  fin_cases i
  · exact Surface.Hyperelliptic.standardRot_apply_zero 2 _
  · refine (Surface.Hyperelliptic.standardRot_apply_one 2 _).trans ?_
    cases ε <;> simp [quadrant, signOf]
  · refine (Surface.Hyperelliptic.standardRot_apply_two 2 _).trans ?_
    cases δ <;> simp [quadrant, signOf]

/-- Where `y = 0` the sign of `y` does not matter. -/
theorem quadrant_flip_y {r : rect} (h : ordinate r = 0) (δ ε ε' : Bool) :
    quadrant ε δ r = quadrant ε' δ r :=
  quadrant_eq_iff.2 ⟨rfl, by rw [h, mul_zero, mul_zero], rfl⟩

/-- Where `z = 0` the sign of `z` does not matter. -/
theorem quadrant_flip_z {r : rect} (h : profileTwo r.1.1 (ordinate r ^ 2) = 0) (ε δ δ' : Bool) :
    quadrant ε δ r = quadrant ε δ' r :=
  quadrant_eq_iff.2 ⟨rfl, rfl, by rw [h, Real.sqrt_zero, mul_zero, mul_zero]⟩

/-- Where both coordinates vanish all four quadrants meet. -/
theorem quadrant_flip_both {r : rect} (h : ordinate r = 0)
    (h' : profileTwo r.1.1 (ordinate r ^ 2) = 0) (ε δ ε' δ' : Bool) :
    quadrant ε δ r = quadrant ε' δ' r :=
  (quadrant_flip_y h δ ε ε').trans (quadrant_flip_z h' ε' δ δ')

/-- The lower edge is zero exactly off the open holes. -/
theorem lowerEdge_eq_zero_iff (x : ℝ) : lowerEdge x = 0 ↔ |x| ≤ 1 / 3 ∨ 2 / 3 ≤ |x| := by
  rw [lowerEdge, Real.sqrt_eq_zero (le_max_left _ _), max_eq_left_iff]
  constructor
  · intro h
    by_contra hc
    push Not at hc
    nlinarith
  · rintro (h | h) <;> nlinarith [abs_nonneg x]

/-- The points of the rectangle with `y = 0`. -/
theorem ordinate_eq_zero {r : rect} (h : ordinate r = 0) :
    r.1.1 = -1 ∨ r.1.1 = 1 ∨ (r.1.2 = 0 ∧ (|r.1.1| ≤ 1 / 3 ∨ 2 / 3 ≤ |r.1.1|)) := by
  rcases (show r.1.1 ^ 2 ≤ 1 by nlinarith [r.2.1.1, r.2.1.2]).eq_or_lt with e | e
  · rcases sq_eq_one_iff.1 e with e' | e'
    exacts [Or.inr (Or.inl e'), Or.inl e']
  · have hlt := (lowerEdge_le_upperEdge r.2.1).2 e
    have h0 : 0 ≤ lowerEdge r.1.1 := Real.sqrt_nonneg _
    unfold ordinate at h
    have hs := r.2.2.1
    have h1 : r.1.2 = 0 := by
      by_contra hne
      have : 0 < r.1.2 * (upperEdge r.1.1 - lowerEdge r.1.1) :=
        mul_pos (lt_of_le_of_ne hs (Ne.symm hne)) (by linarith)
      linarith
    refine Or.inr (Or.inr ⟨h1, (lowerEdge_eq_zero_iff _).1 ?_⟩)
    rwa [h1, zero_mul, add_zero] at h

/-- The points of the rectangle with `z = 0`. -/
theorem profileTwo_ordinate_eq_zero {r : rect} (h : profileTwo r.1.1 (ordinate r ^ 2) = 0) :
    r.1.1 = -1 ∨ r.1.1 = 1 ∨ r.1.2 = 1 ∨
      (r.1.2 = 0 ∧ 1 / 3 ≤ |r.1.1| ∧ |r.1.1| ≤ 2 / 3) := by
  rcases (show r.1.1 ^ 2 ≤ 1 by nlinarith [r.2.1.1, r.2.1.2]).eq_or_lt with e | e
  · rcases sq_eq_one_iff.1 e with e' | e'
    exacts [Or.inr (Or.inl e'), Or.inl e']
  · have hlt := (lowerEdge_le_upperEdge r.2.1).2 e
    have h0 : 0 ≤ lowerEdge r.1.1 := Real.sqrt_nonneg _
    obtain ⟨hl, hu⟩ := ordinate_mem r.2
    refine Or.inr (Or.inr ?_)
    rcases mul_eq_zero.1 h with h' | h'
    · rcases mul_eq_zero.1 h' with h'' | h''
      · left
        have hy : ordinate r = upperEdge r.1.1 := by
          rw [upperEdge, show 1 - r.1.1 ^ 2 = ordinate r ^ 2 by linarith,
            Real.sqrt_sq (h0.trans hl)]
        unfold ordinate at hy
        nlinarith
      · right
        have hm : 0 ≤ 1 / 36 - (|r.1.1| - 1 / 2) ^ 2 := by nlinarith [sq_nonneg (ordinate r)]
        have hy : ordinate r = lowerEdge r.1.1 := by
          rw [lowerEdge, max_eq_right hm,
            show 1 / 36 - (|r.1.1| - 1 / 2) ^ 2 = ordinate r ^ 2 by linarith,
            Real.sqrt_sq (h0.trans hl)]
        unfold ordinate at hy
        exact ⟨(mul_eq_zero.1 (by linarith : r.1.2 * (upperEdge r.1.1 - lowerEdge r.1.1) = 0)
          ).resolve_right (by linarith), by nlinarith, by nlinarith⟩
    · nlinarith [abs_nonneg r.1.1, sq_nonneg (ordinate r)]

/-- Equal points of the quadrants over an `x` inside the disc come from one point of the
rectangle. -/
theorem eq_of_quadrant_eq {ε δ ε' δ' : Bool} {r r' : rect}
    (h : quadrant ε δ r = quadrant ε' δ' r') (hx : r.1.1 ^ 2 < 1) : r = r' := by
  obtain ⟨e0, e1, -⟩ := quadrant_eq_iff.1 h
  have h0 : ∀ s : rect, 0 ≤ ordinate s := fun s =>
    (Real.sqrt_nonneg _).trans (ordinate_mem s.2).1
  have ey : ordinate r = ordinate r' := by
    have := congrArg (· ^ 2) e1
    simp only [mul_pow, signOf_sq, one_mul] at this
    exact (pow_left_inj₀ (h0 r) (h0 r') two_ne_zero).1 this
  unfold ordinate at ey
  rw [← e0] at ey
  have hlt := (lowerEdge_le_upperEdge r.2.1).2 hx
  exact Subtype.ext (Prod.ext e0 (mul_right_cancel₀ (by linarith : upperEdge r.1.1 -
    lowerEdge r.1.1 ≠ 0) (by linarith)))

/-- On the bottom side of the rectangle off the open holes `y` vanishes. -/
theorem ordinate_of_bottom {r : rect} (h : r.1.2 = 0)
    (hx : |r.1.1| ≤ 1 / 3 ∨ 2 / 3 ≤ |r.1.1|) : ordinate r = 0 := by
  rw [ordinate, h, zero_mul, add_zero]
  exact (lowerEdge_eq_zero_iff _).2 hx

/-- On the bottom side of the rectangle over the holes `z` vanishes. -/
theorem profileTwo_of_bottom {r : rect} (h : r.1.2 = 0)
    (hx : 1 / 3 ≤ |r.1.1| ∧ |r.1.1| ≤ 2 / 3) : profileTwo r.1.1 (ordinate r ^ 2) = 0 := by
  have hm : 0 ≤ 1 / 36 - (|r.1.1| - 1 / 2) ^ 2 := by nlinarith
  rw [ordinate, h, zero_mul, add_zero, lowerEdge, max_eq_right hm, Real.sq_sqrt hm, profileTwo]
  ring

/-- On the top side of the rectangle `z` vanishes. -/
theorem profileTwo_of_top {r : rect} (h : r.1.2 = 1) : profileTwo r.1.1 (ordinate r ^ 2) = 0 := by
  have h1 : ordinate r = upperEdge r.1.1 := by rw [ordinate, h]; ring
  rw [h1, upperEdge, Real.sq_sqrt (by nlinarith [r.2.1.1, r.2.1.2]), profileTwo]
  ring

/-- On the two short sides both coordinates vanish. -/
theorem zero_of_sq_eq_one {r : rect} (h : r.1.1 ^ 2 = 1) :
    ordinate r = 0 ∧ profileTwo r.1.1 (ordinate r ^ 2) = 0 := by
  have hu : upperEdge r.1.1 = 0 := by rw [upperEdge, h, sub_self, Real.sqrt_zero]
  obtain ⟨hl, hu'⟩ := ordinate_mem r.2
  have h0 : ordinate r = 0 :=
    le_antisymm (hu ▸ hu') ((Real.sqrt_nonneg _).trans hl)
  refine ⟨h0, ?_⟩
  rw [h0, profileTwo, h]
  ring

end QuantisationTheory.HyperellipticKernel

end
