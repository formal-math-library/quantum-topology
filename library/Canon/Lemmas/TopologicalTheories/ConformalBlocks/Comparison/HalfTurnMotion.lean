/-
The half twists as motions of the plane opposite the first standard point.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.PlanarLetters

/-!
# The half twists as motions of the plane

In the chart opposite the first standard point the motion of the half twist of two other
neighbours fixes the other marks with their germs; the two marks run round a circle which is
symmetric to the real axis, the left one below it, and their upward rays have turned by no angle
at the end.

## Main definitions and results

* `BordismB.MarkedSurface.IsPairTrack x i P`: the two neighbours change places counterclockwise,
  between each other on the real axis, and the rest stand still.
* `BordismB.MarkedSurface.exists_halfTurn_motion`: the motion of a half twist in the chart.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Filter Set
open FarTopology.ConformalBlocks.PlanarMotion

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

noncomputable section

namespace BordismB

namespace MarkedSurface

variable {m : ℕ}

/-- The left one of the neighbours numbered by `i`. -/
def leftMark (i : Fin (m - 1)) : Fin m :=
  ⟨i.val, by omega⟩

/-- The right one of the neighbours numbered by `i`. -/
def rightMark (i : Fin (m - 1)) : Fin m :=
  ⟨i.val + 1, by omega⟩

/-- The left neighbour is not the right one. -/
theorem leftMark_ne_rightMark (i : Fin (m - 1)) : leftMark i ≠ rightMark i := fun h => by
  simpa [leftMark, rightMark] using congrArg Fin.val h

/-- The point after the left neighbour is the right one. -/
theorem succ_leftMark_add_one (i : Fin (m - 1)) :
    (leftMark i).succ + 1 = (rightMark i).succ := by
  refine Fin.ext ?_
  rw [Fin.val_add_one_of_lt (Fin.lt_def.2 ?_)]
  · simp [leftMark, rightMark]
  · simp [leftMark]
    omega

/-- The tracks `P` let the two neighbours of real increasing points `x` change places, the left
one below the real axis and both between their places, and leave the rest where they are. -/
structure IsPairTrack (x : Fin m → ℝ) (i : Fin (m - 1)) (P : Fin m → ℝ → ℂ) : Prop where
  rest : ∀ l, l ≠ leftMark i → l ≠ rightMark i → ∀ t, P l t = x l
  re_mem : ∀ l, l = leftMark i ∨ l = rightMark i →
    ∀ t ∈ Icc (0 : ℝ) 1, (P l t).re ∈ Icc (x (leftMark i)) (x (rightMark i))
  left_im : ∀ t ∈ Ioo (0 : ℝ) 1, (P (leftMark i) t).im < 0
  right_im : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < (P (rightMark i) t).im
  start : ∀ l, P l 0 = x l
  finish : ∀ l, P l 1 = x (_root_.Equiv.swap (leftMark i) (rightMark i) l)

/-- Between two such tracks the straight paths keep the points apart. -/
theorem IsPairTrack.injective_segment {x : Fin m → ℝ} (hx : StrictMono x) {i : Fin (m - 1)}
    {P Q : Fin m → ℝ → ℂ} (hP : IsPairTrack x i P) (hQ : IsPairTrack x i Q) {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    Function.Injective fun l => (1 - s) • P l t + s • Q l t := by
  have hs' : (0 : ℝ) ≤ 1 - s := by linarith [hs.2]
  have hone : ∀ z : ℂ, (1 - s) • z + s • z = z := fun z => by
    rw [← add_smul, sub_add_cancel, one_smul]
  have hre : ∀ l, l = leftMark i ∨ l = rightMark i →
      ((1 - s) • P l t + s • Q l t).re ∈ Icc (x (leftMark i)) (x (rightMark i)) := fun l hl => by
    simpa using convex_Icc _ _ (hP.re_mem l hl t ht) (hQ.re_mem l hl t ht) hs' hs.1 (by ring)
  have hout : ∀ l, l ≠ leftMark i → l ≠ rightMark i →
      x l ∉ Icc (x (leftMark i)) (x (rightMark i)) := fun l h₁ h₂ h => by
    have e₁ := hx.le_iff_le.1 h.1
    have e₂ := hx.le_iff_le.1 h.2
    simp only [Fin.le_def, leftMark, rightMark] at e₁ e₂
    rcases Nat.eq_or_lt_of_le e₁ with e | e
    · exact h₁ (Fin.ext e.symm)
    · exact h₂ (Fin.ext (by simp only [rightMark]; omega))
  have hpair : (1 - s) • P (leftMark i) t + s • Q (leftMark i) t ≠
      (1 - s) • P (rightMark i) t + s • Q (rightMark i) t := by
    rcases ht.1.eq_or_lt with rfl | h0
    · simp only [hP.start, hQ.start, hone]
      exact fun h => leftMark_ne_rightMark i (hx.injective (Complex.ofReal_injective h))
    rcases ht.2.eq_or_lt with rfl | h1
    · simp only [hP.finish, hQ.finish, hone]
      exact fun h => leftMark_ne_rightMark i
        ((_root_.Equiv.swap _ _).injective (hx.injective (Complex.ofReal_injective h)))
    intro h
    have e := congrArg Complex.im h
    simp only [Complex.add_im, Complex.smul_im, smul_eq_mul] at e
    have a1 := hP.left_im t ⟨h0, h1⟩
    have a2 := hP.right_im t ⟨h0, h1⟩
    have a3 := hQ.left_im t ⟨h0, h1⟩
    have a4 := hQ.right_im t ⟨h0, h1⟩
    rcases hs.1.eq_or_lt with rfl | h2
    · simp at e
      linarith
    nlinarith
  intro l l' h
  simp only at h
  by_cases hl : l = leftMark i ∨ l = rightMark i <;>
    by_cases hl' : l' = leftMark i ∨ l' = rightMark i
  · rcases hl with rfl | rfl <;> rcases hl' with rfl | rfl
    · rfl
    · exact absurd h hpair
    · exact absurd h.symm hpair
    · rfl
  · rw [not_or] at hl'
    refine absurd (hre l hl) ?_
    rw [h, hP.rest l' hl'.1 hl'.2, hQ.rest l' hl'.1 hl'.2, hone, Complex.ofReal_re]
    exact hout l' hl'.1 hl'.2
  · rw [not_or] at hl
    refine absurd (hre l' hl') ?_
    rw [← h, hP.rest l hl.1 hl.2, hQ.rest l hl.1 hl.2, hone, Complex.ofReal_re]
    exact hout l hl.1 hl.2
  · rw [not_or] at hl hl'
    rw [hP.rest l hl.1 hl.2, hQ.rest l hl.1 hl.2, hP.rest l' hl'.1 hl'.2,
      hQ.rest l' hl'.1 hl'.2, hone, hone] at h
    exact hx.injective (Complex.ofReal_injective h)

/-- The real coordinate of a mark. -/
def markCoord (m : ℕ) (l : Fin m) : ℝ :=
  Real.tan ((standardAngle (m + 1) l.succ - Real.pi) / 2)

/-- The mark is its coordinate. -/
theorem markPoint_eq (l : Fin m) : markPoint m l = (markCoord m l : ℂ) :=
  rfl

/-- The marks increase along the real axis. -/
theorem strictMono_markCoord (m : ℕ) : StrictMono (markCoord m) := fun k l h => by
  have hk : (0 : ℝ) < (m + 1 : ℕ) := by positivity
  have e1 : 0 < standardAngle (m + 1) k.succ := by
    rw [standardAngle]
    exact div_pos (mul_pos Real.two_pi_pos (by simp; positivity)) hk
  have e2 : standardAngle (m + 1) l.succ < 2 * Real.pi := by
    rw [standardAngle, div_lt_iff₀ hk]
    have : (((l.succ : Fin (m + 1)) : ℕ) : ℝ) < (m + 1 : ℕ) := by
      exact_mod_cast (l.succ : Fin (m + 1)).is_lt
    nlinarith [Real.pi_pos]
  have e3 : standardAngle (m + 1) k.succ < standardAngle (m + 1) l.succ := by
    rw [standardAngle, standardAngle]
    refine div_lt_div_of_pos_right (mul_lt_mul_of_pos_left ?_ Real.two_pi_pos) hk
    exact_mod_cast Fin.succ_lt_succ_iff.2 h
  exact Real.tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith) (by linarith) (by linarith)

/-- The imaginary part of a real Möbius image of a point of a circle about `0`. -/
theorem im_equatorMobius (k s φ : ℝ) :
    (equatorMobius k ((s : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))).im =
      s * Real.sin φ * (1 + k ^ 2) /
        ((1 - k * (s * Real.cos φ)) ^ 2 + (k * (s * Real.sin φ)) ^ 2) := by
  rw [equatorMobius, Complex.div_im, ← sub_div, Complex.normSq_apply]
  simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  ring

/-- On the way the left point is below the axis. -/
theorem im_equatorMobius_neg {k s φ : ℝ} (hs : s < 0) (hks : |k * s| < 1)
    (hφ : φ ∈ Ioo 0 Real.pi) :
    (equatorMobius k ((s : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))).im < 0 := by
  rw [im_equatorMobius]
  have hN : 0 < (1 - k * (s * Real.cos φ)) ^ 2 + (k * (s * Real.sin φ)) ^ 2 := by
    have : |k * (s * Real.cos φ)| < 1 := by
      rw [← mul_assoc, abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one φ)).trans_lt hks
    have : 0 < 1 - k * (s * Real.cos φ) := by linarith [(abs_lt.1 this).2]
    positivity
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos hs (Real.sin_pos_of_pos_of_lt_pi hφ.1 hφ.2)) (by positivity)) hN

/-- On the way the right point is above the axis. -/
theorem im_equatorMobius_pos {k s φ : ℝ} (hs : 0 < s) (hks : |k * s| < 1)
    (hφ : φ ∈ Ioo 0 Real.pi) :
    0 < (equatorMobius k ((s : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))).im := by
  have h := im_equatorMobius_neg (k := k) (neg_lt_zero.2 hs) (by simpa [abs_mul] using hks) hφ
  rw [im_equatorMobius] at h ⊢
  have h2 : (1 - k * (-s * Real.cos φ)) ^ 2 + (k * (-s * Real.sin φ)) ^ 2 > 0 := by
    have : |k * (-s * Real.cos φ)| < 1 := by
      rw [← mul_assoc, abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one φ)).trans_lt
        (by simpa [abs_mul] using hks)
    have : 0 < 1 - k * (-s * Real.cos φ) := by linarith [(abs_lt.1 this).2]
    positivity
  have hN : 0 < (1 - k * (s * Real.cos φ)) ^ 2 + (k * (s * Real.sin φ)) ^ 2 := by
    have : |k * (s * Real.cos φ)| < 1 := by
      rw [← mul_assoc, abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one φ)).trans_lt hks
    have : 0 < 1 - k * (s * Real.cos φ) := by linarith [(abs_lt.1 this).2]
    positivity
  exact div_pos (mul_pos (mul_pos hs (Real.sin_pos_of_pos_of_lt_pi hφ.1 hφ.2)) (by positivity)) hN

/-- The points of the circle of radius `r` go between the images of its two real points. -/
theorem re_equatorMobius_mem {k r s : ℝ} (hr : 0 < r) (hkr : |k * r| < 1) (hs : |s| = r) (φ : ℝ) :
    (equatorMobius k ((s : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))).re ∈
      Icc (equatorMobius k ((-r : ℝ) : ℂ)).re (equatorMobius k (r : ℂ)).re := by
  set u := s * Real.cos φ with hu
  set v := s * Real.sin φ with hv
  have hsq : s ^ 2 = r ^ 2 := by rw [← hs, sq_abs]
  have huv : u ^ 2 + v ^ 2 = r ^ 2 := by
    rw [← hsq, hu, hv]
    linear_combination s ^ 2 * Real.cos_sq_add_sin_sq φ
  have hu' : |u| ≤ r := by
    rw [hu, abs_mul, hs]
    exact mul_le_of_le_one_right hr.le (Real.abs_cos_le_one φ)
  obtain ⟨hu1, hu2⟩ := abs_le.1 hu'
  obtain ⟨hk1, hk2⟩ := abs_lt.1 hkr
  have hku : |k * u| < 1 := by
    rw [abs_mul]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hu' (abs_nonneg k)) ?_
    rwa [abs_mul, abs_of_pos hr] at hkr
  have h1 : 0 < 1 - k * u := by linarith [(abs_lt.1 hku).2]
  have hD : 0 < (1 - k * u) ^ 2 + (k * v) ^ 2 := by positivity
  have hre : (equatorMobius k ((s : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))).re =
      ((u + k) * (1 - k * u) - k * v ^ 2) / ((1 - k * u) ^ 2 + (k * v) ^ 2) := by
    rw [equatorMobius, Complex.div_re, ← add_div, Complex.normSq_apply, hu, hv]
    simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    ring
  have hA : (equatorMobius k ((-r : ℝ) : ℂ)).re = (-r + k) / (1 + k * r) := by
    rw [equatorMobius, show ((-r : ℝ) : ℂ) + (k : ℂ) = ((-r + k : ℝ) : ℂ) by push_cast; ring,
      show (1 : ℂ) - (k : ℂ) * ((-r : ℝ) : ℂ) = ((1 + k * r : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_div, Complex.ofReal_re]
  have hB : (equatorMobius k (r : ℂ)).re = (r + k) / (1 - k * r) := by
    rw [equatorMobius, show (r : ℂ) + (k : ℂ) = ((r + k : ℝ) : ℂ) by push_cast; ring,
      show (1 : ℂ) - (k : ℂ) * (r : ℂ) = ((1 - k * r : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_div, Complex.ofReal_re]
  rw [hre, hA, hB]
  constructor
  · rw [div_le_div_iff₀ (by linarith) hD]
    have e : ((u + k) * (1 - k * u) - k * v ^ 2) * (1 + k * r) -
        (-r + k) * ((1 - k * u) ^ 2 + (k * v) ^ 2) = (u + r) * (1 + k ^ 2) * (1 - k * r) := by
      linear_combination (-(k * (1 + k * r)) + k ^ 2 * (r - k)) * huv
    nlinarith [mul_nonneg (mul_nonneg (show 0 ≤ u + r by linarith)
      (show (0 : ℝ) ≤ 1 + k ^ 2 by positivity)) (show (0 : ℝ) ≤ 1 - k * r by linarith)]
  · rw [div_le_div_iff₀ hD (by linarith)]
    have e : (r + k) * ((1 - k * u) ^ 2 + (k * v) ^ 2) -
        ((u + k) * (1 - k * u) - k * v ^ 2) * (1 - k * r) =
        (r - u) * (1 + k ^ 2) * (1 + k * r) := by
      linear_combination (k ^ 2 * (r + k) + k * (1 - k * r)) * huv
    nlinarith [mul_nonneg (mul_nonneg (show 0 ≤ r - u by linarith)
      (show (0 : ℝ) ≤ 1 + k ^ 2 by positivity)) (show (0 : ℝ) ≤ 1 + k * r by linarith)]

/-- The conjugated turns of a cap of a point and of the cap of its pair, at that point. -/
theorem hasDerivAt_pairTurn {k s : ℝ} (hks : |k * s| < 1) (τ : ℝ) :
    HasDerivAt (fun w => equatorMobius k (equatorMobius s (equatorMobius (-s)
        (equatorMobius (-k) w) * Complex.exp ((-(Real.pi * τ) : ℝ) * Complex.I)) *
          Complex.exp ((Real.pi * τ : ℝ) * Complex.I)))
      (((1 - (k : ℂ) * s) /
        (1 - (k : ℂ) * (s * Complex.exp ((Real.pi * τ : ℝ) * Complex.I)))) ^ 2)
      (equatorMobius k (s : ℂ)) := by
  set E := Complex.exp ((Real.pi * τ : ℝ) * Complex.I) with hE
  set E' := Complex.exp ((-(Real.pi * τ) : ℝ) * Complex.I) with hE'
  have hEE : E' * E = 1 := by
    rw [hE, hE', ← Complex.exp_add]
    simp
  have hn : ∀ u : ℂ, ‖u‖ = 1 → 1 - (k : ℂ) * (s * u) ≠ 0 := fun u hu h => by
    have h1 : (1 : ℂ) = (k : ℂ) * (s * u) := sub_eq_zero.1 h
    have h2 := congrArg norm h1
    rw [norm_mul, norm_mul, hu, Complex.norm_real, Complex.norm_real, norm_one, mul_one,
      Real.norm_eq_abs, Real.norm_eq_abs, ← abs_mul] at h2
    linarith
  have h1 : 1 - (k : ℂ) * (s : ℂ) ≠ 0 := by simpa using hn 1 (by simp)
  have h5 : 1 - (k : ℂ) * (s * E) ≠ 0 := hn E (Complex.norm_exp_ofReal_mul_I _)
  have hk2 : (1 : ℂ) + (k : ℂ) ^ 2 ≠ 0 := by
    have : (1 + k ^ 2 : ℝ) ≠ 0 := by positivity
    exact_mod_cast this
  have hs2 : (1 : ℂ) + (s : ℂ) ^ 2 ≠ 0 := by
    have : (1 + s ^ 2 : ℝ) ≠ 0 := by positivity
    exact_mod_cast this
  have hx : 1 - ((-k : ℝ) : ℂ) * equatorMobius k (s : ℂ) = (1 + (k : ℂ) ^ 2) / (1 - k * s) := by
    rw [equatorMobius, eq_div_iff h1, sub_mul, mul_assoc, div_mul_cancel₀ _ h1]
    push_cast
    ring
  have hx0 : 1 - ((-k : ℝ) : ℂ) * equatorMobius k (s : ℂ) ≠ 0 := hx ▸ div_ne_zero hk2 h1
  have hv1 : equatorMobius (-k) (equatorMobius k (s : ℂ)) = s := by
    have h := equatorMobius_equatorMobius_neg (-k) (w := (s : ℂ)) (by simpa using h1)
    rwa [neg_neg] at h
  have hss : 1 - ((-s : ℝ) : ℂ) * (s : ℂ) ≠ 0 := by
    push_cast
    rwa [neg_mul, sub_neg_eq_add, ← sq]
  have hv2 : equatorMobius (-s) (s : ℂ) = 0 := by simp [equatorMobius]
  have hv4 : equatorMobius s 0 = (s : ℂ) := by simp [equatorMobius]
  have d2 := HasDerivAt.comp_of_eq _ (hasDerivAt_equatorMobius hss)
    (hasDerivAt_equatorMobius hx0) hv1.symm
  have d4 := HasDerivAt.comp_of_eq _ (hasDerivAt_equatorMobius (k := s) (z := 0) (by simp))
    (d2.mul_const E') (by simp [hv1, hv2])
  have d5 := HasDerivAt.comp_of_eq _ (hasDerivAt_equatorMobius h5) (d4.mul_const E)
    (by simp [hv1, hv2, hv4])
  refine d5.congr_deriv ?_
  rw [hx]
  push_cast
  simp only [neg_sq, neg_mul, sub_neg_eq_add, mul_zero, sub_zero, ← sq, one_pow, div_one]
  field_simp
  linear_combination ((1 - (k : ℂ) * (s * E)) ^ 2)⁻¹ * hEE

/-- A small cap fixes what is outside it. -/
theorem pointCap_of_le {n : ℕ} [NeZero n] (j : Fin n) (c : ℝ)
    {p : (ClosedOrientedManifold.sphere 2).carrier}
    (hp : ⟪Surface.equatorPoint (standardAngle n j), p.1⟫ ≤ Real.cos (Real.pi / (2 * n))) :
    pointCap n j c p = p :=
  Subtype.ext ((pointCap_val _ _ c p).trans (Surface.equatorTurn_of_cos_eq_one
    (by rw [capAngle_of_ge (cos_pointRadius n) hp, Real.cos_zero])))

/-- A small cap fixes its centre. -/
theorem pointCap_standardPoint {n : ℕ} [NeZero n] (j : Fin n) (c : ℝ) :
    pointCap n j c (standardPoint n j) = standardPoint n j := by
  refine Subtype.ext ((pointCap_val n j c _).trans ?_)
  rw [standardPoint_val, Surface.equatorTurn_equatorPoint]

/-- Near another standard point a small cap fixes everything. -/
theorem eventually_pointCap_eq {n : ℕ} [NeZero n] {j l : Fin n} (h : j ≠ l) :
    ∀ᶠ p in 𝓝 (standardPoint n l), ⟪Surface.equatorPoint (standardAngle n j), p.1⟫ <
      Real.cos (Real.pi / (2 * n)) := by
  refine (isOpen_lt (continuous_const.inner continuous_subtype_val) continuous_const).mem_nhds ?_
  show ⟪_, (standardPoint n l).1⟫ < _
  rw [standardPoint_val, Surface.inner_equatorPoint]
  have hn : (2 : ℝ) ≤ n := by
    exact_mod_cast (by have := Fin.val_ne_of_ne h; omega : 2 ≤ n)
  refine (cos_standardAngle_sub_le h).trans_lt
    (Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) ?_ ?_)
  · rw [div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]
  · rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [Real.pi_pos]

/-- The tangent of half the angle of the middle of two neighbours from the opposite point. -/
def pairSlope (i : Fin (m - 1)) : ℝ :=
  Real.tan ((standardAngle (m + 1) (leftMark i).succ + Real.pi / (m + 1 : ℕ) - Real.pi) / 2)

/-- The tangent of a quarter of a step. -/
def pairRadius (m : ℕ) : ℝ :=
  Real.tan (Real.pi / (2 * (m + 1 : ℕ)))

/-- The middle and a step from it stay inside the chart. -/
theorem abs_pairSlope_mul_lt (i : Fin (m - 1)) :
    0 < pairRadius m ∧ |pairSlope i * pairRadius m| < 1 ∧
      Real.cos ((standardAngle (m + 1) (leftMark i).succ + Real.pi / (m + 1 : ℕ) - Real.pi) / 2) ≠ 0
        := by
  have hπ := Real.pi_pos
  have hn : (3 : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast (by have := i.isLt; omega : 3 ≤ m + 1)
  set q := Real.pi / (2 * (m + 1 : ℕ)) with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q < Real.pi / 2 := by
    rw [hq, div_lt_div_iff₀ (by positivity) two_pos]
    nlinarith
  set d := (standardAngle (m + 1) (leftMark i).succ + Real.pi / (m + 1 : ℕ) - Real.pi) / 2 with hd
  have hval : d = (2 * (i : ℕ) + 3 : ℝ) * q - Real.pi / 2 := by
    rw [hd, hq, standardAngle]
    simp [leftMark]
    field_simp
    ring
  have hi : (2 * (i : ℕ) + 3 : ℝ) ≤ 2 * (m + 1 : ℕ) - 3 := by
    have : (2 * (i : ℕ) + 6 : ℕ) ≤ 2 * (m + 1) := by omega
    have : (2 * (i : ℕ) + 6 : ℝ) ≤ 2 * (m + 1 : ℕ) := by exact_mod_cast this
    linarith
  have hi0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  have hd0 : -(Real.pi / 2 - q) < d := by rw [hval]; nlinarith
  have hd1 : d < Real.pi / 2 - q := by
    have e : (2 * (m + 1 : ℕ) : ℝ) * q = Real.pi := by
      rw [hq]
      field_simp
    rw [hval]
    nlinarith
  have hr : 0 < pairRadius m := Real.tan_pos_of_pos_of_lt_pi_div_two hq0 hq1
  refine ⟨hr, ?_, (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne'⟩
  have t1 : Real.tan d < (pairRadius m)⁻¹ := by
    rw [pairRadius, ← Real.tan_pi_div_two_sub]
    exact Real.tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith) (by linarith) hd1
  have t2 : -(pairRadius m)⁻¹ < Real.tan d := by
    rw [pairRadius, ← Real.tan_pi_div_two_sub, ← Real.tan_neg]
    exact Real.tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith) (by linarith) hd0
  rw [abs_mul, abs_of_pos hr, ← lt_div_iff₀ hr, one_div, abs_lt]
  exact ⟨t2, t1⟩

/-- Places of the two neighbours seen from their middle. -/
theorem exists_pairPlace (i : Fin (m - 1)) {l : Fin m} (hl : l = leftMark i ∨ l = rightMark i) :
    ∃ e : ℝ, (e = -(Real.pi / (m + 1 : ℕ)) ∧ l = leftMark i ∨
        e = Real.pi / (m + 1 : ℕ) ∧ l = rightMark i) ∧
      standardAngle (m + 1) l.succ =
        standardAngle (m + 1) (leftMark i).succ + Real.pi / (m + 1 : ℕ) + e ∧
      markPoint m l = equatorMobius (pairSlope i) (Real.tan (e / 2) : ℝ) ∧
      |pairSlope i * Real.tan (e / 2)| < 1 ∧ Real.cos (e / 2) ≠ 0 ∧
      Real.cos e = Real.cos (Real.pi / (m + 1 : ℕ)) := by
  obtain ⟨hr, hks, hc⟩ := abs_pairSlope_mul_lt i
  have hπ := Real.pi_pos
  have hhalf : Real.pi / (m + 1 : ℕ) / 2 = Real.pi / (2 * (m + 1 : ℕ)) := by
    rw [div_div, mul_comm]
  have hcq : Real.cos (Real.pi / (2 * (m + 1 : ℕ))) ≠ 0 := by
    intro h
    have := hr
    rw [pairRadius, Real.tan_eq_sin_div_cos, h, div_zero] at this
    exact lt_irrefl _ this
  obtain ⟨e, he, hang, hcos, htan, hce⟩ : ∃ e : ℝ,
      (e = -(Real.pi / (m + 1 : ℕ)) ∧ l = leftMark i ∨
        e = Real.pi / (m + 1 : ℕ) ∧ l = rightMark i) ∧
      standardAngle (m + 1) l.succ =
        standardAngle (m + 1) (leftMark i).succ + Real.pi / (m + 1 : ℕ) + e ∧
      Real.cos (e / 2) ≠ 0 ∧ |Real.tan (e / 2)| = pairRadius m ∧
      Real.cos e = Real.cos (Real.pi / (m + 1 : ℕ)) := by
    rcases hl with rfl | rfl
    · refine ⟨-(Real.pi / (m + 1 : ℕ)), .inl ⟨rfl, rfl⟩, by ring, ?_, ?_, Real.cos_neg _⟩
      · rwa [neg_div, Real.cos_neg, hhalf]
      · rw [neg_div, Real.tan_neg, abs_neg, hhalf]
        exact abs_of_pos hr
    · refine ⟨Real.pi / (m + 1 : ℕ), .inr ⟨rfl, rfl⟩, ?_, ?_, ?_, rfl⟩
      · simp [standardAngle, leftMark, rightMark]
        field_simp
        ring
      · rwa [hhalf]
      · rw [hhalf]
        exact abs_of_pos hr
  have hks' : |pairSlope i * Real.tan (e / 2)| < 1 := by
    rwa [abs_mul, htan, ← abs_of_pos hr, ← abs_mul]
  refine ⟨e, he, hang, injective_equatorChart Real.pi (Subtype.ext ?_), hks', hcos, hce⟩
  rw [equatorChart_markPoint]
  show (standardPoint (m + 1) l.succ).1 = chartVec Real.pi (equatorMobius (pairSlope i) _)
  have hne : 1 - (pairSlope i : ℂ) * (Real.tan (e / 2) : ℝ) ≠ 0 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_ne_zero]
    have := (abs_lt.1 hks').2
    linarith
  rw [pairSlope, ← equatorChart_add Real.pi hc (by exact hne), add_sub_cancel,
    chartVec_tan _ _ hcos, standardPoint_val, hang]

/-- Near one of its two points the motion of a half twist is the turn of its small cap and then
that of the pair. -/
theorem eventually_halfMotion_eq (i : Fin (m - 1)) {l : Fin m}
    (hl : l = leftMark i ∨ l = rightMark i) (τ : ℝ) :
    ∀ᶠ p in 𝓝 (standardPoint (m + 1) l.succ), halfMotion (m + 1) (leftMark i).succ τ p =
      pairCap (m + 1) (leftMark i).succ (Real.pi * τ)
        (pointCap (m + 1) l.succ (-(Real.pi * τ)) p) := by
  have hne : (leftMark i).succ ≠ (rightMark i).succ := fun h =>
    leftMark_ne_rightMark i (Fin.succ_injective _ h)
  rcases hl with rfl | rfl
  · have h := ((pointCap (m + 1) (leftMark i).succ (-(Real.pi * τ))).contMDiff.continuous.tendsto'
      _ _ (pointCap_standardPoint _ _)).eventually (eventually_pointCap_eq hne.symm)
    filter_upwards [h] with p hp
    rw [halfMotion_apply, succ_leftMark_add_one, neg_mul, pointCap_of_le _ _ hp.le]
  · filter_upwards [eventually_pointCap_eq hne] with p hp
    rw [halfMotion_apply, succ_leftMark_add_one, neg_mul, pointCap_of_le _ _ hp.le]

/-- At one of its two points the motion of a half twist, read in the chart, turns the mark round
the middle and has the derivative of the change of centre. -/
theorem hasFDerivAt_halfMotion (i : Fin (m - 1)) {l : Fin m} {e : ℝ}
    (hl : l = leftMark i ∨ l = rightMark i)
    (hang : standardAngle (m + 1) l.succ =
      standardAngle (m + 1) (leftMark i).succ + Real.pi / (m + 1 : ℕ) + e)
    (hmark : markPoint m l = equatorMobius (pairSlope i) (Real.tan (e / 2) : ℝ))
    (hks : |pairSlope i * Real.tan (e / 2)| < 1) (he : Real.cos (e / 2) ≠ 0)
    (hce : Real.cos e = Real.cos (Real.pi / (m + 1 : ℕ))) (τ : ℝ) {f : ℂ → ℂ}
    (hf : ∀ w, halfMotion (m + 1) (leftMark i).succ τ (equatorChart Real.pi w) =
      equatorChart Real.pi (f w)) :
    HasFDerivAt f (ContinuousLinearMap.mul ℝ ℂ
        (((1 - (pairSlope i : ℂ) * (Real.tan (e / 2) : ℝ)) / (1 - (pairSlope i : ℂ) *
          ((Real.tan (e / 2) : ℝ) * Complex.exp ((Real.pi * τ : ℝ) * Complex.I)))) ^ 2))
        (markPoint m l) ∧
      f (markPoint m l) = equatorMobius (pairSlope i)
        ((Real.tan (e / 2) : ℝ) * Complex.exp ((Real.pi * τ : ℝ) * Complex.I)) := by
  obtain ⟨-, -, hc⟩ := abs_pairSlope_mul_lt i
  set k := pairSlope i with hk
  set s := Real.tan (e / 2) with hs
  set μ := standardAngle (m + 1) (leftMark i).succ + Real.pi / (m + 1 : ℕ) with hμ
  set E := Complex.exp ((Real.pi * τ : ℝ) * Complex.I) with hE
  set E' := Complex.exp ((-(Real.pi * τ) : ℝ) * Complex.I) with hE'
  set x : ℂ := equatorMobius k (s : ℂ) with hx
  have hn : ∀ u : ℂ, ‖u‖ = 1 → 1 - (k : ℂ) * (s * u) ≠ 0 := fun u hu h => by
    have h2 := congrArg norm (sub_eq_zero.1 h)
    rw [norm_mul, norm_mul, hu, Complex.norm_real, Complex.norm_real, norm_one, mul_one,
      Real.norm_eq_abs, Real.norm_eq_abs, ← abs_mul] at h2
    linarith
  have h1 : 1 - (k : ℂ) * (s : ℂ) ≠ 0 := by simpa using hn 1 (by simp)
  have hk2 : (1 : ℂ) + (k : ℂ) ^ 2 ≠ 0 := by
    have : (1 + k ^ 2 : ℝ) ≠ 0 := by positivity
    exact_mod_cast this
  have hx0 : 1 - ((-k : ℝ) : ℂ) * x ≠ 0 := by
    have e : 1 - ((-k : ℝ) : ℂ) * x = (1 + (k : ℂ) ^ 2) / (1 - k * s) := by
      rw [hx, equatorMobius, eq_div_iff h1, sub_mul, mul_assoc, div_mul_cancel₀ _ h1]
      push_cast
      ring
    exact e ▸ div_ne_zero hk2 h1
  have hs0 : 1 - ((-s : ℝ) : ℂ) * (s : ℂ) ≠ 0 := by
    have : (1 + s ^ 2 : ℝ) ≠ 0 := by positivity
    push_cast
    rw [neg_mul, sub_neg_eq_add, ← sq]
    exact_mod_cast this
  -- the places on the way
  have t1 : Tendsto (fun w => equatorMobius (-k) w) (𝓝 x) (𝓝 (s : ℂ)) := by
    have h := equatorMobius_equatorMobius_neg (-k) (w := (s : ℂ)) (by simpa using h1)
    rw [neg_neg] at h
    exact h ▸ (hasDerivAt_equatorMobius hx0).continuousAt.tendsto
  have t2 : Tendsto (fun w => equatorMobius (-s) (equatorMobius (-k) w)) (𝓝 x) (𝓝 0) := by
    have h : equatorMobius (-s) (s : ℂ) = 0 := by simp [equatorMobius]
    exact (h ▸ (hasDerivAt_equatorMobius hs0).continuousAt.tendsto).comp t1
  have t3 : Tendsto (fun w => equatorMobius (-s) (equatorMobius (-k) w) * E') (𝓝 x) (𝓝 0) := by
    simpa using t2.mul_const E'
  have t4 : Tendsto (fun w => equatorMobius s (equatorMobius (-s) (equatorMobius (-k) w) * E'))
      (𝓝 x) (𝓝 (s : ℂ)) := by
    have h : equatorMobius s 0 = (s : ℂ) := by simp [equatorMobius]
    exact (h ▸ (hasDerivAt_equatorMobius (k := s) (z := 0) (by simp)).continuousAt.tendsto).comp t3
  have hden : ∀ (c : ℝ) (z : ℂ), 1 - (c : ℂ) * z ≠ 0 → ∀ᶠ u in 𝓝 z, 1 - (c : ℂ) * u ≠ 0 :=
    fun c z h => ((Continuous.tendsto' (by fun_prop) _ _ rfl :
      Tendsto (fun u : ℂ => 1 - (c : ℂ) * u) (𝓝 z) _)).eventually_ne h
  have hcap : ∀ᶠ u : ℂ in 𝓝 0, Real.cos (Real.pi / (4 * (m + 1 : ℕ))) ≤
      ⟪Surface.equatorPoint (standardAngle (m + 1) l.succ),
        chartVec (standardAngle (m + 1) l.succ) u⟫ := by
    refine ((continuous_const.inner (contDiff_chartVec _).continuous).tendsto' 0 1
      (by simp [inner_chartVec])).eventually (Ici_mem_nhds ?_)
    rw [← Real.cos_zero]
    refine Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl ?_ (by positivity)
    rw [div_le_iff₀ (by positivity)]
    have : (1 : ℝ) ≤ (m + 1 : ℕ) := by simp
    nlinarith [Real.pi_pos]
  have hpair : ∀ᶠ u : ℂ in 𝓝 (s : ℂ), Real.cos (3 * Real.pi / (2 * (m + 1 : ℕ))) ≤
      ⟪Surface.equatorPoint μ, chartVec μ u⟫ := by
    have h0 : ⟪Surface.equatorPoint μ, chartVec μ (s : ℂ)⟫ = Real.cos (Real.pi / (m + 1 : ℕ)) := by
      rw [hs, chartVec_tan μ e he, Surface.inner_equatorPoint, sub_add_cancel_left, Real.cos_neg,
        hce]
    refine ((continuous_const.inner (contDiff_chartVec _).continuous).tendsto' _ _ h0).eventually
      (Ici_mem_nhds ?_)
    have hn' : (3 : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast (by have := i.isLt; omega : 3 ≤ m + 1)
    refine Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) ?_ ?_
    · rw [div_le_iff₀ (by positivity)]
      nlinarith [Real.pi_pos]
    · rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith [Real.pi_pos]
  have hev := ((contMDiff_equatorChart Real.pi).continuous.tendsto' x _
    ((congrArg _ hmark.symm).trans (equatorChart_markPoint l))).eventually
      (eventually_halfMotion_eq i hl τ)
  have t5 : Tendsto (fun w => equatorMobius s (equatorMobius (-s) (equatorMobius (-k) w) * E') * E)
      (𝓝 x) (𝓝 ((s : ℂ) * E)) := t4.mul_const E
  have hloc : f =ᶠ[𝓝 x] fun w => equatorMobius k
      (equatorMobius s (equatorMobius (-s) (equatorMobius (-k) w) * E') * E) := by
    filter_upwards [hev, hden (-k) x hx0, t1.eventually (hden (-s) _ hs0),
      t1.eventually (hden k _ h1), t2.eventually (hden s 0 (by simp)),
      t3.eventually (hden s 0 (by simp)),
      t5.eventually (hden k _ (hn E (Complex.norm_exp_ofReal_mul_I _))),
      t2.eventually hcap, t4.eventually hpair] with w hw d0 d1 a1 a2 a3 a5 c2 c4
    refine injective_equatorChart Real.pi ((hf w).symm.trans (hw.trans (Subtype.ext ?_)))
    set v1 := equatorMobius (-k) w
    set v2 := equatorMobius (-s) v1
    have u1 : equatorMobius k v1 = w := equatorMobius_equatorMobius_neg k d0
    have u2 : equatorMobius s v2 = v1 := equatorMobius_equatorMobius_neg s d1
    show (pairCap (m + 1) (leftMark i).succ (Real.pi * τ) (pointCap (m + 1) l.succ
      (-(Real.pi * τ)) (equatorChart Real.pi w))).1 = chartVec Real.pi _
    rw [pairCap_val, pointCap_val]
    show Surface.equatorTurn μ _ (Surface.equatorTurn _ _ (chartVec Real.pi w)) = _
    have e1 : chartVec Real.pi w = chartVec (standardAngle (m + 1) l.succ) v2 := by
      conv_lhs => rw [← u1]
      rw [hk, pairSlope, ← equatorChart_add Real.pi hc a1, add_sub_cancel]
      conv_lhs => rw [← u2]
      rw [hs, ← equatorChart_add μ he a2, hang]
    rw [e1, equatorTurn_equatorChart, capAngle_of_le (cos_pointRadius (m + 1)) c2, hang,
      equatorChart_add μ he a3, equatorTurn_equatorChart,
      capAngle_of_le (cos_pairRadius (by omega : 2 ≤ m + 1)) c4,
      show μ = Real.pi + (μ - Real.pi) by ring, equatorChart_add Real.pi hc a5]
    rfl
  refine ⟨?_, ?_⟩
  · rw [hmark]
    refine HasFDerivAt.congr_of_eventuallyEq ?_ hloc
    refine ((hasDerivAt_pairTurn hks τ).hasFDerivAt.restrictScalars ℝ).congr_fderiv ?_
    ext w
    simp [hE, mul_comm]
  · rw [hmark, hloc.eq_of_nhds]
    simp only [hx]
    have h := equatorMobius_equatorMobius_neg (-k) (w := (s : ℂ)) (by simpa using h1)
    rw [neg_neg] at h
    rw [h]
    simp [equatorMobius]

/-- **The motion of a half twist in the chart.**  Its derivatives at the marks are similarities,
it exchanges the two neighbours counterclockwise and at the end no upward ray has turned. -/
theorem exists_halfTurn_motion (i : Fin (m - 1)) (hn : 2 ≤ m + 1) :
    ∃ F a, IsMotion (markPoint m) F a ∧
      (∀ τ l, ∃ c : ℝ, 0 < c ∧ HasFDerivAt (F τ) (c • ContinuousLinearMap.mul ℝ ℂ
        (Complex.exp ((a l τ : ℂ) * Complex.I))) (markPoint m l)) ∧
      (∀ l, a l 1 = 0) ∧ IsPairTrack (markCoord m) i (fun l t => F t (markPoint m l)) ∧
      Extends (halfTurn (m + 1) hn (leftMark i).succ) (F 1) := by
  set j := (leftMark i).succ with hj
  set n' : ℝ := ((m + 1 : ℕ) : ℝ) with hn'
  set μ := standardAngle (m + 1) j + Real.pi / n' with hμ
  set k := pairSlope i with hk
  set V : Set (ClosedOrientedManifold.sphere 2).carrier := {p |
    ⟪Surface.equatorPoint μ, p.1⟫ < Real.cos (7 * Real.pi / (4 * n')) ∧
    ⟪Surface.equatorPoint (standardAngle (m + 1) j), p.1⟫ < Real.cos (Real.pi / (2 * n')) ∧
    ⟪Surface.equatorPoint (standardAngle (m + 1) (j + 1)), p.1⟫ < Real.cos (Real.pi / (2 * n'))}
  have hVfix : ∀ τ, ∀ p ∈ V, halfMotion (m + 1) j τ p = p := fun τ p ⟨h1, h2, h3⟩ => by
    rw [halfMotion_apply, pointCap_of_le j _ h2.le, pointCap_of_le (j + 1) _ h3.le]
    exact Subtype.ext ((pairCap_val _ _ _ p).trans (Surface.equatorTurn_of_cos_eq_one
      (by rw [capAngle_of_ge (cos_pairRadius hn) h1.le, Real.cos_zero])))
  have hV : ∀ l, l ≠ j → l ≠ j + 1 → V ∈ 𝓝 (standardPoint (m + 1) l) := fun l h₁ h₂ => by
    have hmid : ∀ᶠ p in 𝓝 (standardPoint (m + 1) l),
        ⟪Surface.equatorPoint μ, p.1⟫ < Real.cos (7 * Real.pi / (4 * n')) := by
      refine (isOpen_lt (continuous_const.inner continuous_subtype_val)
        continuous_const).mem_nhds ?_
      show ⟪_, (standardPoint (m + 1) l).1⟫ < _
      rw [standardPoint_val, Surface.inner_equatorPoint]
      have h3 : (3 : ℝ) ≤ n' := by
        rw [hn']
        exact_mod_cast (by have := i.isLt; omega : 3 ≤ m + 1)
      refine (cos_middle_sub_le h₁ h₂).trans_lt
        (Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) ?_ ?_)
      · rw [div_le_iff₀ (by positivity)]
        nlinarith [Real.pi_pos]
      · rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        nlinarith [Real.pi_pos]
    filter_upwards [hmid, eventually_pointCap_eq h₁.symm, eventually_pointCap_eq h₂.symm]
      with p a b c using ⟨a, b, c⟩
  have h0j : (0 : Fin (m + 1)) ≠ j ∧ (0 : Fin (m + 1)) ≠ j + 1 := by
    rw [succ_leftMark_add_one]
    exact ⟨(Fin.succ_ne_zero _).symm, (Fin.succ_ne_zero _).symm⟩
  obtain ⟨F, hF, hFe⟩ := exists_planeFamily (m := m) (halfMotion (m + 1) j)
    (contMDiff_halfMotion (m + 1) j) (hV 0 h0j.1 h0j.2) hVfix
  choose e he hang hmark hks hce hcc using fun (l : Fin m)
    (hl : l = leftMark i ∨ l = rightMark i) => exists_pairPlace i hl
  set L : Fin m → ℝ → ℂ := fun l τ => if hl : l = leftMark i ∨ l = rightMark i then
    2 * Complex.log (1 - (k : ℂ) * (Real.tan (e l hl / 2) : ℝ)) - 2 * Complex.log (1 - (k : ℂ) *
      ((Real.tan (e l hl / 2) : ℝ) * Complex.exp ((Real.pi * τ : ℝ) * Complex.I))) else 0 with hL
  have hslit : ∀ l hl, ∀ u : ℂ, ‖u‖ = 1 →
      1 - (k : ℂ) * ((Real.tan (e l hl / 2) : ℝ) * u) ∈ Complex.slitPlane := fun l hl u hu => by
    refine Complex.mem_slitPlane_iff.2 (.inl ?_)
    have h1 := Complex.re_le_norm ((k : ℂ) * ((Real.tan (e l hl / 2) : ℝ) * u))
    rw [norm_mul, norm_mul, hu, Complex.norm_real, Complex.norm_real, mul_one, Real.norm_eq_abs,
      Real.norm_eq_abs, ← abs_mul] at h1
    rw [Complex.sub_re, Complex.one_re]
    linarith [hks l hl]
  have hLs : ∀ l, ContDiff ℝ ∞ (L l) := fun l => by
    simp only [hL]
    split_ifs with hl
    · refine contDiff_const.sub (contDiff_const.mul (contDiff_iff_contDiffAt.2 fun τ => ?_))
      exact ((Complex.contDiffAt_log
        (hslit l hl _ (Complex.norm_exp_ofReal_mul_I _))).restrict_scalars
        ℝ).comp τ (contDiff_const.sub (contDiff_const.mul (contDiff_const.mul
          ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul
            contDiff_const).cexp))).contDiffAt
    · exact contDiff_const
  set a : Fin m → ℝ → ℝ := fun l τ => (L l τ).im with ha
  have hderiv : ∀ τ l, HasFDerivAt (F τ) (Real.exp (L l τ).re • ContinuousLinearMap.mul ℝ ℂ
      (Complex.exp ((a l τ : ℂ) * Complex.I))) (markPoint m l) := fun τ l => by
    have hexp : Real.exp (L l τ).re • ContinuousLinearMap.mul ℝ ℂ
        (Complex.exp ((a l τ : ℂ) * Complex.I)) =
        ContinuousLinearMap.mul ℝ ℂ (Complex.exp (L l τ)) := by
      rw [← map_smul, Complex.real_smul, Complex.ofReal_exp, ← Complex.exp_add, ha,
        Complex.re_add_im]
    rw [hexp]
    by_cases hl : l = leftMark i ∨ l = rightMark i
    · have hne : ∀ u : ℂ, ‖u‖ = 1 → 1 - (k : ℂ) * ((Real.tan (e l hl / 2) : ℝ) * u) ≠ 0 :=
        fun u hu => Complex.slitPlane_ne_zero (hslit l hl u hu)
      have h1 := hne 1 (by simp)
      rw [mul_one] at h1
      rw [hL]
      simp only [dif_pos hl]
      rw [Complex.exp_sub, two_mul, two_mul, Complex.exp_add, Complex.exp_add,
        Complex.exp_log h1, Complex.exp_log (hne _ (Complex.norm_exp_ofReal_mul_I _)), ← sq, ← sq,
        ← div_pow]
      exact (hasFDerivAt_halfMotion i hl (hang l hl) (hmark l hl) (hks l hl) (hce l hl)
        (hcc l hl) τ (hFe τ)).1
    · have hev : F τ =ᶠ[𝓝 (markPoint m l)] id := by
        rw [not_or] at hl
        have h := ((contMDiff_equatorChart Real.pi).continuous.tendsto' _ _
          (equatorChart_markPoint l)).eventually (hV l.succ
            (fun h => hl.1 (Fin.succ_injective _ h)) (by
              rw [succ_leftMark_add_one]
              exact fun h => hl.2 (Fin.succ_injective _ h)))
        filter_upwards [h] with w hw
        exact injective_equatorChart Real.pi ((hFe τ w).symm.trans (hVfix τ _ hw))
      refine ((hasFDerivAt_id _).congr_of_eventuallyEq hev).congr_fderiv ?_
      ext w
      simp [hL, dif_neg hl]
  have hval : ∀ τ l, ∀ hl : l = leftMark i ∨ l = rightMark i, F τ (markPoint m l) =
      equatorMobius k ((Real.tan (e l hl / 2) : ℝ) *
        Complex.exp ((Real.pi * τ : ℝ) * Complex.I)) := fun τ l hl =>
    (hasFDerivAt_halfMotion i hl (hang l hl) (hmark l hl) (hks l hl) (hce l hl) (hcc l hl) τ
      (hFe τ)).2
  obtain ⟨hr, hkr, -⟩ := abs_pairSlope_mul_lt i
  set r := pairRadius m with hrdef
  have hleft : ∀ hl, Real.tan (e (leftMark i) hl / 2) = -r := fun hl => by
    rcases he _ hl with ⟨h, -⟩ | ⟨-, h⟩
    · rw [h, neg_div, Real.tan_neg, hrdef, pairRadius, div_div, mul_comm]
    · exact absurd h (leftMark_ne_rightMark i)
  have hright : ∀ hl, Real.tan (e (rightMark i) hl / 2) = r := fun hl => by
    rcases he _ hl with ⟨-, h⟩ | ⟨h, -⟩
    · exact absurd h (leftMark_ne_rightMark i).symm
    · rw [h, hrdef, pairRadius, div_div, mul_comm]
  have hlm : markPoint m (leftMark i) = equatorMobius k ((-r : ℝ) : ℂ) := by
    rw [← hleft (.inl rfl)]
    exact hmark _ _
  have hrm : markPoint m (rightMark i) = equatorMobius k ((r : ℝ) : ℂ) := by
    rw [← hright (.inr rfl)]
    exact hmark _ _
  have hhalf : Complex.exp ((Real.pi * 1 : ℝ) * Complex.I) = -1 := by
    rw [mul_one, Complex.exp_pi_mul_I]
  have hfin : ∀ l, F 1 (markPoint m l) =
      markPoint m (_root_.Equiv.swap (leftMark i) (rightMark i) l) := fun l => by
    refine injective_equatorChart Real.pi ((hFe 1 _).symm.trans ?_)
    rw [equatorChart_markPoint, equatorChart_markPoint, halfMotion_one]
    refine (eventually_halfTurnMap hn j l.succ).eq_of_nhds.trans ?_
    rw [succ_leftMark_add_one, _root_.Equiv.swap_apply_def, _root_.Equiv.swap_apply_def]
    simp only [hj, Fin.succ_inj]
    split_ifs <;> rfl
  refine ⟨F, a, ⟨hF, planeFamily_zero hFe (halfMotion_zero _ _),
    fun l => Complex.imCLM.contDiff.comp (hLs l), fun l => ?_, fun τ l => ⟨rfl, ?_⟩⟩,
    fun τ l => ⟨_, Real.exp_pos _, hderiv τ l⟩, fun l => ?_, ⟨fun l h₁ h₂ t => ?_, fun l hl t ht =>
      ?_, fun t ht => ?_, fun t ht => ?_, fun l => ?_, fun l => (hfin l).trans (markPoint_eq _)⟩,
    ⟨?_, fun w => ?_⟩⟩
  · simp only [ha, hL]
    split_ifs <;> simp
  · refine ⟨Real.exp (L l τ).re, Real.exp_pos _, ?_⟩
    rw [(hderiv τ l).fderiv]
    simp
  · simp only [ha, hL]
    split_ifs with hl
    · rw [Complex.sub_im, Complex.mul_im, Complex.mul_im, hhalf, Complex.log_im, Complex.log_im]
      have h := abs_lt.1 (hks l hl)
      have e1 : (1 : ℂ) - (k : ℂ) * (Real.tan (e l hl / 2) : ℝ) =
          ((1 - k * Real.tan (e l hl / 2) : ℝ) : ℂ) := by push_cast; ring
      have e2 : (1 : ℂ) - (k : ℂ) * ((Real.tan (e l hl / 2) : ℝ) * -1) =
          ((1 + k * Real.tan (e l hl / 2) : ℝ) : ℂ) := by push_cast; ring
      rw [e1, e2, Complex.arg_ofReal_of_nonneg (by linarith [h.2]),
        Complex.arg_ofReal_of_nonneg (by linarith [h.1])]
      simp
    · simp
  · refine injective_equatorChart Real.pi ((hFe t _).symm.trans ?_)
    show halfMotion (m + 1) j t (equatorChart Real.pi (markPoint m l)) =
      equatorChart Real.pi (markPoint m l)
    rw [equatorChart_markPoint]
    exact halfMotion_standardPoint hn (fun h => h₁ (Fin.succ_injective _ h))
      (by rw [succ_leftMark_add_one]; exact fun h => h₂ (Fin.succ_injective _ h)) t
  · obtain ⟨s, hs, hFs⟩ : ∃ s : ℝ, |s| = r ∧ F t (markPoint m l) =
        equatorMobius k ((s : ℝ) * Complex.exp ((Real.pi * t : ℝ) * Complex.I)) := by
      refine ⟨_, ?_, hval t l hl⟩
      rcases hl with rfl | rfl
      · rw [hleft, abs_neg, abs_of_pos hr]
      · rw [hright, abs_of_pos hr]
    show (F t (markPoint m l)).re ∈ _
    have eA := congrArg Complex.re hlm
    have eB := congrArg Complex.re hrm
    rw [markPoint_eq, Complex.ofReal_re] at eA eB
    rw [hFs, eA, eB]
    exact re_equatorMobius_mem hr hkr hs (Real.pi * t)
  · show (F t (markPoint m (leftMark i))).im < 0
    rw [hval t _ (.inl rfl), hleft]
    exact im_equatorMobius_neg (by linarith) (by simpa [abs_mul] using hkr)
      ⟨by nlinarith [ht.1, Real.pi_pos], by nlinarith [ht.2, Real.pi_pos]⟩
  · show 0 < (F t (markPoint m (rightMark i))).im
    rw [hval t _ (.inr rfl), hright]
    exact im_equatorMobius_pos hr hkr
      ⟨by nlinarith [ht.1, Real.pi_pos], by nlinarith [ht.2, Real.pi_pos]⟩
  · exact (planeFamily_zero hFe (halfMotion_zero _ _) _).trans (markPoint_eq l)
  · exact (halfTurn_apply (m + 1) hn j 0).trans
      (congrArg _ (_root_.Equiv.swap_apply_of_ne_of_ne h0j.1 h0j.2))
  · rw [← hFe 1 w, halfMotion_one]
    rfl

end MarkedSurface

end BordismB
