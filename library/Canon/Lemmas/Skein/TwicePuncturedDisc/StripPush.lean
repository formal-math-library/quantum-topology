/-
Pushes of the plane along the first coordinate, supported in a strip about the horizontal axis.
-/
import Canon.Lemmas.Skein.CollarPush
import Canon.Lemmas.Skein.TwicePuncturedDisc

/-!
# Pushes of the plane supported in a horizontal strip

To make room near a boundary circle of a plane domain one pushes the points near the circle away
from it.  This file provides such pushes in the simplest form: the points of the strip
`|y| < 3 / 4` about the horizontal axis move along the horizontal lines, by a reparametrisation
`P` of the first coordinate, which is cut off smoothly between `|y| = 5 / 8` and `|y| = 3 / 4`.

## Main definitions and results

* `Skein.TwicePuncturedDisc.pushLeft a`, `Skein.TwicePuncturedDisc.pushRight a`: smooth increasing
  reparametrisations of the line which push the points next to `a` on the right (on the left)
  to within `1 / 4` of `a` and fix the points on the other side of `a` and the points at
  distance at least `2` from `a`.
* `Skein.TwicePuncturedDisc.stripPush P`: the family of pushes of the plane by the
  reparametrisation `P`, with the parameter `u` of the family as first variable; `u = 0` is the
  identity.
* `Skein.TwicePuncturedDisc.contDiff_stripPush`, `injective_stripPush`,
  `det_fderiv_stripPush_pos`: for a smooth `P` with positive derivative and `u` in `[0, 1]` the
  pushes are smooth and injective and have positive Jacobian determinant.
* `Skein.TwicePuncturedDisc.heightSquash`: the family of squeezes of the line of heights into
  the interval `(-1 / 4, 1 / 4)`, smooth with positive derivative.
-/

open scoped ContDiff
open Set Real

noncomputable section

namespace Skein.TwicePuncturedDisc

/-! ### The squeeze profile -/

/-- The squeeze profile is at most the identity. -/
theorem squeeze_le (t : ℝ) : Collar.squeeze t ≤ t := by
  rcases le_or_gt t 0 with ht | ht
  · exact (Collar.squeeze_of_nonpos ht).le
  · have h := expNegInvGlue.nonneg t
    unfold Collar.squeeze
    nlinarith

/-- The squeeze profile is positive on the positive half line. -/
theorem squeeze_pos {t : ℝ} (ht : 0 < t) : 0 < Collar.squeeze t := by
  have h := Collar.strictMono_squeeze ht
  rwa [Collar.squeeze_of_nonpos le_rfl] at h

/-! ### One-sided pushes of the line -/

/-- The push of the line to the left at `a`: a smooth increasing reparametrisation of the line
which fixes the points `x ≤ a` and the points `x ≥ a + 2` and sends the points of `(a, a + 1]`
into `(a, a + 1 / 4)`. -/
def pushLeft (a x : ℝ) : ℝ :=
  (1 - smoothTransition (x - a - 1)) * (a + Collar.squeeze (4 * (x - a)) / 4) +
    smoothTransition (x - a - 1) * x

/-- The push to the left at `a` fixes the points on the left of `a`. -/
theorem pushLeft_of_le {a x : ℝ} (h : x ≤ a) : pushLeft a x = x := by
  unfold pushLeft
  rw [smoothTransition.zero_of_nonpos (by linarith), Collar.squeeze_of_nonpos (by linarith)]
  ring

/-- The push to the left at `a` fixes the points `x ≥ a + 2`. -/
theorem pushLeft_of_ge {a x : ℝ} (h : a + 2 ≤ x) : pushLeft a x = x := by
  unfold pushLeft
  rw [smoothTransition.one_of_one_le (by linarith)]
  ring

/-- The push to the left moves no point to the right. -/
theorem pushLeft_le (a x : ℝ) : pushLeft a x ≤ x := by
  have h0 := smoothTransition.nonneg (x - a - 1)
  have h1 := smoothTransition.le_one (x - a - 1)
  have h2 := squeeze_le (4 * (x - a))
  unfold pushLeft
  nlinarith

/-- The push to the left at `a` keeps the points on the right of `a` on the right of `a`. -/
theorem lt_pushLeft {a x : ℝ} (h : a < x) : a < pushLeft a x := by
  have h0 := smoothTransition.nonneg (x - a - 1)
  have h1 := smoothTransition.le_one (x - a - 1)
  have h2 : 0 < Collar.squeeze (4 * (x - a)) := squeeze_pos (by linarith)
  have h3 := mul_nonneg h0 (sub_pos.2 h).le
  unfold pushLeft
  rcases eq_or_lt_of_le h1 with h1' | h1'
  · rw [h1']; linarith
  · have h4 := mul_pos (sub_pos.2 h1') h2
    linarith

/-- The push to the left at `a` sends the points `x ≤ a + 1` to the left of `a + 1 / 4`. -/
theorem pushLeft_lt {a x : ℝ} (h : x ≤ a + 1) : pushLeft a x < a + 1 / 4 := by
  have h2 := Collar.squeeze_lt_one (4 * (x - a))
  unfold pushLeft
  rw [smoothTransition.zero_of_nonpos (by linarith)]
  linarith

/-- The push to the left is smooth. -/
theorem contDiff_pushLeft (a : ℝ) : ContDiff ℝ ∞ (pushLeft a) := by
  have hχ : ContDiff ℝ ∞ fun x : ℝ => smoothTransition (x - a - 1) :=
    smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).sub contDiff_const)
  have hT : ContDiff ℝ ∞ fun x : ℝ => a + Collar.squeeze (4 * (x - a)) / 4 :=
    contDiff_const.add ((Collar.contDiff_squeeze.comp
      (contDiff_const.mul (contDiff_id.sub contDiff_const))).div_const 4)
  exact ((contDiff_const.sub hχ).mul hT).add (hχ.mul contDiff_id)

/-- The push to the left has positive derivative. -/
theorem deriv_pushLeft_pos (a x : ℝ) : 0 < deriv (pushLeft a) x := by
  have hχd : HasDerivAt smoothTransition (deriv smoothTransition (x - a - 1)) (x - a - 1) :=
    ((smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt
  have hsd : HasDerivAt Collar.squeeze (deriv Collar.squeeze (4 * (x - a))) (4 * (x - a)) :=
    (Collar.contDiff_squeeze.differentiable (by simp) _).hasDerivAt
  have h1 : HasDerivAt (fun x : ℝ => x - a - 1) 1 x := ((hasDerivAt_id x).sub_const a).sub_const 1
  have h2 : HasDerivAt (fun x : ℝ => 4 * (x - a)) 4 x := by
    simpa using ((hasDerivAt_id x).sub_const a).const_mul 4
  have hχ : HasDerivAt (fun x : ℝ => smoothTransition (x - a - 1))
      (deriv smoothTransition (x - a - 1) * 1) x :=
    HasDerivAt.comp (h₂ := smoothTransition) (h := fun x : ℝ => x - a - 1) x hχd h1
  have hs : HasDerivAt (fun x : ℝ => Collar.squeeze (4 * (x - a)))
      (deriv Collar.squeeze (4 * (x - a)) * 4) x :=
    HasDerivAt.comp (h₂ := Collar.squeeze) (h := fun x : ℝ => 4 * (x - a)) x hsd h2
  have hT : HasDerivAt (fun x : ℝ => a + Collar.squeeze (4 * (x - a)) / 4)
      (deriv Collar.squeeze (4 * (x - a)) * 4 / 4) x := (hs.div_const 4).const_add a
  have h : HasDerivAt (pushLeft a)
      ((0 - deriv smoothTransition (x - a - 1) * 1) * (a + Collar.squeeze (4 * (x - a)) / 4) +
        (1 - smoothTransition (x - a - 1)) * (deriv Collar.squeeze (4 * (x - a)) * 4 / 4) +
      (deriv smoothTransition (x - a - 1) * 1 * x + smoothTransition (x - a - 1) * 1)) x :=
    (((hasDerivAt_const x (1 : ℝ)).sub hχ).mul hT).add (hχ.mul (hasDerivAt_id x))
  rw [h.deriv]
  have p0 := smoothTransition.nonneg (x - a - 1)
  have p1 := smoothTransition.le_one (x - a - 1)
  have p2 : 0 ≤ deriv smoothTransition (x - a - 1) := smoothTransition.monotone.deriv_nonneg
  have p3 := Collar.deriv_squeeze_pos (4 * (x - a))
  have p4 := squeeze_le (4 * (x - a))
  have p5 : 0 ≤ deriv smoothTransition (x - a - 1) *
      (x - (a + Collar.squeeze (4 * (x - a)) / 4)) := mul_nonneg p2 (by linarith)
  have p6 : 0 < (1 - smoothTransition (x - a - 1)) * deriv Collar.squeeze (4 * (x - a)) +
      smoothTransition (x - a - 1) := by
    rcases eq_or_lt_of_le p1 with h1' | h1'
    · rw [h1']; norm_num
    · have := mul_pos (sub_pos.2 h1') p3
      linarith
  nlinarith

/-- The push of the line to the right at `a`: the mirror image of the push to the left, a
smooth increasing reparametrisation of the line which fixes the points `x ≥ a` and the points
`x ≤ a - 2` and sends the points of `[a - 1, a)` into `(a - 1 / 4, a)`. -/
def pushRight (a x : ℝ) : ℝ := -pushLeft (-a) (-x)

/-- The push to the right at `a` fixes the points on the right of `a`. -/
theorem pushRight_of_ge {a x : ℝ} (h : a ≤ x) : pushRight a x = x := by
  unfold pushRight
  rw [pushLeft_of_le (by linarith)]
  ring

/-- The push to the right at `a` fixes the points `x ≤ a - 2`. -/
theorem pushRight_of_le {a x : ℝ} (h : x ≤ a - 2) : pushRight a x = x := by
  unfold pushRight
  rw [pushLeft_of_ge (by linarith)]
  ring

/-- The push to the right moves no point to the left. -/
theorem le_pushRight (a x : ℝ) : x ≤ pushRight a x := by
  have h := pushLeft_le (-a) (-x)
  unfold pushRight
  linarith

/-- The push to the right at `a` keeps the points on the left of `a` on the left of `a`. -/
theorem pushRight_lt {a x : ℝ} (h : x < a) : pushRight a x < a := by
  have h := lt_pushLeft (a := -a) (x := -x) (by linarith)
  unfold pushRight
  linarith

/-- The push to the right at `a` sends the points `x ≥ a - 1` to the right of `a - 1 / 4`. -/
theorem lt_pushRight {a x : ℝ} (h : a - 1 ≤ x) : a - 1 / 4 < pushRight a x := by
  have h := pushLeft_lt (a := -a) (x := -x) (by linarith)
  unfold pushRight
  linarith

/-- The push to the right is smooth. -/
theorem contDiff_pushRight (a : ℝ) : ContDiff ℝ ∞ (pushRight a) :=
  ((contDiff_pushLeft (-a)).comp contDiff_neg).neg

/-- The push to the right has positive derivative. -/
theorem deriv_pushRight_pos (a x : ℝ) : 0 < deriv (pushRight a) x := by
  have h : HasDerivAt (pushLeft (-a)) (deriv (pushLeft (-a)) (-x)) (-x) :=
    ((contDiff_pushLeft (-a)).differentiable (by simp) _).hasDerivAt
  have h' : HasDerivAt (pushRight a) (-(deriv (pushLeft (-a)) (-x) * -1)) x :=
    (h.comp x (hasDerivAt_neg x)).neg
  rw [h'.deriv]
  have := deriv_pushLeft_pos (-a) (-x)
  linarith

/-! ### The cut-off of the strip -/

/-- The cut-off function of the strip: a smooth function of the second coordinate with values in
`[0, 1]`, equal to `1` for `|y| ≤ 5 / 8` and to `0` for `|y| ≥ 3 / 4`. -/
def stripCutoff (y : ℝ) : ℝ := smoothTransition (6 * (9 / 16 - y ^ 2))

/-- The cut-off function is nonnegative. -/
theorem stripCutoff_nonneg (y : ℝ) : 0 ≤ stripCutoff y := smoothTransition.nonneg _

/-- The cut-off function is at most `1`. -/
theorem stripCutoff_le_one (y : ℝ) : stripCutoff y ≤ 1 := smoothTransition.le_one _

/-- The cut-off function is `1` for `|y| ≤ 5 / 8`. -/
theorem stripCutoff_of_abs_le {y : ℝ} (h : |y| ≤ 5 / 8) : stripCutoff y = 1 := by
  have h' : y ^ 2 ≤ (5 / 8) ^ 2 :=
    sq_le_sq' (by linarith [neg_abs_le y]) (le_trans (le_abs_self y) h)
  exact smoothTransition.one_of_one_le (by nlinarith)

/-- The cut-off function is `0` for `|y| ≥ 3 / 4`. -/
theorem stripCutoff_of_le_abs {y : ℝ} (h : 3 / 4 ≤ |y|) : stripCutoff y = 0 := by
  have h' : (3 / 4) ^ 2 ≤ y ^ 2 := by
    rw [← sq_abs y]
    exact pow_le_pow_left₀ (by norm_num) h 2
  exact smoothTransition.zero_of_nonpos (by nlinarith)

/-- The cut-off function is smooth. -/
theorem contDiff_stripCutoff : ContDiff ℝ ∞ stripCutoff :=
  smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub (contDiff_id.pow 2)))

/-! ### The pushes of the plane -/

/-- The push of the plane by the reparametrisation `P` of the first coordinate, cut off outside
the strip `|y| < 3 / 4`, with the parameter `u` of the family as first variable: the point
`(x, y)` goes to `(x + u β(y) (P x - x), y)`, where `β` is the cut-off function of the strip.
For `u = 0` this is the identity, and for `u = 1` the points with `|y| ≤ 5 / 8` go to
`(P x, y)`. -/
def stripPush (P : ℝ → ℝ) (q : ℝ × EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[q.2 0 + q.1 * stripCutoff (q.2 1) * (P (q.2 0) - q.2 0), q.2 1]

variable {P : ℝ → ℝ}

/-- The first coordinate of a pushed point. -/
theorem stripPush_apply_zero (P : ℝ → ℝ) (u : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    stripPush P (u, p) 0 = p 0 + u * stripCutoff (p 1) * (P (p 0) - p 0) := rfl

/-- The second coordinate of a pushed point. -/
theorem stripPush_apply_one (P : ℝ → ℝ) (u : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    stripPush P (u, p) 1 = p 1 := rfl

/-- The push with parameter `0` is the identity. -/
theorem stripPush_zero (P : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 2)) : stripPush P (0, p) = p := by
  unfold stripPush
  simp only [zero_mul, add_zero]
  exact euclidean_two_eta p

/-- The pushes fix the points outside the strip `|y| < 3 / 4`. -/
theorem stripPush_of_le_abs (P : ℝ → ℝ) (u : ℝ) {p : EuclideanSpace ℝ (Fin 2)}
    (h : 3 / 4 ≤ |p 1|) : stripPush P (u, p) = p := by
  unfold stripPush
  simp only [stripCutoff_of_le_abs h, mul_zero, zero_mul, add_zero]
  exact euclidean_two_eta p

/-- The pushes fix the points whose first coordinate is fixed by the reparametrisation. -/
theorem stripPush_of_eq (u : ℝ) {p : EuclideanSpace ℝ (Fin 2)} (h : P (p 0) = p 0) :
    stripPush P (u, p) = p := by
  unfold stripPush
  simp only [h, sub_self, mul_zero, add_zero]
  exact euclidean_two_eta p

/-- The push with parameter `1` sends the points `(x, y)` with `|y| ≤ 5 / 8` to `(P x, y)`. -/
theorem stripPush_one_of_abs_le (P : ℝ → ℝ) {p : EuclideanSpace ℝ (Fin 2)} (h : |p 1| ≤ 5 / 8) :
    stripPush P (1, p) = !₂[P (p 0), p 1] := by
  unfold stripPush
  simp only [stripCutoff_of_abs_le h, mul_one, one_mul, add_sub_cancel]

/-- The first coordinate of a pushed point lies between the first coordinate `x` of the point
and `P x`. -/
theorem exists_stripPush_apply_zero (P : ℝ → ℝ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (p : EuclideanSpace ℝ (Fin 2)) :
    ∃ s ∈ Icc (0 : ℝ) 1, stripPush P (u, p) 0 = (1 - s) * p 0 + s * P (p 0) := by
  refine ⟨u * stripCutoff (p 1), ⟨mul_nonneg hu.1 (stripCutoff_nonneg _),
    mul_le_one₀ hu.2 (stripCutoff_nonneg _) (stripCutoff_le_one _)⟩, ?_⟩
  rw [stripPush_apply_zero]
  ring

/-- The family of pushes by a smooth reparametrisation is smooth in the parameter and the point
together. -/
theorem contDiff_stripPush (hP : ContDiff ℝ ∞ P) : ContDiff ℝ ∞ (stripPush P) := by
  have h0 : ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 2) => q.2 0 :=
    (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.comp
      contDiff_snd
  have h1 : ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 2) => q.2 1 :=
    (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.comp
      contDiff_snd
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact h0.add ((contDiff_fst.mul (contDiff_stripCutoff.comp h1)).mul ((hP.comp h0).sub h0))
  · exact h1

/-- The pushes by a strictly increasing reparametrisation, with parameter in `[0, 1]`, are
injective. -/
theorem injective_stripPush (hP : StrictMono P) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    Function.Injective fun p : EuclideanSpace ℝ (Fin 2) => stripPush P (u, p) := by
  intro p q h
  have e1 : p 1 = q 1 := congrFun (congrArg WithLp.ofLp h) 1
  have e0 : stripPush P (u, p) 0 = stripPush P (u, q) 0 := congrFun (congrArg WithLp.ofLp h) 0
  rw [stripPush_apply_zero, stripPush_apply_zero, ← e1] at e0
  have hs0 : 0 ≤ u * stripCutoff (p 1) := mul_nonneg hu.1 (stripCutoff_nonneg _)
  have hs1 : u * stripCutoff (p 1) ≤ 1 :=
    mul_le_one₀ hu.2 (stripCutoff_nonneg _) (stripCutoff_le_one _)
  have key : p 0 = q 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hPlt := hP hlt
      rcases eq_or_lt_of_le hs1 with h1' | h1'
      · rw [h1'] at e0; linarith
      · nlinarith
    · have hPlt := hP hlt
      rcases eq_or_lt_of_le hs1 with h1' | h1'
      · rw [h1'] at e0; linarith
      · nlinarith
  rw [← euclidean_two_eta p, ← euclidean_two_eta q, key, e1]

/-- The matrix of the derivative of a push of the plane. -/
def stripPushJacobian (P : ℝ → ℝ) (u : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 + u * stripCutoff (p 1) * (deriv P (p 0) - 1),
      u * deriv stripCutoff (p 1) * (P (p 0) - p 0);
    0, 1]

/-- The derivative of a push of the plane. -/
theorem hasFDerivAt_stripPush (hP : ContDiff ℝ ∞ P) (u : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 2) => stripPush P (u, p))
      (Matrix.toLpLin 2 2 (stripPushJacobian P u p)).toContinuousLinearMap p := by
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_euclidean]
  have h0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) => (x 0 : ℝ))
      (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) p :=
    (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
  have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) => (x 1 : ℝ))
      (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) p :=
    (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
  have hβ : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) => stripCutoff (x 1))
      (deriv stripCutoff (p 1) •
        (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) p :=
    HasDerivAt.comp_hasFDerivAt (h₂ := stripCutoff) p
      (contDiff_stripCutoff.differentiable (by simp) _).hasDerivAt h1
  have hPd : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) => P (x 0))
      (deriv P (p 0) •
        (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) p :=
    HasDerivAt.comp_hasFDerivAt (h₂ := P) p (hP.differentiable (by simp) _).hasDerivAt h0
  intro i
  rw [hasFDerivWithinAt_univ]
  fin_cases i
  · change HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) =>
      x 0 + u * stripCutoff (x 1) * (P (x 0) - x 0)) _ p
    refine (h0.add ((hβ.const_mul u).mul (hPd.sub h0))).congr_fderiv ?_
    ext v
    simp [stripPushJacobian, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two]
    ring
  · change HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) => x 1) _ p
    refine h1.congr_fderiv ?_
    ext v
    simp [stripPushJacobian, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two]

/-- The pushes by a smooth reparametrisation with positive derivative, with parameter in
`[0, 1]`, have positive Jacobian determinant. -/
theorem det_fderiv_stripPush_pos (hP : ContDiff ℝ ∞ P) (hd : ∀ x, 0 < deriv P x) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (p : EuclideanSpace ℝ (Fin 2)) :
    0 < (fderiv ℝ (fun p : EuclideanSpace ℝ (Fin 2) => stripPush P (u, p)) p).det := by
  rw [(hasFDerivAt_stripPush hP u p).fderiv, ContinuousLinearMap.det]
  have e : ((Matrix.toLpLin 2 2 (stripPushJacobian P u p)).toContinuousLinearMap :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
      Matrix.toLpLin 2 2 (stripPushJacobian P u p) := rfl
  rw [e, Matrix.toLpLin_eq_toLin, LinearMap.det_toLin]
  have hs0 : 0 ≤ u * stripCutoff (p 1) := mul_nonneg hu.1 (stripCutoff_nonneg _)
  have hs1 : u * stripCutoff (p 1) ≤ 1 :=
    mul_le_one₀ hu.2 (stripCutoff_nonneg _) (stripCutoff_le_one _)
  have hd' := hd (p 0)
  simp only [stripPushJacobian, Matrix.det_fin_two_of]
  rcases eq_or_lt_of_le hs1 with h1' | h1'
  · rw [h1']; linarith
  · nlinarith

/-! ### The squeeze of the heights -/

/-- The family of squeezes of the line of heights, with the parameter `u` of the family as first
variable: the height `z` goes to `(1 - u) z + u arctan z / (2π)`.  For `u = 0` this is the
identity, and for `u = 1` all heights go into the interval `(-1 / 4, 1 / 4)`. -/
def heightSquash (q : ℝ × ℝ) : ℝ := (1 - q.1) * q.2 + q.1 * (arctan q.2 / (2 * π))

/-- The squeeze of the heights with parameter `0` is the identity. -/
theorem heightSquash_zero (z : ℝ) : heightSquash (0, z) = z := by
  simp [heightSquash]

/-- The squeeze of the heights with parameter `1` is `z ↦ arctan z / (2π)`. -/
theorem heightSquash_one (z : ℝ) : heightSquash (1, z) = arctan z / (2 * π) := by
  simp [heightSquash]

/-- The squeeze of the heights with parameter `1` has values in `(-1 / 4, 1 / 4)`. -/
theorem abs_heightSquash_one_lt (z : ℝ) : |heightSquash (1, z)| < 1 / 4 := by
  have hpi := pi_pos
  rw [heightSquash_one, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * π),
    div_lt_iff₀ (by positivity)]
  have h1 := arctan_lt_pi_div_two z
  have h2 := neg_pi_div_two_lt_arctan z
  rw [abs_lt]
  constructor <;> linarith

/-- The family of squeezes of the heights is smooth in the parameter and the height together. -/
theorem contDiff_heightSquash : ContDiff ℝ ∞ heightSquash :=
  ((contDiff_const.sub contDiff_fst).mul contDiff_snd).add
    (contDiff_fst.mul ((contDiff_arctan.comp contDiff_snd).div_const _))

/-- The squeezes of the heights with parameter in `[0, 1]` have positive derivative. -/
theorem deriv_heightSquash_pos {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (z : ℝ) :
    0 < deriv (fun z : ℝ => heightSquash (u, z)) z := by
  have hpi := pi_pos
  have h : HasDerivAt (fun z : ℝ => heightSquash (u, z))
      ((1 - u) * 1 + u * (1 / (1 + z ^ 2) / (2 * π))) z :=
    ((hasDerivAt_id z).const_mul (1 - u)).add (((hasDerivAt_arctan z).div_const _).const_mul u)
  rw [h.deriv]
  have h1 : 0 < 1 / (1 + z ^ 2) / (2 * π) := by positivity
  rcases eq_or_lt_of_le hu.2 with h1' | h1'
  · rw [h1']; linarith
  · have := mul_nonneg hu.1 h1.le
    have := sub_pos.2 h1'
    linarith

/-- The squeezes of the heights with parameter in `[0, 1]` are strictly increasing. -/
theorem strictMono_heightSquash {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    StrictMono fun z : ℝ => heightSquash (u, z) :=
  strictMono_of_deriv_pos (deriv_heightSquash_pos hu)

end Skein.TwicePuncturedDisc
