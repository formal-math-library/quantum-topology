import Canon.Other.Proofs.Knot.Framed.Blackboard
import Canon.Other.Proofs.Lemmas.Knot.StateSurface.CirclePieces
import Canon.Other.Proofs.Lemmas.Knot.Tube.Lift
import Canon.Other.Proofs.Lemmas.Knot.Wirtinger.Box
import Canon.Other.Proofs.Lemmas.Manifold.StandardTubeOrientation
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# A ribbon along a knot in standard position, and the tube over it

Along the shadow of a knot in standard position over its crossings a ribbon runs in the plane, to
the left of the shadow. Near the visit of a crossing it is a strip of the square chart there, with
the other axis as its direction across. Adding a height gives coordinates of a tube about the knot
in which the sections of the local model are read off.

## Main definitions

* `Canon.StateSurface.Crossings.ribbon`, `Canon.StateSurface.Crossings.ribbonMap`

## Main results

* `Canon.StateSurface.Crossings.ribbon_upper`, `Canon.StateSurface.Crossings.ribbon_lower`
* `Canon.StateSurface.Crossings.eventually_ribbonTube`
* `Canon.StateSurface.Crossings.eventually_ribbon_far`
-/

noncomputable section

open Set Filter Topology Real
open scoped ContDiff

namespace Canon

/-- The point of the plane below a point of a knot. -/
def Knot.shadow (K : Knot) (t : ℝ) : ℝ × ℝ := groundPoint (K.curve t)

/-- The shadow of a knot is that of its one component. -/
lemma Knot.shadow_apply (K : Knot) (i : Fin K.1.numComponents) : K.1.shadow i = K.shadow := by
  funext t
  rw [← Link.groundPoint_curve, K.curve_apply, Knot.shadow]

/-- The shadow of a knot is smooth. -/
lemma Knot.contDiff_shadow (K : Knot) : ContDiff ℝ ∞ K.shadow := by
  have h := K.1.contDiff_shadow_infty ⟨0, Nat.one_pos.trans_eq (K.2 : K.1.numComponents = 1).symm⟩
  rwa [Knot.shadow_apply] at h

/-- The shadow of a knot has period one. -/
lemma Knot.periodic_shadow (K : Knot) : Function.Periodic K.shadow 1 := fun s => by
  simp [Knot.shadow, K.periodic_curve s]

/-- The velocity of the shadow has period one. -/
lemma Knot.periodic_deriv_shadow (K : Knot) : Function.Periodic (deriv K.shadow) 1 := fun s => by
  rw [← deriv_comp_add_const]
  exact congrArg (fun f => deriv f s) (funext K.periodic_shadow)

/-- The left normal of the shadow. -/
def Knot.leftNormal (K : Knot) (t : ℝ) : ℝ × ℝ := Link.turnLeft (deriv K.shadow t)

namespace StateSurface

/-- The cosine at a parameter sees only its distance from a given whole number. -/
lemma cos_two_pi_sub_int (d : ℝ) (k : ℤ) : cos (2 * π * (d - k)) = cos (2 * π * |d - k|) := by
  rw [← cos_abs (2 * π * (d - k)), abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]

/-- The cosine ignores whole periods. -/
lemma cos_two_pi_mul_sub_int (d : ℝ) (k : ℤ) : cos (2 * π * (d - k)) = cos (2 * π * d) := by
  rw [mul_sub, mul_comm (2 * π) (k : ℝ), cos_sub_int_mul_two_pi]

/-- A plateau is `1` within its inner distance of the integers. -/
lemma plateau_eq_one {p q d : ℝ} {k : ℤ} (hpq : p < q) (hq : q ≤ 1 / 2) (h : |d - k| ≤ p) :
    plateau (cos (2 * π * q)) (cos (2 * π * p)) d = 1 := by
  have hπ := pi_pos
  have hp : 0 ≤ p := (abs_nonneg _).trans h
  have hab : cos (2 * π * q) < cos (2 * π * p) :=
    cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith) (by nlinarith)
  refine Real.smoothTransition.one_of_one_le ((one_le_div (sub_pos.2 hab)).2 ?_)
  have : cos (2 * π * p) ≤ cos (2 * π * d) := by
    rw [← cos_two_pi_mul_sub_int d k, cos_two_pi_sub_int]
    exact cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith) (by nlinarith)
  linarith

/-- Where a plateau does not vanish it is within its outer distance of an integer. -/
lemma exists_abs_lt_of_plateau_ne {p q d : ℝ} (hp : 0 ≤ p) (hpq : p < q) (hq : q ≤ 1 / 2)
    (h : plateau (cos (2 * π * q)) (cos (2 * π * p)) d ≠ 0) : ∃ k : ℤ, |d - k| < q := by
  have hπ := pi_pos
  refine ⟨round d, not_le.1 fun hle => h ?_⟩
  have hab : cos (2 * π * q) < cos (2 * π * p) :=
    cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith) (by nlinarith)
  refine Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ (by linarith))
  have hr := abs_sub_round d
  have : cos (2 * π * d) ≤ cos (2 * π * q) := by
    rw [← cos_two_pi_mul_sub_int d (round d), cos_two_pi_sub_int]
    exact cos_le_cos_of_nonneg_of_le_pi (by nlinarith) (by nlinarith) (by nlinarith)
  linarith

/-- A plateau has period one. -/
lemma plateau_add_one (a b d : ℝ) : plateau a b (d + 1) = plateau a b d := by
  simp only [plateau, mul_add, mul_one, cos_add_two_pi]

/-- A plateau is smooth. -/
lemma contDiff_plateau (a b : ℝ) : ContDiff ℝ ∞ (plateau a b) :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

namespace Crossings

variable {D : LinkDiagram} {K : Knot} (X : Crossings D K.1)

/-- A parameter near a visit is a point of an axis of its square. -/
lemma exists_square_eq_shadow (x : Fin D.numCrossings × Bool) {d : ℝ}
    (hd : |d| ≤ 3 * X.radius) :
    axisPoint D x (d / X.radius) ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-3 : ℝ) 3 ∧
      X.square x.1 (axisPoint D x (d / X.radius)) = K.shadow (X.time x + d) := by
  refine ⟨axisPoint_mem ?_, ?_⟩
  · rwa [abs_div, abs_of_pos X.radius_pos, div_le_iff₀ X.radius_pos]
  · rw [← X.shadow_axisPoint x 0, Knot.shadow_apply]
    simp [mul_div_cancel₀ _ X.radius_pos.ne']

/-- The height near a visit. -/
lemma curve_two_eq (x : Fin D.numCrossings × Bool) {d : ℝ} (hd : |d| ≤ 3 * X.radius) (k : ℤ) :
    K.curve (X.time x + d + k) 2 = if x.2 then 1 else -1 := by
  have h := X.height_visit x.1 x.2 d hd
  rw [Knot.curve_apply] at h
  rwa [show K.curve (X.time x + d + k) = K.curve (X.time x + d) by
    simpa using K.periodic_curve.int_mul k (X.time x + d)]

/-- The stretches of parameters about two visits do not meet. -/
lemma eq_of_near {x y : Fin D.numCrossings × Bool} {t : ℝ} {k l : ℤ}
    (hx : |t - X.time x - k| ≤ 3 * X.radius) (hy : |t - X.time y - l| ≤ 3 * X.radius) :
    x = y := by
  set d := t - X.time x - k with hd
  set e := t - X.time y - l with he
  have ex : X.time x + d + k = t := by rw [hd]; ring
  have ey : X.time y + e + l = t := by rw [he]; ring
  have hh := (X.curve_two_eq x hx k).symm
  rw [ex, ← ey, X.curve_two_eq y hy l] at hh
  have hb : x.2 = y.2 := by
    cases hx2 : x.2 <;> cases hy2 : y.2 <;> simp [hx2, hy2] at hh <;> first | rfl | linarith
  obtain ⟨hu, eu⟩ := X.exists_square_eq_shadow x hx
  obtain ⟨hv, ev⟩ := X.exists_square_eq_shadow y hy
  have hper : Function.Periodic K.shadow 1 := fun s => by
    simp [Knot.shadow, K.periodic_curve s]
  refine Prod.ext ?_ hb
  by_contra hne
  refine disjoint_left.1 (X.disjoint_chart x.1 y.1 hne) ⟨_, hu, rfl⟩ ⟨_, hv, ?_⟩
  show X.square y.1 _ = X.square x.1 _
  rw [eu, ev, show X.time y + e = X.time x + d + ((k - l : ℤ) : ℝ) by push_cast; linarith]
  simpa using hper.int_mul (k - l) _

/-- The stretch of parameters about a visit is shorter than a period. -/
lemma six_mul_radius_lt_one [Nonempty (Fin D.numCrossings)] : 6 * X.radius < 1 := by
  by_contra hle
  rw [not_lt] at hle
  have c : Fin D.numCrossings := Classical.arbitrary _
  have hr := X.radius_pos
  obtain ⟨hu, eu⟩ := X.exists_square_eq_shadow (c, false) (d := 1 / 2) (by
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith)
  obtain ⟨hv, ev⟩ := X.exists_square_eq_shadow (c, false) (d := -(1 / 2)) (by
    rw [abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith)
  have e := X.injOn_chart c hu hv (eu.trans (Eq.trans ?_ ev.symm))
  · have h := congrArg Prod.snd e
    simp only [axisPoint, Bool.false_eq_true, if_false, neg_inj] at h
    rw [div_left_inj' hr.ne'] at h
    linarith
  · rw [show X.time (c, false) + 1 / 2 = X.time (c, false) + -(1 / 2) + 1 by ring]
    exact K.periodic_shadow _

/-- The bump of a visit: `1` within five halves of the radius of it, `0` from three radii on. -/
def bump (x : Fin D.numCrossings × Bool) (t : ℝ) : ℝ :=
  plateau (cos (2 * π * (3 * X.radius))) (cos (2 * π * (5 / 2 * X.radius))) (t - X.time x)

/-- A bump that does not vanish is near its visit. -/
lemma exists_near_of_bump_ne {x : Fin D.numCrossings × Bool} {t : ℝ} (h : X.bump x t ≠ 0) :
    ∃ k : ℤ, |t - X.time x - k| < 3 * X.radius := by
  have : Nonempty (Fin D.numCrossings) := ⟨x.1⟩
  exact exists_abs_lt_of_plateau_ne (by linarith [X.radius_pos]) (by linarith [X.radius_pos])
    (by linarith [X.six_mul_radius_lt_one]) h

/-- Near a visit only its bump is non-zero. -/
lemma bump_eq {x : Fin D.numCrossings × Bool} {t : ℝ} {k : ℤ}
    (h : |t - X.time x - k| ≤ 5 / 2 * X.radius) (y : Fin D.numCrossings × Bool) :
    X.bump y t = if y = x then 1 else 0 := by
  have : Nonempty (Fin D.numCrossings) := ⟨x.1⟩
  split_ifs with hy
  · subst hy
    exact plateau_eq_one (by linarith [X.radius_pos]) (by linarith [X.six_mul_radius_lt_one]) h
  · by_contra hne
    obtain ⟨l, hl⟩ := X.exists_near_of_bump_ne hne
    exact hy (X.eq_of_near hl.le (h.trans (by linarith [X.radius_pos])))

/-- The factor by which the direction across a visit runs along the other strand: to the left. -/
def turn (x : Fin D.numCrossings × Bool) : ℝ :=
  if x.2 then D.sign x.1 * X.radius else -(D.sign x.1 * X.radius)

/-- The strip across a visit along the other strand of its crossing, moved to the origin. -/
def across (x : Fin D.numCrossings × Bool) (a : ℝ) : ℝ × ℝ :=
  K.shadow (X.time (x.1, !x.2) + X.turn x * a) - K.shadow (X.time (x.1, !x.2))

/-- The ribbon along the shadow, with parameters along it and across it. -/
def ribbon (p : ℝ × ℝ) : ℝ × ℝ :=
  K.shadow p.1 + ((∑ x, X.bump x p.1 • (X.across x p.2 - p.2 • K.leftNormal p.1)) +
    p.2 • K.leftNormal p.1)

/-- The middle line of the ribbon is the shadow. -/
lemma ribbon_zero (t : ℝ) : X.ribbon (t, 0) = K.shadow t := by
  simp [ribbon, across]

/-- Near a visit the ribbon is the sum of the two strands. -/
lemma ribbon_eq_of_near {x : Fin D.numCrossings × Bool} {t : ℝ} {k : ℤ}
    (h : |t - X.time x - k| ≤ 5 / 2 * X.radius) (a : ℝ) :
    X.ribbon (t, a) = K.shadow t + X.across x a := by
  simp [ribbon, X.bump_eq h]

/-- Near an upper visit the ribbon is the square chart, across along the second axis. -/
lemma ribbon_upper (c : Fin D.numCrossings) {u : ℝ} (hu : |u| ≤ 5 / 2) (k : ℤ) (a : ℝ) :
    X.ribbon (X.time (c, true) + D.sign c * (X.radius * u) + k, a) =
      X.square c (u, -(D.sign c * a)) := by
  have hs : |(D.sign c : ℝ)| = 1 := by
    cases h : D.isPositive c <;> simp [LinkDiagram.sign, h]
  rw [X.ribbon_eq_of_near (x := (c, true)) (k := k)]
  · have hk : K.shadow (X.time (c, true) + D.sign c * (X.radius * u) + k) =
        K.shadow (X.time (c, true) + D.sign c * (X.radius * u)) := by
      simp only [Knot.shadow]
      exact congrArg groundPoint (by simpa using K.periodic_curve.int_mul k _)
    simp only [across, turn, if_true, Bool.not_true, hk, square, LinkDiagram.Visits.scaledChart,
      Link.crossingChart, Knot.shadow_apply]
    rw [add_sub_assoc]
    congr 4
    ring
  · rw [show X.time (c, true) + D.sign c * (X.radius * u) + k - X.time (c, true) - k =
      D.sign c * (X.radius * u) by ring, abs_mul, abs_mul, hs, abs_of_pos X.radius_pos]
    nlinarith [X.radius_pos]

/-- Near a lower visit the ribbon is the square chart, across along the first axis backwards. -/
lemma ribbon_lower (c : Fin D.numCrossings) {v : ℝ} (hv : |v| ≤ 5 / 2) (k : ℤ) (a : ℝ) :
    X.ribbon (X.time (c, false) - X.radius * v + k, a) = X.square c (-a, v) := by
  rw [X.ribbon_eq_of_near (x := (c, false)) (k := k)]
  · have hk : K.shadow (X.time (c, false) - X.radius * v + k) =
        K.shadow (X.time (c, false) - X.radius * v) := by
      simp only [Knot.shadow]
      exact congrArg groundPoint (by simpa using K.periodic_curve.int_mul k _)
    have hm := X.meets c
    simp only [Knot.shadow_apply] at hm
    simp only [across, turn, Bool.false_eq_true, if_false, Bool.not_false, hk, square,
      LinkDiagram.Visits.scaledChart, Link.crossingChart, Knot.shadow_apply]
    rw [show X.time (c, true) + -((D.sign c : ℝ) * X.radius) * a =
      X.time (c, true) + (D.sign c : ℝ) * (X.radius * -a) by ring,
      show X.time (c, false) + -(X.radius * v) = X.time (c, false) - X.radius * v by ring, hm]
    abel
  · rw [show X.time (c, false) - X.radius * v + k - X.time (c, false) - k = -(X.radius * v) by ring,
      abs_neg, abs_mul, abs_of_pos X.radius_pos]
    nlinarith [X.radius_pos]

/-- The shadow of a knot in general position is immersed. -/
lemma deriv_shadow_ne_zero (X : Crossings D K.1) (t : ℝ) : deriv K.shadow t ≠ 0 := by
  have h := X.generic.immersed ⟨0, Nat.one_pos.trans_eq (K.2 : K.1.numComponents = 1).symm⟩ t
  rwa [Knot.shadow_apply] at h

/-- In a square the two strands cross in the direction given by the sign of the crossing. -/
lemma sign_mul_cross_pos (c : Fin D.numCrossings) {u : ℝ × ℝ}
    (hu : u ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-3 : ℝ) 3) :
    0 < (D.sign c : ℝ) * Link.planeCross
      (deriv K.shadow (X.time (c, true) + D.sign c * (X.radius * u.1)))
      (deriv K.shadow (X.time (c, false) - X.radius * u.2)) := by
  set g : ℝ × ℝ → ℝ := fun u => (D.sign c : ℝ) * Link.planeCross
      (deriv K.shadow (X.time (c, true) + D.sign c * (X.radius * u.1)))
      (deriv K.shadow (X.time (c, false) - X.radius * u.2)) with hg
  have hd : Continuous (deriv K.shadow) := K.contDiff_shadow.continuous_deriv (by simp)
  have hne : ∀ v ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-3 : ℝ) 3, g v ≠ 0 := fun v hv => by
    have h := X.cross_ne c v hv
    simp only [Knot.shadow_apply, ← sub_eq_add_neg] at h
    exact mul_ne_zero (fun h0 => by simpa [h0] using sign_mul_self (D := D) c) h
  have h0 : ((0 : ℝ), (0 : ℝ)) ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-3 : ℝ) 3 := by simp
  have hp : 0 < g (0, 0) := by
    have h := X.positive c
    have hn := hne _ h0
    simp only [hg, mul_zero, add_zero, sub_zero] at hn ⊢
    simp only [Knot.shadow_apply] at h
    cases hb : D.isPositive c <;> simp [LinkDiagram.sign, hb] at h hn ⊢
    · exact lt_of_le_of_ne h hn
    · exact h
  by_contra hle
  have hc : ContinuousOn g (Icc (-3 : ℝ) 3 ×ˢ Icc (-3 : ℝ) 3) := by
    refine Continuous.continuousOn ?_
    simp only [hg, Link.planeCross]
    fun_prop
  obtain ⟨v, hv, e⟩ := ((convex_Icc (-3 : ℝ) 3).prod (convex_Icc (-3 : ℝ) 3)).isPreconnected
    |>.intermediate_value hu h0 hc ⟨not_lt.1 hle, hp.le⟩
  exact hne v hv e

/-- The direction across a visit is to the left all along its stretch. -/
lemma cross_turn_pos (x : Fin D.numCrossings × Bool) {t : ℝ} {k : ℤ}
    (h : |t - X.time x - k| ≤ 3 * X.radius) :
    0 < Link.planeCross (deriv K.shadow t)
      (X.turn x • deriv K.shadow (X.time (x.1, !x.2))) := by
  set d := t - X.time x - k with hd
  have et : deriv K.shadow t = deriv K.shadow (X.time x + d) := by
    rw [show t = X.time x + d + k by rw [hd]; ring]
    simpa using K.periodic_deriv_shadow.int_mul k (X.time x + d)
  obtain ⟨hu, -⟩ := X.exists_square_eq_shadow x h
  have hpos := X.sign_mul_cross_pos x.1 hu
  have hr := X.radius_pos
  rw [et]
  obtain ⟨c, b⟩ := x
  cases b <;> simp only [axisPoint, Bool.false_eq_true, if_false, if_true] at hpos
  · rw [show X.time (c, false) - X.radius * -(d / X.radius) = X.time (c, false) + d by
      rw [mul_neg, mul_div_cancel₀ _ hr.ne', sub_neg_eq_add], mul_zero, mul_zero, add_zero] at hpos
    simp only [turn, Bool.false_eq_true, if_false, Bool.not_false, Link.planeCross,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hpos ⊢
    have := mul_pos hr hpos
    nlinarith
  · rw [show X.time (c, true) + D.sign c * (X.radius * (D.sign c * (d / X.radius))) =
      X.time (c, true) + (D.sign c * D.sign c) * (X.radius * (d / X.radius)) by ring,
      sign_mul_self, one_mul, mul_div_cancel₀ _ hr.ne', mul_zero, sub_zero] at hpos
    simp only [turn, if_true, Bool.not_true, Link.planeCross,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hpos ⊢
    have := mul_pos hr hpos
    nlinarith

/-- The bumps have period one. -/
lemma periodic_bump (x : Fin D.numCrossings × Bool) : Function.Periodic (X.bump x) 1 := fun t => by
  simp only [bump, show t + 1 - X.time x = t - X.time x + 1 by ring, plateau_add_one]

/-- The ribbon has period one along the shadow. -/
lemma ribbon_add_one (t a : ℝ) : X.ribbon (t + 1, a) = X.ribbon (t, a) := by
  simp only [ribbon, Knot.leftNormal, K.periodic_shadow t, K.periodic_deriv_shadow t,
    X.periodic_bump _ t]

/-- The ribbon is smooth. -/
lemma contDiff_ribbon : ContDiff ℝ ∞ X.ribbon := by
  have hs := K.contDiff_shadow
  have hd : ContDiff ℝ ∞ (deriv K.shadow) := (contDiff_infty_iff_deriv.1 hs).2
  have hn : ContDiff ℝ ∞ fun p : ℝ × ℝ => K.leftNormal p.1 := by
    simp only [Knot.leftNormal, Link.turnLeft]
    exact ((hd.snd.comp contDiff_fst).neg).prodMk (hd.fst.comp contDiff_fst)
  refine (hs.comp contDiff_fst).add ((ContDiff.sum fun x _ => ?_).add (contDiff_snd.smul hn))
  refine (((contDiff_plateau _ _).comp (contDiff_id.sub contDiff_const)).comp contDiff_fst).smul ?_
  exact ((hs.comp (contDiff_const.add (contDiff_const.mul contDiff_snd))).sub contDiff_const).sub
    (contDiff_snd.smul hn)

/-- The direction across the ribbon on its middle line. -/
def transverse (t : ℝ) : ℝ × ℝ :=
  (∑ x, X.bump x t • (X.turn x • deriv K.shadow (X.time (x.1, !x.2)) - K.leftNormal t)) +
    K.leftNormal t

/-- The velocity across the ribbon. -/
lemma hasDerivAt_ribbon (t : ℝ) : HasDerivAt (fun a => X.ribbon (t, a)) (X.transverse t) 0 := by
  have hlin : HasDerivAt (fun a : ℝ => a • K.leftNormal t) (K.leftNormal t) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const (K.leftNormal t)
  have key : ∀ x, HasDerivAt (fun a => X.bump x t • (X.across x a - a • K.leftNormal t))
      (X.bump x t • (X.turn x • deriv K.shadow (X.time (x.1, !x.2)) - K.leftNormal t)) 0 :=
    fun x => by
    have h1 : HasDerivAt (fun a => X.time (x.1, !x.2) + X.turn x * a) (X.turn x) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (X.turn x)).const_add (X.time (x.1, !x.2))
    exact ((((K.contDiff_shadow.differentiable (by simp) _).hasDerivAt.scomp_of_eq (x := (0 : ℝ))
      h1 (by simp))).sub_const (K.shadow (X.time (x.1, !x.2))) |>.fun_sub hlin).const_smul
      (X.bump x t)
  exact ((HasDerivAt.fun_sum fun x _ => key x).fun_add hlin).const_add (K.shadow t)

/-- The direction across is strictly to the left. -/
lemma cross_transverse_pos (t : ℝ) :
    0 < Link.planeCross (deriv K.shadow t) (X.transverse t) := by
  have hn : 0 < Link.planeCross (deriv K.shadow t) (K.leftNormal t) :=
    Link.planeCross_turnLeft_pos (X.deriv_shadow_ne_zero t)
  by_cases h : ∃ x, X.bump x t ≠ 0
  · obtain ⟨x, hx⟩ := h
    obtain ⟨k, hk⟩ := X.exists_near_of_bump_ne hx
    have hz : ∀ y, y ≠ x → X.bump y t = 0 := fun y hy => by
      by_contra hne
      obtain ⟨l, hl⟩ := X.exists_near_of_bump_ne hne
      exact hy (X.eq_of_near hl.le hk.le)
    rw [transverse, Finset.sum_eq_single x (fun y _ hy => by rw [hz y hy, zero_smul]) (by simp)]
    have hx' := X.cross_turn_pos x hk.le
    have h0 : 0 ≤ X.bump x t := Real.smoothTransition.nonneg _
    have h1 : X.bump x t ≤ 1 := Real.smoothTransition.le_one _
    simp only [Link.planeCross, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      Prod.fst_sub, Prod.snd_sub, smul_eq_mul] at hx' hn ⊢
    rcases h1.lt_or_eq with h | h
    · nlinarith [mul_nonneg h0 hx'.le, mul_pos (sub_pos.2 h) hn]
    · rw [h]; linarith
  · simp only [not_exists, not_not] at h
    simpa [transverse, h] using hn


/-- The coordinates about the knot given by the ribbon and the height, on their covering space. -/
def ribbonLift (u : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  planeHeightHomeomorph (X.ribbon (u 0 / (2 * π), u 1), K.curve (u 0 / (2 * π)) 2 + u 2)

/-- The coordinates about the knot given by the ribbon and the height. -/
def ribbonMap (p : Circle × ℂ) : EuclideanSpace ℝ (Fin 3) :=
  X.ribbonLift !₂[Complex.arg (p.1 : ℂ), p.2.re, p.2.im]

/-- The coordinates agree at points of the covering space over one point. -/
lemma ribbonLift_eq_of_circlePlane_eq {u u' : EuclideanSpace ℝ (Fin 3)}
    (h : circlePlane u = circlePlane u') : X.ribbonLift u = X.ribbonLift u' := by
  rw [circlePlane_apply, circlePlane_apply, Prod.mk.injEq, Complex.mk.injEq] at h
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h.1
  have e : u 0 / (2 * π) = u' 0 / (2 * π) + m := by
    rw [hm]; field_simp
  have e1 : X.ribbon (u' 0 / (2 * π) + m, u' 1) = X.ribbon (u' 0 / (2 * π), u' 1) := by
    simpa using Function.Periodic.int_mul (f := fun t => X.ribbon (t, u' 1))
      (fun t => X.ribbon_add_one t _) m (u' 0 / (2 * π))
  have e2 : K.curve (u' 0 / (2 * π) + m) = K.curve (u' 0 / (2 * π)) := by
    simpa using K.periodic_curve.int_mul m (u' 0 / (2 * π))
  simp only [ribbonLift, e, h.2.1, h.2.2, e1, e2]

/-- The map read on the covering space is the lift. -/
lemma ribbonMap_circlePlane (u : EuclideanSpace ℝ (Fin 3)) :
    X.ribbonMap (circlePlane u) = X.ribbonLift u :=
  X.ribbonLift_eq_of_circlePlane_eq (circlePlane_arg _)

/-- The map in terms of the parameter of the knot. -/
lemma ribbonMap_exp (t : ℝ) (x : ℂ) :
    X.ribbonMap (Circle.exp (2 * π * t), x) =
      planeHeightHomeomorph (X.ribbon (t, x.re), K.curve t 2 + x.im) := by
  have h := X.ribbonMap_circlePlane !₂[2 * π * t, x.re, x.im]
  simpa [circlePlane_apply, ribbonLift, pi_ne_zero] using h

/-- The middle of the coordinates is the knot. -/
lemma ribbonMap_zero (t : ℝ) : X.ribbonMap (Circle.exp (2 * π * t), 0) = K.curve t := by
  rw [ribbonMap_exp, Complex.zero_re, Complex.zero_im, ribbon_zero, add_zero]
  exact planeHeightHomeomorph.apply_symm_apply _

/-- The lift is smooth. -/
lemma contDiff_ribbonLift : ContDiff ℝ ∞ X.ribbonLift := by
  have hp : ∀ j : Fin 3, ContDiff ℝ ∞ fun u : EuclideanSpace ℝ (Fin 3) => u j :=
    fun j => contDiff_piLp_apply (p := 2)
  have hR := X.contDiff_ribbon.comp (((hp 0).div_const (2 * π)).prodMk (hp 1))
  refine contDiff_euclidean.2 fun j => ?_
  fin_cases j <;> simp [ribbonLift, planeHeightHomeomorph]
  · exact hR.fst
  · exact hR.snd
  · exact ((contDiff_euclidean.1 K.contDiff_curve 2).comp ((hp 0).div_const _)).add (hp 2)

/-- The map is continuous. -/
lemma continuous_ribbonMap : Continuous X.ribbonMap := by
  have hq : IsOpenQuotientMap circlePlane :=
    ⟨surjective_circlePlane, circlePlane.continuous, isOpenMap_circlePlane⟩
  rw [hq.isQuotientMap.continuous_iff, show X.ribbonMap ∘ circlePlane = X.ribbonLift from
    funext X.ribbonMap_circlePlane]
  exact X.contDiff_ribbonLift.continuous

/-- On the knot the Jacobian of the coordinates is positive. -/
lemma det_ribbonLift_pos (θ : ℝ) : 0 < (fderiv ℝ X.ribbonLift !₂[θ, 0, 0]).det := by
  set v : EuclideanSpace ℝ (Fin 3) := !₂[θ, 0, 0] with hv
  set L := fderiv ℝ X.ribbonLift v with hLdef
  have hL : HasFDerivAt X.ribbonLift L v :=
    (X.contDiff_ribbonLift.differentiable (by simp) v).hasFDerivAt
  let e : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun j => EuclideanSpace.single j 1
  have hC : HasDerivAt K.curve (deriv K.curve (θ / (2 * π))) (θ / (2 * π)) :=
    (K.contDiff_curve.differentiable (by simp) _).hasDerivAt
  have h0 : L (e 0) = (2 * π)⁻¹ • deriv K.curve (θ / (2 * π)) := by
    refine (hL.hasLineDerivAt (e 0)).unique ?_
    have h1 : HasDerivAt (fun s : ℝ => (θ + s) / (2 * π)) (2 * π)⁻¹ 0 := by
      simpa [div_eq_mul_inv] using ((hasDerivAt_id (0 : ℝ)).const_add θ).mul_const (2 * π)⁻¹
    refine (hC.scomp_of_eq (x := (0 : ℝ)) h1 (by simp)).congr_of_eventuallyEq
      (Eventually.of_forall fun s => ?_)
    simp [ribbonLift, hv, e, ribbon_zero]
    exact planeHeightHomeomorph.apply_symm_apply _
  have h1 : L (e 1) = (X.transverse (θ / (2 * π))).1 • e 0 +
      (X.transverse (θ / (2 * π))).2 • e 1 := by
    refine (hL.hasLineDerivAt (e 1)).unique ?_
    have hR := X.hasDerivAt_ribbon (θ / (2 * π))
    refine ((((hasFDerivAt_fst (𝕜 := ℝ)).comp_hasDerivAt (0 : ℝ) hR).smul_const (e 0)).fun_add
      (((hasFDerivAt_snd (𝕜 := ℝ)).comp_hasDerivAt (0 : ℝ) hR).smul_const (e 1))
      |>.add_const (K.curve (θ / (2 * π)) 2 • e 2)).congr_of_eventuallyEq
      (Eventually.of_forall fun s => ?_)
    ext i
    fin_cases i <;> simp [ribbonLift, hv, e, planeHeightHomeomorph]
  have h2 : L (e 2) = e 2 := by
    refine (hL.hasLineDerivAt (e 2)).unique ?_
    have h2' := ((hasDerivAt_id (0 : ℝ)).smul_const (e 2)).const_add (K.curve (θ / (2 * π)))
    rw [one_smul] at h2'
    refine h2'.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    ext i
    fin_cases i <;> simp [ribbonLift, hv, e, planeHeightHomeomorph, ribbon_zero, Knot.shadow,
      groundPoint]
  have hd : deriv K.shadow (θ / (2 * π)) =
      (deriv K.curve (θ / (2 * π)) 0, deriv K.curve (θ / (2 * π)) 1) := by
    have := K.1.deriv_shadow ⟨0, Nat.one_pos.trans_eq (K.2 : K.1.numComponents = 1).symm⟩
      (θ / (2 * π))
    rwa [Knot.shadow_apply, Knot.curve_apply] at this
  have hpos := X.cross_transverse_pos (θ / (2 * π))
  rw [hd] at hpos
  simp only [Link.planeCross] at hpos
  rw [ContinuousLinearMap.det,
    ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_apply,
    EuclideanSpace.basisFun_repr, ContinuousLinearMap.coe_coe]
  simp only [e] at h0 h1 h2
  simp [h0, h1, h2]
  have : 0 < π⁻¹ * 2⁻¹ := by positivity
  nlinarith [mul_pos this hpos]

/-- The coordinates are a tube about the knot on a thin enough solid torus, and keep the
orientation there. -/
theorem eventually_ribbonTube : ∀ᶠ δ : ℝ in 𝓝[>] 0,
    IsOpenEmbedding (fun p : Circle × Metric.ball (0 : ℂ) δ => X.ribbonMap (p.1, p.2)) ∧
      ∀ v, (circlePlane v).2 ∈ Metric.ball (0 : ℂ) δ → 0 < (fderiv ℝ X.ribbonLift v).det ∧
        IsOrientationPreservingAt (fun u => X.ribbonMap (circlePlane u)) v := by
  set C : Set (Circle × ℂ) := univ ×ˢ {0}
  have hC : IsCompact C := isCompact_univ.prod isCompact_singleton
  have hlift : ∀ p ∈ C, ∃ θ : ℝ, circlePlane !₂[θ, 0, 0] = p := fun p hp => by
    refine ⟨Complex.arg (p.1 : ℂ), ?_⟩
    have h := circlePlane_arg p
    rwa [show p.2 = 0 from hp.2, Complex.zero_re, Complex.zero_im] at h
  set P : Set (EuclideanSpace ℝ (Fin 3)) := {u | 0 < (fderiv ℝ X.ribbonLift u).det} with hP
  have hPo : IsOpen P := isOpen_lt continuous_const
    (ContinuousLinearMap.continuous_det.comp (X.contDiff_ribbonLift.continuous_fderiv (by simp)))
  have hPp : ∀ u u', circlePlane u = circlePlane u' → u ∈ P → u' ∈ P := fun u u' h hu => by
    obtain ⟨c, rfl⟩ : ∃ c, u' = u + c := ⟨u' - u, by abel⟩
    have e : (fun z => X.ribbonLift (z + c)) = X.ribbonLift := funext fun z => by
      refine X.ribbonLift_eq_of_circlePlane_eq ?_
      simp only [circlePlane_apply, PiLp.add_apply, Prod.mk.injEq, Complex.mk.injEq,
        Circle.exp_add] at h ⊢
      exact ⟨by rw [left_eq_mul.1 h.1, mul_one], by linarith [h.2.1], by linarith [h.2.2]⟩
    show 0 < (fderiv ℝ X.ribbonLift (u + c)).det
    rw [← fderiv_comp_add_right, e]
    exact hu
  have hloc : ∀ u ∈ P, ∃ L : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3),
      HasStrictFDerivAt X.ribbonLift
        (L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) u := fun u hu => by
    refine ⟨(fderiv ℝ X.ribbonLift u).toContinuousLinearEquivOfDetNeZero (ne_of_gt hu), ?_⟩
    exact ((X.contDiff_ribbonLift.contDiffAt (x := u)).hasStrictFDerivAt (by simp)).congr_fderiv
      (ContinuousLinearMap.ext fun x => rfl)
  have hmap : ∀ u ∈ P, 𝓝 (X.ribbonLift u) ≤ map X.ribbonMap (𝓝 (circlePlane u)) := fun u hu => by
    obtain ⟨L, hL⟩ := hloc u hu
    rw [← hL.map_nhds_eq_of_equiv,
      show X.ribbonLift = X.ribbonMap ∘ circlePlane from funext fun w =>
        (X.ribbonMap_circlePlane w).symm, ← map_map]
    exact map_mono (circlePlane.continuous.tendsto u)
  have hinj : InjOn X.ribbonMap C := by
    intro p hp q hq e
    obtain ⟨θ, rfl⟩ := hlift p hp
    obtain ⟨φ, rfl⟩ := hlift q hq
    have hz : ∀ θ : ℝ, circlePlane !₂[θ, 0, 0] = (Circle.exp (2 * π * (θ / (2 * π))), 0) := by
      intro θ
      simp only [circlePlane_apply]
      rw [mul_div_cancel₀ _ (by positivity : (2 * π : ℝ) ≠ 0)]
      exact Prod.ext (by simp) (by simp; rfl)
    rw [hz, hz, ribbonMap_zero, ribbonMap_zero] at e
    rw [hz, hz]
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp
      ((QuotientAddGroup.eq).mp (K.coe_eq_of_curve_eq e))
    refine Prod.ext (Circle.exp_eq_exp.2 ⟨-k, ?_⟩) rfl
    simp only [zsmul_eq_mul, mul_one] at hk
    push_cast
    linear_combination 2 * π * hk
  obtain ⟨U, hU, hinjU⟩ := hinj.exists_mem_nhdsSet hC
    (fun p _ => X.continuous_ribbonMap.continuousAt) fun p hp => by
      obtain ⟨θ, rfl⟩ := hlift p hp
      obtain ⟨L, hL⟩ := hloc _ (X.det_ribbonLift_pos θ)
      set H := hL.toOpenPartialHomeomorph X.ribbonLift
      refine ⟨circlePlane '' H.source, (isOpenMap_circlePlane _ H.open_source).mem_nhds
        ⟨_, hL.mem_toOpenPartialHomeomorph_source, rfl⟩, ?_⟩
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
      rw [ribbonMap_circlePlane, ribbonMap_circlePlane] at hab
      rw [H.injOn ha hb hab]
  obtain ⟨O, hO, hCO, hOs⟩ := mem_nhdsSet_iff_exists.1 (inter_mem hU
    ((isOpenMap_circlePlane P hPo).mem_nhdsSet.2 fun p hp => by
      obtain ⟨θ, rfl⟩ := hlift p hp
      exact ⟨_, X.det_ribbonLift_pos θ, rfl⟩))
  obtain ⟨A, B, -, hB, hA, h0, hAB⟩ := generalized_tube_lemma isCompact_univ
    (isCompact_singleton (x := (0 : ℂ))) hO hCO
  obtain ⟨δ₀, hδ₀, hδB⟩ := Metric.isOpen_iff.1 hB 0 (h0 rfl)
  filter_upwards [Ioo_mem_nhdsGT hδ₀] with δ hδ
  have hmem : ∀ p : Circle × ℂ, p.2 ∈ Metric.ball 0 δ → p ∈ U ∧ p ∈ circlePlane '' P :=
    fun p hp => hOs (hAB ⟨hA trivial, hδB (Metric.ball_subset_ball hδ.2.le hp)⟩)
  refine ⟨?_, fun v hv => ?_⟩
  · have hι : IsOpenEmbedding fun p : Circle × Metric.ball (0 : ℂ) δ => (p.1, (p.2 : ℂ)) :=
      IsOpenEmbedding.id.prodMap Metric.isOpen_ball.isOpenEmbedding_subtypeVal
    refine .of_continuous_injective_isOpenMap (X.continuous_ribbonMap.comp hι.continuous)
      (fun p q e => hι.injective (hinjU (hmem _ p.2.2).1 (hmem _ q.2.2).1 e))
      (isOpenMap_iff_nhds_le.2 fun p => ?_)
    obtain ⟨u, hu, he⟩ := (hmem (p.1, (p.2 : ℂ)) p.2.2).2
    show 𝓝 (X.ribbonMap (p.1, (p.2 : ℂ))) ≤
      map (X.ribbonMap ∘ fun p : Circle × Metric.ball (0 : ℂ) δ => (p.1, (p.2 : ℂ))) (𝓝 p)
    rw [← map_map, hι.map_nhds_eq, ← he, ribbonMap_circlePlane]
    exact hmap u hu
  · obtain ⟨u, hu, he⟩ := (hmem _ hv).2
    have hv' : v ∈ P := hPp u v he hu
    refine ⟨hv', ?_⟩
    obtain ⟨L, hL⟩ := hloc v hv'
    simp only [ribbonMap_circlePlane]
    rw [isOrientationPreservingAt_iff_det_pos hL.hasFDerivAt
      (Eventually.of_forall fun _ => X.contDiff_ribbonLift.continuous.continuousAt),
      ← hL.hasFDerivAt.fderiv]
    exact hv'


/-- The parameters at least twice the radius away from every visit. -/
def farParams : Set ℝ := {t | ∀ x (k : ℤ), 2 * X.radius ≤ |t - X.time x - k|}

/-- A far parameter lies over no square of half side three halves. -/
lemma shadow_notMem_of_far {t : ℝ} (ht : t ∈ X.farParams) (c : Fin D.numCrossings) :
    K.shadow t ∉ X.square c '' (Icc (-(3 / 2)) (3 / 2) ×ˢ Icc (-(3 / 2)) (3 / 2)) := by
  rintro ⟨u, ⟨hu1, hu2⟩, e⟩
  have hr := X.radius_pos
  have hu : u ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-3 : ℝ) 3 :=
    ⟨⟨by linarith [hu1.1], by linarith [hu1.2]⟩, by linarith [hu2.1], by linarith [hu2.2]⟩
  have e' : K.1.shadow (X.comp (c, true)) t = X.square c u := by rw [Knot.shadow_apply, e]
  rcases X.meets_chart c u hu (X.comp (c, true), t) e' with ⟨-, -, k, hk⟩ | ⟨-, -, k, hk⟩
  · have h := ht (c, true) (-k)
    rw [show t - X.time (c, true) - ((-k : ℤ) : ℝ) = (D.sign c : ℝ) * (X.radius * u.1) by
      push_cast; simp only at hk ⊢; linarith, abs_mul, abs_mul, abs_of_pos hr,
      show |(D.sign c : ℝ)| = 1 by cases hb : D.isPositive c <;> simp [LinkDiagram.sign, hb],
      one_mul] at h
    nlinarith [abs_le.2 hu1]
  · have h := ht (c, false) (-k)
    rw [show t - X.time (c, false) - ((-k : ℤ) : ℝ) = -(X.radius * u.2) by
      push_cast; simp only at hk ⊢; linarith, abs_neg, abs_mul, abs_of_pos hr] at h
    nlinarith [abs_le.2 hu2]

/-- The only parameters over the point of a far parameter are the congruent ones. -/
lemma exists_eq_add_int_of_far {t t' : ℝ} (ht : t ∈ X.farParams)
    (he : K.shadow t = K.shadow t') : ∃ m : ℤ, t = t' + m := by
  by_contra hne
  let i : Fin K.1.numComponents := ⟨0, Nat.one_pos.trans_eq (K.2 : K.1.numComponents = 1).symm⟩
  have hfr : ∀ s, K.shadow (Int.fract s) = K.shadow s := fun s => by
    conv_rhs => rw [← Int.fract_add_floor s]
    simpa using (K.periodic_shadow.int_mul ⌊s⌋ (Int.fract s)).symm
  obtain ⟨x, hx⟩ := (X.mem_range (i, Int.fract t)).2
    ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, (i, Int.fract t'),
      ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, fun ⟨_, k, hk⟩ => hne ⟨⌊t⌋ - ⌊t'⌋ + k, by
        simp only [Int.fract] at hk; push_cast; linarith⟩,
      by simp only [Knot.shadow_apply, hfr, he]⟩
  have h := ht x ⌊t⌋
  rw [show X.time x = Int.fract t from congrArg Prod.snd hx, Int.fract,
    show t - (t - ⌊t⌋) - ⌊t⌋ = 0 by ring, abs_zero] at h
  linarith [X.radius_pos]

/-- Near a far parameter and a parameter over the same point a thin ribbon meets the shadow in its
middle line alone. -/
lemma eventually_eq_zero_of_far {t t' : ℝ} (ht : t ∈ X.farParams) :
    ∀ᶠ q : ℝ × ℝ × ℝ in 𝓝 (0, t, t'), X.ribbon (q.2.1, q.1) = K.shadow q.2.2 → q.1 = 0 := by
  by_cases he : K.shadow t = K.shadow t'
  · obtain ⟨δ, ⟨hemb, -⟩, (hδ : 0 < δ)⟩ :=
      (X.eventually_ribbonTube.and eventually_mem_nhdsWithin).exists
    obtain ⟨m, rfl⟩ := X.exists_eq_add_int_of_far ht he
    have hz : K.curve (t' + m) = K.curve t' := by simpa using K.periodic_curve.int_mul m t'
    have hcz : Continuous fun s => K.curve s 2 :=
      (contDiff_euclidean.1 K.contDiff_curve 2).continuous
    let g : ℝ × ℝ × ℝ → ℂ := fun q =>
      (q.1 : ℂ) + ((K.curve q.2.2 2 - K.curve q.2.1 2 : ℝ) : ℂ) * Complex.I
    have hg : Continuous g :=
      (Complex.continuous_ofReal.comp continuous_fst).add
        ((Complex.continuous_ofReal.comp
          ((hcz.comp (continuous_snd.comp continuous_snd)).sub
            (hcz.comp (continuous_fst.comp continuous_snd)))).mul continuous_const)
    have h0 : g (0, t' + m, t') ∈ Metric.ball (0 : ℂ) δ := by simpa [g, hz] using hδ
    filter_upwards [hg.continuousAt.eventually (Metric.isOpen_ball.mem_nhds h0)] with q hq hR
    have hre : (g q).re = q.1 := by simp [g]
    have him : (g q).im = K.curve q.2.2 2 - K.curve q.2.1 2 := by simp [g]
    have e : X.ribbonMap (Circle.exp (2 * π * q.2.1), g q) =
        X.ribbonMap (Circle.exp (2 * π * q.2.2), 0) := by
      rw [ribbonMap_exp, ribbonMap_zero, hre, him, hR, add_sub_cancel, Knot.shadow]
      exact planeHeightHomeomorph.apply_symm_apply _
    have h := hemb.injective (a₁ := (Circle.exp (2 * π * q.2.1), ⟨g q, hq⟩))
      (a₂ := (Circle.exp (2 * π * q.2.2), ⟨0, Metric.mem_ball_self hδ⟩)) e
    have h' : g q = 0 := congrArg Subtype.val (Prod.ext_iff.1 h).2
    simpa [hre] using congrArg Complex.re h'
  · have hc : Continuous fun q : ℝ × ℝ × ℝ => X.ribbon (q.2.1, q.1) - K.shadow q.2.2 := by
      have h1 := X.contDiff_ribbon.continuous
      have h2 := K.contDiff_shadow.continuous
      fun_prop
    filter_upwards [hc.continuousAt.eventually_ne (x := (0, t, t'))
      (show _ ≠ (0 : ℝ × ℝ) by simpa [ribbon_zero, sub_ne_zero] using he)] with q hq h
    exact absurd (sub_eq_zero.2 h) hq

/-- Away from the visits a thin ribbon keeps out of the squares and meets the shadow in its middle
line alone. -/
theorem eventually_ribbon_far : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ t ∈ X.farParams, ∀ a, |a| < δ →
    (∀ c, X.ribbon (t, a) ∉ X.square c '' (Icc (-(3 / 2)) (3 / 2) ×ˢ Icc (-(3 / 2)) (3 / 2))) ∧
      ∀ t', X.ribbon (t, a) = K.shadow t' → a = 0 := by
  set F : Set ℝ := X.farParams ∩ Icc 0 1
  have hF : IsCompact F := by
    refine isCompact_Icc.inter_left ?_
    simp only [farParams, ofPred_forall]
    exact isClosed_iInter fun x => isClosed_iInter fun k => isClosed_le continuous_const
      (by fun_prop)
  have h1 : ∀ᶠ a : ℝ in 𝓝 0, ∀ t ∈ F, ∀ c,
      X.ribbon (t, a) ∉ X.square c '' (Icc (-(3 / 2)) (3 / 2) ×ˢ Icc (-(3 / 2)) (3 / 2)) := by
    refine hF.eventually_forall_of_forall_eventually fun t ht => eventually_all.2 fun c => ?_
    have hc : IsClosed (X.square c '' (Icc (-(3 / 2)) (3 / 2) ×ˢ Icc (-(3 / 2)) (3 / 2))) :=
      ((isCompact_Icc.prod isCompact_Icc).image (X.continuous_square c)).isClosed
    refine (X.contDiff_ribbon.continuous.comp continuous_swap).continuousAt.eventually
      (hc.isOpen_compl.mem_nhds ?_)
    simpa [ribbon_zero] using X.shadow_notMem_of_far ht.1 c
  have h2 : ∀ᶠ a : ℝ in 𝓝 0, ∀ p ∈ F ×ˢ Icc (0 : ℝ) 1,
      X.ribbon (p.1, a) = K.shadow p.2 → a = 0 :=
    (hF.prod isCompact_Icc).eventually_forall_of_forall_eventually fun p hp =>
      X.eventually_eq_zero_of_far hp.1.1
  obtain ⟨ε, hε, hεa⟩ := Metric.eventually_nhds_iff.1 (h1.and h2)
  filter_upwards [Ioo_mem_nhdsGT hε] with δ hδ t ht a ha
  obtain ⟨ha1, ha2⟩ := hεa (y := a) (by simpa using ha.trans hδ.2)
  have hft : Int.fract t ∈ F := ⟨fun x k => by
    have := ht x (k + ⌊t⌋)
    push_cast at this
    rwa [show t - X.time x - (k + ⌊t⌋) = Int.fract t - X.time x - k by rw [Int.fract]; ring]
      at this, Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  have hrib : X.ribbon (t, a) = X.ribbon (Int.fract t, a) := by
    conv_lhs => rw [← Int.fract_add_floor t]
    simpa using Function.Periodic.int_mul (f := fun s => X.ribbon (s, a))
      (fun s => X.ribbon_add_one s a) ⌊t⌋ (Int.fract t)
  rw [hrib]
  refine ⟨ha1 _ hft, fun t' he => ha2 (Int.fract t, Int.fract t')
    ⟨hft, Int.fract_nonneg t', (Int.fract_lt_one t').le⟩ ?_⟩
  rw [he]
  conv_lhs => rw [← Int.fract_add_floor t']
  simpa using K.periodic_shadow.int_mul ⌊t'⌋ (Int.fract t')

end Crossings

end StateSurface

end Canon

end
