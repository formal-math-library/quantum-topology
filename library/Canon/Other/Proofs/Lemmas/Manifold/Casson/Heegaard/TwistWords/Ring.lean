import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.ThickSurface
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Topology.Homotopy.Path

/-!
# Polar coordinates in the punctured torus

The square with corner `(π, π)` and a disc of radius one left out is read in polar coordinates
about the puncture; past the edge of the square the radius is cut down to the edge. Paths in the
half plane of radii above one with the same ends give homotopic paths in the torus. So the loop
along the edge, run clockwise from the corner, is `b⁻¹`, `a⁻¹`, `b`, `a` in this order, and an arc
from the corner to the puncture that makes a turn on its way is that loop followed by the arc.

## Main results

* `Canon.CassonHeegaard.mk_eq_of_strip`
* `Canon.CassonHeegaard.mk_turnLoop_one`
-/

noncomputable section

open Set Topology Real
open scoped unitInterval

namespace Canon.CassonHeegaard

/-- The point at height `0` with polar coordinates `(R, θ)` about the puncture. -/
def ringPoint (p : ℝ × ℝ) : (Circle × Circle) × ℝ :=
  ((Circle.exp (p.1 * cos p.2), Circle.exp (p.1 * sin p.2)), 0)

theorem continuous_ringPoint : Continuous ringPoint := by unfold ringPoint; fun_prop

theorem ringPoint_add_int_mul (R θ : ℝ) (m : ℤ) :
    ringPoint (R, θ + m * (2 * π)) = ringPoint (R, θ) := by
  simp [ringPoint, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]

/-- The radius of the edge of the square in the direction `θ`. -/
def squareRadius (θ : ℝ) : ℝ := π / max |cos θ| |sin θ|

theorem max_abs_cos_sin_pos (θ : ℝ) : 0 < max |cos θ| |sin θ| := by
  rcases eq_or_ne (cos θ) 0 with h | h
  · refine lt_max_of_lt_right (abs_pos.2 fun hs => ?_)
    have := cos_sq_add_sin_sq θ
    simp [h, hs] at this
  · exact lt_max_of_lt_left (abs_pos.2 h)

theorem continuous_squareRadius : Continuous squareRadius :=
  continuous_const.div (continuous_cos.abs.max continuous_sin.abs) fun θ =>
    (max_abs_cos_sin_pos θ).ne'

theorem pi_le_squareRadius (θ : ℝ) : π ≤ squareRadius θ :=
  (le_div_iff₀ (max_abs_cos_sin_pos θ)).2
    (mul_le_of_le_one_right pi_pos.le (max_le (abs_cos_le_one θ) (abs_sin_le_one θ)))

theorem abs_mul_cos_sin_le {R θ : ℝ} (h0 : 0 ≤ R) (hR : R ≤ squareRadius θ) :
    |R * cos θ| ≤ π ∧ |R * sin θ| ≤ π := by
  have h : R * max |cos θ| |sin θ| ≤ π := (le_div_iff₀ (max_abs_cos_sin_pos θ)).1 hR
  constructor <;> rw [abs_mul, abs_of_nonneg h0]
  · exact (mul_le_mul_of_nonneg_left (le_max_left _ _) h0).trans h
  · exact (mul_le_mul_of_nonneg_left (le_max_right _ _) h0).trans h

theorem eq_of_circle_exp_eq {a b : ℝ} (h : Circle.exp a = Circle.exp b)
    (hab : |a - b| < 2 * π) : a = b := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
  have h1 : |(m : ℝ)| < 1 := by
    rw [show a - b = m * (2 * π) by linarith, abs_mul, abs_of_pos (by positivity : 0 < 2 * π)]
      at hab
    exact (mul_lt_iff_lt_one_left (by positivity)).1 hab
  have : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
  simpa [this] using hm

/-- Inside the square two polar coordinates of a point have the same radius. -/
theorem radius_eq_of_ringPoint_eq {R θ R' θ' : ℝ} (h0 : 0 ≤ R) (hR : R ≤ squareRadius θ)
    (h0' : 0 ≤ R') (hR' : R' < π) (h : ringPoint (R, θ) = ringPoint (R', θ')) : R = R' := by
  obtain ⟨hc, hs⟩ := abs_mul_cos_sin_le h0 hR
  simp only [ringPoint, Prod.mk.injEq, and_true] at h
  have hb : ∀ x : ℝ, |x| ≤ 1 → |R' * x| < π := fun x hx => by
    rw [abs_mul, abs_of_nonneg h0']
    exact (mul_le_of_le_one_right h0' hx).trans_lt hR'
  have e1 := eq_of_circle_exp_eq h.1
    (by linarith [abs_sub (R * cos θ) (R' * cos θ'), hb _ (abs_cos_le_one θ')])
  have e2 := eq_of_circle_exp_eq h.2
    (by linarith [abs_sub (R * sin θ) (R' * sin θ'), hb _ (abs_sin_le_one θ')])
  refine (sq_eq_sq₀ h0 h0').1 ?_
  linear_combination (R * cos θ + R' * cos θ') * e1 + (R * sin θ + R' * sin θ') * e2 -
    R ^ 2 * cos_sq_add_sin_sq θ + R' ^ 2 * cos_sq_add_sin_sq θ'

/-- Inside the square the points of radius above one avoid the puncture. -/
theorem ringPoint_notMem_puncture {R θ : ℝ} (h1 : 1 < R) (hR : R ≤ squareRadius θ) :
    (ringPoint (R, θ)).1 ∉ puncture := by
  rintro ⟨⟨x, y⟩, hv, e⟩
  simp only [ringPoint, Prod.mk.injEq] at e
  obtain ⟨hc, hs⟩ := abs_mul_cos_sin_le (zero_le_one.trans h1.le) hR
  have hx : |x| ≤ 1 := (sq_le_one_iff_abs_le_one x).1 (le_trans (by nlinarith) hv)
  have hy : |y| ≤ 1 := (sq_le_one_iff_abs_le_one y).1 (le_trans (by nlinarith) hv)
  have e1 := eq_of_circle_exp_eq e.1 (by linarith [abs_sub x (R * cos θ), pi_gt_three])
  have e2 := eq_of_circle_exp_eq e.2 (by linarith [abs_sub y (R * sin θ), pi_gt_three])
  simp only [mem_ofPred_eq, e1, e2] at hv
  rw [show (R * cos θ) ^ 2 + (R * sin θ) ^ 2 = R ^ 2 by
    linear_combination R ^ 2 * cos_sq_add_sin_sq θ] at hv
  nlinarith

/-- The torus without the puncture. -/
abbrev HandleTorus : Type := ↥(puncture)ᶜ

/-- Radii above one. -/
abbrev RingStrip : Type := ↥{p : ℝ × ℝ | 1 < p.1}

/-- Polar coordinates in the punctured torus, the radius cut down to the edge of the square. -/
def ringCover : C(RingStrip, HandleTorus) where
  toFun p := ⟨(ringPoint (min p.1.1 (squareRadius p.1.2), p.1.2)).1,
    ringPoint_notMem_puncture (lt_min p.2 ((by linarith [pi_gt_three] : (1 : ℝ) < π).trans_le
      (pi_le_squareRadius _))) (min_le_right _ _)⟩
  continuous_toFun := Continuous.subtype_mk (continuous_fst.comp (continuous_ringPoint.comp
    (((continuous_fst.comp continuous_subtype_val).min (continuous_squareRadius.comp
      (continuous_snd.comp continuous_subtype_val))).prodMk
        (continuous_snd.comp continuous_subtype_val)))) _

/-- Paths in the punctured torus with lifts to the strip with the same ends are homotopic. -/
theorem mk_eq_of_strip {x y : HandleTorus} (γ δ : Path x y) {a b : RingStrip} (P Q : Path a b)
    (hγ : ∀ t, γ t = ringCover (P t)) (hδ : ∀ t, δ t = ringCover (Q t)) :
    Path.Homotopic.Quotient.mk γ = Path.Homotopic.Quotient.mk δ := by
  have hconv : Convex ℝ {p : ℝ × ℝ | 1 < p.1} :=
    convex_halfSpace_gt (IsLinearMap.mk (fun _ _ => rfl) fun _ _ => rfl) 1
  let H : I × I → RingStrip := fun s => ⟨(1 - (s.1 : ℝ)) • (P s.2 : ℝ × ℝ) + (s.1 : ℝ) • (Q s.2),
    hconv (P s.2).2 (Q s.2).2 (sub_nonneg.2 s.1.2.2) s.1.2.1 (by ring)⟩
  have hH : Continuous H := by
    refine Continuous.subtype_mk ?_ _
    have : Continuous fun s : I × I => (s.1 : ℝ) := by fun_prop
    exact ((continuous_const.sub this).smul
      (continuous_subtype_val.comp (P.continuous.comp continuous_snd))).add
      (this.smul (continuous_subtype_val.comp (Q.continuous.comp continuous_snd)))
  refine Path.Homotopic.Quotient.eq.2 ⟨
    { toFun := fun s => ringCover (H s)
      continuous_toFun := ringCover.continuous.comp hH
      map_zero_left := fun t => (congrArg ringCover (Subtype.ext (by simp [H]))).trans (hγ t).symm
      map_one_left := fun t => (congrArg ringCover (Subtype.ext (by simp [H]))).trans (hδ t).symm
      prop' := fun s t ht => ?_ }⟩
  show ringCover (H (s, t)) = γ t
  rw [hγ]
  refine congrArg ringCover (Subtype.ext ?_)
  rcases ht with rfl | rfl <;> simp [H, ← add_smul]

/-- The corner `(π, π)` of the square. -/
def torusCorner : HandleTorus :=
  ⟨(Circle.exp π, Circle.exp π), fun ⟨⟨x, y⟩, hv, e⟩ => by
    have hx : |x| ≤ 1 := (sq_le_one_iff_abs_le_one x).1 (le_trans (by nlinarith) hv)
    have e1 := eq_of_circle_exp_eq (Prod.ext_iff.1 e).1
      (by linarith [abs_sub x π, abs_of_pos pi_pos, pi_gt_three])
    linarith [le_abs_self x, pi_gt_three]⟩

/-- The first circle of the torus through the corner. -/
def handleA : Path torusCorner torusCorner where
  toFun t := ⟨(Circle.exp (π + 2 * π * t), Circle.exp π), fun ⟨⟨x, y⟩, hv, e⟩ => by
    have hy : |y| ≤ 1 := (sq_le_one_iff_abs_le_one y).1 (le_trans (by nlinarith) hv)
    have e1 := eq_of_circle_exp_eq (Prod.ext_iff.1 e).2
      (by linarith [abs_sub y π, abs_of_pos pi_pos, pi_gt_three])
    linarith [le_abs_self y, pi_gt_three]⟩
  continuous_toFun := Continuous.subtype_mk (by fun_prop) _
  source' := Subtype.ext (by simp [torusCorner])
  target' := Subtype.ext (Prod.ext (by simp [torusCorner, Circle.exp_add]) rfl)

/-- The second circle of the torus through the corner. -/
def handleB : Path torusCorner torusCorner where
  toFun t := ⟨(Circle.exp π, Circle.exp (π + 2 * π * t)), fun ⟨⟨x, y⟩, hv, e⟩ => by
    have hx : |x| ≤ 1 := (sq_le_one_iff_abs_le_one x).1 (le_trans (by nlinarith) hv)
    have e1 := eq_of_circle_exp_eq (Prod.ext_iff.1 e).1
      (by linarith [abs_sub x π, abs_of_pos pi_pos, pi_gt_three])
    linarith [le_abs_self x, pi_gt_three]⟩
  continuous_toFun := Continuous.subtype_mk (by fun_prop) _
  source' := Subtype.ext (by simp [torusCorner])
  target' := Subtype.ext (Prod.ext rfl (by simp [torusCorner, Circle.exp_add]))

/-- The point of the strip at the radius of a corner, in the direction `θ`. -/
def stripCorner (θ : ℝ) : RingStrip :=
  ⟨(π * √2, θ), show (1 : ℝ) < π * √2 by
    nlinarith [pi_gt_three, one_le_sqrt.2 (one_le_two (α := ℝ))]⟩

theorem sqrt_one_add_sq (u : ℝ) : 0 < √(1 + u ^ 2) := sqrt_pos.2 (by positivity)

theorem ringCover_edge {θ u C S : ℝ} (hC : cos θ = C) (hS : sin θ = S)
    (hCS : max |C - S * u| |S + C * u| = 1) (h : 1 < π * √(1 + u ^ 2)) :
    (ringCover ⟨(π * √(1 + u ^ 2), θ + arctan u), h⟩ : Circle × Circle) =
      (Circle.exp (π * (C - S * u)), Circle.exp (π * (S + C * u))) := by
  have hs := sqrt_one_add_sq u
  have hc : cos (θ + arctan u) = (C - S * u) / √(1 + u ^ 2) := by
    rw [cos_add, hC, hS, cos_arctan, sin_arctan]; ring
  have hn : sin (θ + arctan u) = (S + C * u) / √(1 + u ^ 2) := by
    rw [sin_add, hC, hS, cos_arctan, sin_arctan]; ring
  have hr : squareRadius (θ + arctan u) = π * √(1 + u ^ 2) := by
    rw [squareRadius, hc, hn, abs_div, abs_div, abs_of_pos hs, max_div_div_right hs.le, hCS]
    field_simp
  show (ringPoint (min (π * √(1 + u ^ 2)) (squareRadius (θ + arctan u)), θ + arctan u)).1 = _
  rw [hr, min_self, ringPoint, hc, hn]
  field_simp

/-- One edge of the square, run clockwise from the direction `θ + π / 4` to `θ - π / 4`. -/
def stripEdge (θ : ℝ) : Path (stripCorner (θ + π / 4)) (stripCorner (θ - π / 4)) where
  toFun t := ⟨(π * √(1 + (1 - 2 * (t : ℝ)) ^ 2), θ + arctan (1 - 2 * t)),
    show (1 : ℝ) < π * √(1 + (1 - 2 * (t : ℝ)) ^ 2) by
      nlinarith [pi_gt_three,
        one_le_sqrt.2 (le_add_of_nonneg_right (a := (1 : ℝ)) (sq_nonneg (1 - 2 * (t : ℝ))))]⟩
  continuous_toFun := Continuous.subtype_mk ((by fun_prop : Continuous fun t : I =>
    π * √(1 + (1 - 2 * (t : ℝ)) ^ 2)).prodMk
      (continuous_const.add (continuous_arctan.comp (by fun_prop)))) _
  source' := Subtype.ext (by simp [stripCorner, one_add_one_eq_two])
  target' := Subtype.ext (by norm_num [stripCorner, arctan_neg, sub_eq_add_neg])

theorem trans_apply_congr {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}
    {a b c : X} {x y z : Y} {γ : Path x y} {δ : Path y z} {P : Path a b} {Q : Path b c}
    (hγ : ∀ t, γ t = f (P t)) (hδ : ∀ t, δ t = f (Q t)) (t : I) :
    γ.trans δ t = f (P.trans Q t) := by
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs
  exacts [hγ _, hδ _]

/-- The edge of the square from the corner, turned clockwise `m` times. -/
def stripTurn (m : ℤ) : Path (stripCorner (π / 4)) (stripCorner (π / 4 - m * (2 * π))) where
  toFun t := stripCorner (π / 4 - m * (2 * π) * t)
  continuous_toFun := Continuous.subtype_mk (by fun_prop) _
  source' := by simp
  target' := by simp

theorem ringCover_stripCorner (m : ℤ) :
    ringCover (stripCorner (π / 4 - m * (2 * π))) = torusCorner := by
  have h2 : √2 * √2 = 2 := mul_self_sqrt zero_le_two
  have hr : squareRadius (π / 4 - m * (2 * π)) = π * √2 := by
    rw [squareRadius, cos_sub_int_mul_two_pi, sin_sub_int_mul_two_pi, cos_pi_div_four,
      sin_pi_div_four, max_self, abs_of_pos (by positivity : (0 : ℝ) < √2 / 2)]
    field_simp
    linarith
  refine Subtype.ext ?_
  show (ringPoint (min (π * √2) (squareRadius (π / 4 - m * (2 * π))), π / 4 - m * (2 * π))).1 = _
  rw [hr, min_self, show π / 4 - (m : ℝ) * (2 * π) = π / 4 + ((-m : ℤ) : ℝ) * (2 * π) by
    push_cast; ring, ringPoint_add_int_mul]
  simp only [ringPoint, cos_pi_div_four, sin_pi_div_four, torusCorner]
  rw [show π * √2 * (√2 / 2) = π by linear_combination π / 2 * h2]

/-- The loop along the edge of the square from the corner, turned clockwise `m` times. -/
def turnLoop (m : ℤ) : Path torusCorner torusCorner :=
  ((stripTurn m).map ringCover.continuous).cast
    (by simpa using (ringCover_stripCorner 0).symm) (ringCover_stripCorner m).symm

/-- One clockwise turn is `b⁻¹`, `a⁻¹`, `b`, `a`, in this order. -/
theorem mk_turnLoop_one : Path.Homotopic.Quotient.mk (turnLoop 1) = Path.Homotopic.Quotient.mk
    (((handleB.symm.trans handleA.symm).trans handleB).trans handleA) := by
  have hI : ∀ t : I, |1 - 2 * (t : ℝ)| ≤ 1 := fun t =>
    abs_le.2 ⟨by linarith [t.2.2], by linarith [t.2.1]⟩
  have e₁ : stripCorner (0 - π / 4) = stripCorner (-π / 2 + π / 4) := by congr 1; ring
  have e₂ : stripCorner (-π / 2 - π / 4) = stripCorner (-π + π / 4) := by congr 1; ring
  have e₃ : stripCorner (-π - π / 4) = stripCorner (-(3 * π / 2) + π / 4) := by congr 1; ring
  have e₀ : stripCorner (π / 4) = stripCorner (0 + π / 4) := by simp
  have e₄ : stripCorner (π / 4 - (1 : ℤ) * (2 * π)) = stripCorner (-(3 * π / 2) - π / 4) := by
    congr 1; push_cast; ring
  refine mk_eq_of_strip _ _ (stripTurn 1)
    ((((stripEdge 0).trans ((stripEdge (-π / 2)).cast e₁ rfl)).trans
      ((stripEdge (-π)).cast e₂ rfl)).trans ((stripEdge (-(3 * π / 2))).cast e₃ rfl) |>.cast e₀ e₄)
    (fun t => rfl) fun t => ?_
  simp only [Path.cast_coe]
  refine trans_apply_congr (trans_apply_congr (trans_apply_congr ?_ ?_) ?_) ?_ t <;> intro s <;>
    refine Subtype.ext ?_
  · refine Eq.trans ?_ (ringCover_edge cos_zero sin_zero ?_ _).symm
    · show (Circle.exp π, Circle.exp (π + 2 * π * ((σ s : I) : ℝ))) = _
      rw [show π + 2 * π * ((σ s : I) : ℝ) = π * (0 + 1 * (1 - 2 * (s : ℝ))) + 2 * π by
        simp [unitInterval.coe_symm_eq]; ring, Circle.exp_add, Circle.exp_two_pi]
      simp
    · simpa using hI s
  · refine Eq.trans ?_ (ringCover_edge (C := 0) (S := -1) ?_ ?_ ?_ _).symm
    · show (Circle.exp (π + 2 * π * ((σ s : I) : ℝ)), Circle.exp π) = _
      rw [show π + 2 * π * ((σ s : I) : ℝ) = π * (0 - (-1) * (1 - 2 * (s : ℝ))) + 2 * π by
        simp [unitInterval.coe_symm_eq]; ring, Circle.exp_add, Circle.exp_two_pi,
        show π * (-1 + 0 * (1 - 2 * (s : ℝ))) = π - 2 * π by ring, Circle.exp_sub,
        Circle.exp_two_pi]
      simp
    · rw [neg_div, cos_neg, cos_pi_div_two]
    · rw [neg_div, sin_neg, sin_pi_div_two]
    · simpa using hI s
  · refine Eq.trans ?_ (ringCover_edge (C := -1) (S := 0) ?_ ?_ ?_ _).symm
    · show (Circle.exp π, Circle.exp (π + 2 * π * (s : ℝ))) = _
      rw [show π + 2 * π * (s : ℝ) = π * (0 + (-1) * (1 - 2 * (s : ℝ))) + 2 * π by ring,
        Circle.exp_add, Circle.exp_two_pi,
        show π * (-1 - 0 * (1 - 2 * (s : ℝ))) = π - 2 * π by ring, Circle.exp_sub,
        Circle.exp_two_pi]
      simp
    · simp
    · simp
    · simpa [abs_sub_comm] using hI s
  · refine Eq.trans ?_ (ringCover_edge (C := 0) (S := 1) ?_ ?_ ?_ _).symm
    · show (Circle.exp (π + 2 * π * (s : ℝ)), Circle.exp π) = _
      rw [show π + 2 * π * (s : ℝ) = π * (0 - 1 * (1 - 2 * (s : ℝ))) + 2 * π by ring,
        Circle.exp_add, Circle.exp_two_pi]
      simp
    · rw [show -(3 * π / 2) = π / 2 - 2 * π by ring, cos_sub_two_pi, cos_pi_div_two]
    · rw [show -(3 * π / 2) = π / 2 - 2 * π by ring, sin_sub_two_pi, sin_pi_div_two]
    · simpa [abs_sub_comm] using hI s

end Canon.CassonHeegaard

end
