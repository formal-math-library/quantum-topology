/-
The trefoil diagram with one or two crossings switched, and the second difference of the
coefficient of `X²` of the Conway polynomial.
-/
import Canon.Models.SwitchedTrefoil
import Canon.Models.ConwaySwitch
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Switching two crossings of the trefoil diagram

The diagram `Khovanov.PlaneDiagram.CableModelsLift.negTrefoil` of the trefoil has the picture
`t ↦ (2 + cos 6πt) (cos 4πt, sin 4πt)` and the height `sin 6πt`. Its three crossings lie over
the points `(-2, 0)`, `(1, -√3)` and `(1, √3)`. Here the same picture is given the heights
`A cos 2πt + B sin 2πt`: the diagram `sw A B`. For `(A, B) = (0, 1)`, `(1, -1)` and `(1, 1)` this
is the trefoil diagram with the crossing over `(-2, 0)` switched, with the crossing over
`(1, -√3)` switched, and with both switched.

## Main results

* `sw_switch`: which crossings of the trefoil diagram are switched in `sw A B`.
* `coeff_two_conway_second_difference`: the alternating sum of the coefficient of `X²` of
  `LieWeightConway.conway` over the four diagrams is `1`.
-/

noncomputable section

namespace Khovanov.PlaneDiagram.TrefoilSwitches

open Set Real CableModelsLift

/-- The height `A cos 2πt + B sin 2πt`. -/
def height (A B t : ℝ) : ℝ := A * cos (2 * π * t) + B * sin (2 * π * t)

theorem height_add_int (A B s : ℝ) (m : ℤ) : height A B (s + m) = height A B s := by
  unfold height
  rw [show 2 * π * (s + m) = 2 * π * s + (m : ℝ) * (2 * π) by ring, cos_add_int_mul_two_pi,
    sin_add_int_mul_two_pi]

/-- Half a period later the height is the opposite one. -/
theorem height_half (A B s : ℝ) (m : ℤ) : height A B (s + 1 / 2 + m) = -height A B s := by
  unfold height
  rw [SwitchedTrefoil.sin2_half, SwitchedTrefoil.cos2_half]
  ring

/-- Where the picture of the trefoil crosses itself, `cos 2πs` is `0` or has square `3 / 4`. -/
theorem cos_mul_eq_zero {s : ℝ} (h0 : cos (6 * π * s) = 0) :
    cos (2 * π * s) * (4 * cos (2 * π * s) ^ 2 - 3) = 0 := by
  rw [show 6 * π * s = 3 * (2 * π * s) by ring, cos_three_mul] at h0
  linear_combination h0

/-- Where the picture of the trefoil crosses itself, the height does not vanish. -/
theorem height_ne_zero {A B : ℝ} (hB : B ≠ 0) (hAB : 3 * A ^ 2 ≠ B ^ 2) {s : ℝ}
    (h0 : cos (6 * π * s) = 0) : height A B s ≠ 0 := by
  intro h
  unfold height at h
  have hsc := sin_sq_add_cos_sq (2 * π * s)
  rcases mul_eq_zero.1 (cos_mul_eq_zero h0) with hc | hc
  · rw [hc] at h hsc
    have hs : sin (2 * π * s) ≠ 0 := fun h' => by
      rw [h'] at hsc
      norm_num at hsc
    rcases mul_eq_zero.1 (show B * sin (2 * π * s) = 0 by linarith) with h' | h'
    · exact hB h'
    · exact hs h'
  · apply hAB
    have hu : cos (2 * π * s) ^ 2 = 3 / 4 := by linarith
    have hv : sin (2 * π * s) ^ 2 = 1 / 4 := by linarith
    have e : (A * cos (2 * π * s)) ^ 2 = (B * sin (2 * π * s)) ^ 2 := by
      rw [show A * cos (2 * π * s) = -(B * sin (2 * π * s)) by linarith]
      ring
    rw [mul_pow, mul_pow, hu, hv] at e
    linarith

/-- The point of the diagram `sw A B` at the parameter `t`: the point of the picture of the
trefoil, at the height `height A B t`. -/
def swFun (A B t : ℝ) : (ℝ × ℝ) × ℝ := ((torFun 1 t).1, height A B t)

theorem swFun_add_int (A B s : ℝ) (m : ℤ) : swFun A B (s + m) = swFun A B s := by
  rw [swFun, swFun, torFun_add_int, height_add_int]

theorem swFun_eq {A B : ℝ} (hB : B ≠ 0) (hAB : 3 * A ^ 2 ≠ B ^ 2) {s t : ℝ}
    (h : swFun A B s = swFun A B t) : ∃ m : ℤ, t = s + m := by
  have h1 : (swFun A B s).1 = (swFun A B t).1 := congrArg Prod.fst h
  rcases torFun_proj_eq (c := 1) h1 with hm | ⟨h0, m, rfl⟩
  · exact hm
  · have h2 : height A B s = height A B (s + 1 / 2 + m) := congrArg Prod.snd h
    rw [height_half] at h2
    exact absurd (by linarith) (height_ne_zero hB hAB h0)

/-- The picture `t ↦ (2 + cos 6πt) (cos 4πt, sin 4πt)` of the trefoil at the height
`A cos 2πt + B sin 2πt`, for `B ≠ 0` and `3 A² ≠ B²`. -/
def sw (A B : ℝ) (hB : B ≠ 0) (hAB : 3 * A ^ 2 ≠ B ^ 2) : PlaneDiagram where
  n := 1
  toFun _ := swFun A B
  smooth _ := by
    unfold swFun torFun height
    fun_prop
  periodic _ t := by simpa using swFun_add_int A B t 1
  eq _ _ s t h := ⟨Subsingleton.elim _ _, swFun_eq hB hAB h⟩
  deriv_ne_zero _ t := (torus 1 one_ne_zero).deriv_ne_zero (0 : Fin 1) t
  no_triple _ _ _ s t u h h' := by
    show swFun A B s = swFun A B t ∨ swFun A B s = swFun A B u ∨ swFun A B t = swFun A B u
    rcases torFun_proj_eq (c := 1) h with ⟨m, rfl⟩ | ⟨-, m, rfl⟩
    · exact Or.inl (swFun_add_int A B s m).symm
    rcases torFun_proj_eq (c := 1) h' with ⟨m', rfl⟩ | ⟨-, m', rfl⟩
    · exact Or.inr (Or.inl (swFun_add_int A B s m').symm)
    · exact Or.inr (Or.inr (by rw [swFun_add_int, swFun_add_int]))
  transverse _ _ s t h hne := by
    show (deriv (fun t => (torFun 1 t).1) s).1 * (deriv (fun t => (torFun 1 t).1) t).2 -
      (deriv (fun t => (torFun 1 t).1) s).2 * (deriv (fun t => (torFun 1 t).1) t).1 ≠ 0
    rcases torFun_proj_eq (c := 1) h with ⟨m, rfl⟩ | ⟨h0, m, rfl⟩
    · exact absurd (swFun_add_int A B s m).symm hne
    · rw [torFun_det h0]
      exact mul_ne_zero (by positivity) (CableModelsLift.sin_ne_zero_of_cos_eq_zero h0)
  finite := by
    have hpts : pts.Finite := ((Set.finite_singleton _).insert _).insert _
    refine hpts.subset ?_
    rintro p ⟨_, _, s, t, hs, ht, hne⟩
    rcases torFun_proj_eq (c := 1) (hs.trans ht.symm) with ⟨m, rfl⟩ | ⟨h0, -, -⟩
    · exact absurd (swFun_add_int A B s m).symm hne
    · rw [← hs]
      exact torFun_mem_pts (c := 1) h0

/-- The diagram `sw A B` is the trefoil diagram with the crossings in `X` switched, if for
`u = cos 2πp` and `v = sin 2πp` at a crossing, which lies over `(4 u² - 2, 4 u v)` and where the
height of the trefoil diagram is `v (4 u² - 1)`, the height `A u + B v` has the sign of
`v (4 u² - 1)` outside `X` and the opposite sign in `X`. -/
theorem sw_switch {A B : ℝ} (hB : B ≠ 0) (hAB : 3 * A ^ 2 ≠ B ^ 2) (X : Set (ℝ × ℝ))
    (hX : ∀ u v : ℝ, u ^ 2 + v ^ 2 = 1 → u * (4 * u ^ 2 - 3) = 0 →
      (0 < A * u + B * v ↔ (0 < v * (4 * u ^ 2 - 1) ↔ (4 * u ^ 2 - 2, 4 * u * v) ∉ X))) :
    ∃ h : negTrefoil.n = (sw A B hB hAB).n,
      (∀ i t, ((sw A B hB hAB).toFun (Fin.cast h i) t).1 = (negTrefoil.toFun i t).1) ∧
      ∀ i p j q, (negTrefoil.toFun i p).1 = (negTrefoil.toFun j q).1 →
        negTrefoil.toFun i p ≠ negTrefoil.toFun j q →
        (((sw A B hB hAB).toFun (Fin.cast h j) q).2 <
            ((sw A B hB hAB).toFun (Fin.cast h i) p).2 ↔
          ((negTrefoil.toFun j q).2 < (negTrefoil.toFun i p).2 ↔
            (negTrefoil.toFun i p).1 ∉ X)) := by
  refine ⟨rfl, fun _ _ => rfl, fun i p j q hx hne => ?_⟩
  rcases torFun_proj_eq (c := 1) hx with ⟨m, rfl⟩ | ⟨h0, m, rfl⟩
  · exact absurd (torFun_add_int 1 p m).symm hne
  show height A B (p + 1 / 2 + m) < height A B p ↔
    (1 * sin (6 * π * (p + 1 / 2 + m)) < 1 * sin (6 * π * p) ↔ (torFun 1 p).1 ∉ X)
  have hsc := sin_sq_add_cos_sq (2 * π * p)
  have hpt : (torFun 1 p).1 =
      (4 * cos (2 * π * p) ^ 2 - 2, 4 * cos (2 * π * p) * sin (2 * π * p)) := by
    show ((2 + cos (6 * π * p)) * cos (4 * π * p), (2 + cos (6 * π * p)) * sin (4 * π * p)) = _
    rw [h0, show 4 * π * p = 2 * (2 * π * p) by ring, cos_two_mul, sin_two_mul]
    ext <;> simp only <;> ring
  have hsin : sin (6 * π * p) = sin (2 * π * p) * (4 * cos (2 * π * p) ^ 2 - 1) := by
    rw [show 6 * π * p = 3 * (2 * π * p) by ring, sin_three_mul]
    linear_combination (-4 * sin (2 * π * p)) * hsc
  rw [height_half, sin6_half, hpt, hsin, one_mul, one_mul, neg_lt_self_iff, neg_lt_self_iff]
  exact hX _ _ (by linarith) (cos_mul_eq_zero h0)

/-! ### The three switched diagrams -/

theorem pt_eq_a_iff {u v : ℝ} : ((4 * u ^ 2 - 2, 4 * u * v) : ℝ × ℝ) = (-2, 0) ↔ u = 0 := by
  rw [Prod.mk.injEq]
  constructor
  · rintro ⟨h, -⟩
    exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith : u ^ 2 = 0)
  · rintro rfl
    constructor <;> ring

theorem pt_eq_b_iff {u v : ℝ} (h1 : u ^ 2 + v ^ 2 = 1) :
    ((4 * u ^ 2 - 2, 4 * u * v) : ℝ × ℝ) = (1, -√3) ↔ 4 * u ^ 2 = 3 ∧ u * v < 0 := by
  have h3 : (0 : ℝ) < √3 := Real.sqrt_pos.2 (by norm_num)
  rw [Prod.mk.injEq]
  constructor
  · rintro ⟨h, h'⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h, h'⟩
    refine ⟨by linarith, ?_⟩
    have hv : v ^ 2 = 1 / 4 := by linarith
    have hsq : (-(4 * u * v)) ^ 2 = 3 := by
      rw [show (-(4 * u * v)) ^ 2 = 4 * (4 * u ^ 2) * v ^ 2 by ring, h, hv]
      norm_num
    have : -(4 * u * v) = √3 := by rw [← hsq, Real.sqrt_sq (by linarith)]
    linarith

/-- The signs at the crossing with `cos 2πp = 0`. -/
theorem signs_zero {v : ℝ} (hv : v ^ 2 = 1) :
    (0 < v * (4 * (0 : ℝ) ^ 2 - 1) ↔ ¬ 0 < v) ∧ (0 < -v ↔ ¬ 0 < v) := by
  have hv0 : v ≠ 0 := fun h => by
    rw [h] at hv
    norm_num at hv
  rcases lt_or_gt_of_ne hv0 with h | h
  · exact ⟨⟨fun _ => not_lt.2 h.le, fun _ => by linarith⟩,
      ⟨fun _ => not_lt.2 h.le, fun _ => by linarith⟩⟩
  · exact ⟨⟨fun h' => by linarith, fun h' => absurd h h'⟩,
      ⟨fun h' => by linarith, fun h' => absurd h h'⟩⟩

/-- The signs at the two crossings with `4 cos² 2πp = 3`. -/
theorem signs_three {u v : ℝ} (hu : 4 * u ^ 2 = 3) (hv : v ^ 2 = 1 / 4) :
    (0 < v * (4 * u ^ 2 - 1) ↔ 0 < v) ∧ (0 < u - v ↔ 0 < u) ∧ (0 < u + v ↔ 0 < u) ∧
      (u * v < 0 ↔ ¬ (0 < u ↔ 0 < v)) := by
  have hu0 : u ≠ 0 := fun h => by
    rw [h] at hu
    norm_num at hu
  have hv0 : v ≠ 0 := fun h => by
    rw [h] at hv
    norm_num at hv
  refine ⟨by rw [hu]; constructor <;> intro h <;> linarith,
    ⟨fun h => by nlinarith, fun h => by nlinarith⟩,
    ⟨fun h => by nlinarith, fun h => by nlinarith⟩, ?_⟩
  rcases lt_or_gt_of_ne hu0 with hu' | hu' <;> rcases lt_or_gt_of_ne hv0 with hv' | hv'
  · have a1 : ¬ 0 < u := not_lt.2 hu'.le
    have a2 : ¬ 0 < v := not_lt.2 hv'.le
    have a3 : ¬ u * v < 0 := not_lt.2 (mul_pos_of_neg_of_neg hu' hv').le
    tauto
  · have a1 : ¬ 0 < u := not_lt.2 hu'.le
    have a3 : u * v < 0 := mul_neg_of_neg_of_pos hu' hv'
    tauto
  · have a2 : ¬ 0 < v := not_lt.2 hv'.le
    have a3 : u * v < 0 := mul_neg_of_pos_of_neg hu' hv'
    tauto
  · have a3 : ¬ u * v < 0 := not_lt.2 (mul_pos hu' hv').le
    tauto

/-- The trefoil diagram with the crossing over `(-2, 0)` switched. -/
def swA : PlaneDiagram := sw 0 1 one_ne_zero (by norm_num)

/-- The trefoil diagram with the crossing over `(1, -√3)` switched. -/
def swB : PlaneDiagram := sw 1 (-1) (by norm_num) (by norm_num)

/-- The trefoil diagram with the crossings over `(-2, 0)` and `(1, -√3)` switched. -/
def swAB : PlaneDiagram := sw 1 1 one_ne_zero (by norm_num)

/-- The diagram `swA` has the picture of the trefoil diagram, with the order of the heights
reversed exactly at the crossing over `(-2, 0)`. -/
theorem switch_a : ∃ h : negTrefoil.n = swA.n,
    (∀ i t, (swA.toFun (Fin.cast h i) t).1 = (negTrefoil.toFun i t).1) ∧
    ∀ i p j q, (negTrefoil.toFun i p).1 = (negTrefoil.toFun j q).1 →
      negTrefoil.toFun i p ≠ negTrefoil.toFun j q →
      ((swA.toFun (Fin.cast h j) q).2 < (swA.toFun (Fin.cast h i) p).2 ↔
        ((negTrefoil.toFun j q).2 < (negTrefoil.toFun i p).2 ↔
          (negTrefoil.toFun i p).1 ∉ ({((-2 : ℝ), (0 : ℝ))} : Set (ℝ × ℝ)))) := by
  refine sw_switch _ _ _ fun u v h1 h2 => ?_
  rw [zero_mul, zero_add, one_mul, Set.mem_singleton_iff, pt_eq_a_iff]
  rcases mul_eq_zero.1 h2 with rfl | hc
  · obtain ⟨e1, -⟩ := signs_zero (v := v) (by linarith)
    rw [e1]
    have : (0 : ℝ) = 0 := rfl
    tauto
  · have hu : 4 * u ^ 2 = 3 := by linarith
    have hu0 : u ≠ 0 := fun h => by
      rw [h] at hu
      norm_num at hu
    obtain ⟨e1, -⟩ := signs_three hu (v := v) (by linarith)
    rw [e1]
    tauto

/-- The diagram `swB` has the picture of the trefoil diagram, with the order of the heights
reversed exactly at the crossing over `(1, -√3)`. -/
theorem switch_b : ∃ h : negTrefoil.n = swB.n,
    (∀ i t, (swB.toFun (Fin.cast h i) t).1 = (negTrefoil.toFun i t).1) ∧
    ∀ i p j q, (negTrefoil.toFun i p).1 = (negTrefoil.toFun j q).1 →
      negTrefoil.toFun i p ≠ negTrefoil.toFun j q →
      ((swB.toFun (Fin.cast h j) q).2 < (swB.toFun (Fin.cast h i) p).2 ↔
        ((negTrefoil.toFun j q).2 < (negTrefoil.toFun i p).2 ↔
          (negTrefoil.toFun i p).1 ∉ ({((1 : ℝ), -√3)} : Set (ℝ × ℝ)))) := by
  refine sw_switch _ _ _ fun u v h1 h2 => ?_
  rw [one_mul, neg_one_mul, Set.mem_singleton_iff, pt_eq_b_iff h1]
  rcases mul_eq_zero.1 h2 with rfl | hc
  · obtain ⟨e1, e2⟩ := signs_zero (v := v) (by linarith)
    rw [zero_add, e1, e2]
    have : ¬ (4 * (0 : ℝ) ^ 2 = 3) := by norm_num
    tauto
  · have hu : 4 * u ^ 2 = 3 := by linarith
    obtain ⟨e1, e2, -, e4⟩ := signs_three hu (v := v) (by linarith)
    rw [← sub_eq_add_neg, e1, e2, e4]
    tauto

/-- The diagram `swAB` has the picture of the trefoil diagram, with the order of the heights
reversed exactly at the crossings over `(-2, 0)` and `(1, -√3)`. -/
theorem switch_ab : ∃ h : negTrefoil.n = swAB.n,
    (∀ i t, (swAB.toFun (Fin.cast h i) t).1 = (negTrefoil.toFun i t).1) ∧
    ∀ i p j q, (negTrefoil.toFun i p).1 = (negTrefoil.toFun j q).1 →
      negTrefoil.toFun i p ≠ negTrefoil.toFun j q →
      ((swAB.toFun (Fin.cast h j) q).2 < (swAB.toFun (Fin.cast h i) p).2 ↔
        ((negTrefoil.toFun j q).2 < (negTrefoil.toFun i p).2 ↔
          (negTrefoil.toFun i p).1 ∉
            ({((-2 : ℝ), (0 : ℝ)), ((1 : ℝ), -√3)} : Set (ℝ × ℝ)))) := by
  refine sw_switch _ _ _ fun u v h1 h2 => ?_
  rw [one_mul, one_mul, Set.mem_insert_iff, Set.mem_singleton_iff, pt_eq_a_iff, pt_eq_b_iff h1]
  rcases mul_eq_zero.1 h2 with rfl | hc
  · obtain ⟨e1, -⟩ := signs_zero (v := v) (by linarith)
    rw [zero_add, e1]
    have : (0 : ℝ) = 0 := rfl
    tauto
  · have hu : 4 * u ^ 2 = 3 := by linarith
    have hu0 : u ≠ 0 := fun h => by
      rw [h] at hu
      norm_num at hu
    obtain ⟨e1, -, e3, e4⟩ := signs_three hu (v := v) (by linarith)
    rw [e1, e3, e4]
    tauto

/-! ### The passes of the trefoil diagram -/

theorem cos_six_quarter : cos (6 * π * (1 / 4)) = 0 := by
  rw [show 6 * π * (1 / 4) = π / 2 + π by ring, cos_add_pi, cos_pi_div_two, neg_zero]

theorem pt_quarter : (torFun 1 (1 / 4)).1 = (-2, 0) := by
  simp only [torFun, cos_six_quarter, show 4 * π * (1 / 4) = π by ring, cos_pi, sin_pi]
  ext <;> norm_num

theorem pt_five_twelfths : (torFun 1 (5 / 12)).1 = (1, -√3) := by
  simp only [torFun, show 6 * π * (5 / 12) = π / 2 + 2 * π by ring,
    show 4 * π * (5 / 12) = 2 * π - π / 3 by ring, cos_two_pi_sub, sin_two_pi_sub,
    cos_pi_div_three, sin_pi_div_three, cos_add_two_pi, cos_pi_div_two]
  ext <;> ring

theorem pt_seven_twelfths : (torFun 1 (7 / 12)).1 = (1, √3) := by
  simp only [torFun, show 6 * π * (7 / 12) = π / 2 + π + 2 * π by ring,
    show 4 * π * (7 / 12) = π / 3 + 2 * π by ring, cos_add_two_pi, sin_add_two_pi, cos_add_pi,
    cos_pi_div_two, cos_pi_div_three, sin_pi_div_three]
  ext <;> ring

theorem pt_three_quarters : (torFun 1 (3 / 4)).1 = (-2, 0) := by
  simp only [torFun, show 6 * π * (3 / 4) = π / 2 + 2 * π + 2 * π by ring,
    show 4 * π * (3 / 4) = π + 2 * π by ring, cos_add_two_pi, sin_add_two_pi, cos_pi_div_two,
    cos_pi, sin_pi]
  ext <;> norm_num

/-- The picture of the trefoil passes through a crossing only where `cos 6πv = 0`. -/
theorem cos_six_eq_zero_of_mem {v : ℝ} (h : (torFun 1 v).1 ∈ negTrefoil.crossings) :
    cos (6 * π * v) = 0 := by
  obtain ⟨i, j, s, t, hs, ht, hne⟩ := h
  have hs' : (torFun 1 v).1 = (torFun 1 s).1 := hs.symm
  have ht' : (torFun 1 v).1 = (torFun 1 t).1 := ht.symm
  rcases torFun_proj_eq hs' with ⟨m, rfl⟩ | ⟨h0, -⟩
  · rcases torFun_proj_eq ht' with ⟨m', rfl⟩ | ⟨h0, -⟩
    · exact absurd ((torFun_add_int 1 v m).trans (torFun_add_int 1 v m').symm) hne
    · exact h0
  · exact h0

/-- Between two consecutive odd multiples of `1 / 12` the picture of the trefoil passes through
no crossing. -/
theorem not_mem_of_lt {v : ℝ} (n : ℤ) (h1 : (2 * (n : ℝ) + 1) / 12 < v)
    (h2 : v < (2 * (n : ℝ) + 3) / 12) : (torFun 1 v).1 ∉ negTrefoil.crossings := by
  intro h
  obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.1 (cos_six_eq_zero_of_mem h)
  have h6 : 6 * v = (2 * (k : ℝ) + 1) / 2 :=
    mul_left_cancel₀ pi_ne_zero (by linear_combination hk)
  have a1 : (2 * (n : ℝ) + 1) < 2 * k + 1 := by linarith
  have a2 : (2 * (k : ℝ) + 1) < 2 * n + 3 := by linarith
  have b1 : 2 * n + 1 < 2 * k + 1 := by exact_mod_cast a1
  have b2 : 2 * k + 1 < 2 * n + 3 := by exact_mod_cast a2
  omega

open LieWeightConway in
/-- **The second difference of the coefficient of `X²` of the Conway polynomial on the trefoil
diagram.** Over the trefoil diagram and the diagrams got from it by switching the crossing over
`(-2, 0)`, the crossing over `(1, -√3)`, and both, the alternating sum of the coefficient of `X²`
of `conway` is `1`. -/
theorem coeff_two_conway_second_difference :
    (conway negTrefoil - conway swA - conway swB + conway swAB).coeff 2 = 1 := by
  have hcr : negTrefoil.crossings = pts := torus_crossings one_ne_zero
  have ha : ((-2 : ℝ), (0 : ℝ)) ∈ negTrefoil.crossings := by
    rw [hcr]
    exact Or.inr (Or.inl rfl)
  have hb : ((1 : ℝ), -√3) ∈ negTrefoil.crossings := by
    rw [hcr]
    exact Or.inr (Or.inr rfl)
  have hc : (torFun 1 (7 / 12)).1 ∈ negTrefoil.crossings := by
    rw [hcr, pt_seven_twelfths]
    exact Or.inl rfl
  have h3 : (0 : ℝ) < √3 := Real.sqrt_pos.2 (by norm_num)
  have key := coeff_two_conway_sub_sub_add_of_lt (D := negTrefoil) (Da := swA) (Db := swB)
    (Dab := swAB) rfl (i := (0 : Fin 1)) (t₁ := 1 / 4) (t₂ := 5 / 12) (t₃ := 7 / 12)
    (t₄ := 3 / 4) (a := ⟨_, ha⟩) (b := ⟨_, hb⟩) pt_quarter pt_five_twelfths hc pt_three_quarters
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun e => by
      have := congrArg (fun x : negTrefoil.crossings => (x : ℝ × ℝ).1) e
      norm_num at this)
    (fun e => by
      have := congrArg Prod.fst (pt_seven_twelfths.symm.trans e)
      norm_num at this)
    (fun e => by
      have := congrArg Prod.snd (pt_seven_twelfths.symm.trans e)
      simp only at this
      linarith)
    (fun v hv => ⟨fun h => not_mem_of_lt 1 (by norm_num; linarith [h.1])
        (by norm_num; linarith [h.2]) hv,
      fun h => not_mem_of_lt 2 (by norm_num; linarith [h.1]) (by norm_num; linarith [h.2]) hv,
      fun h => not_mem_of_lt 3 (by norm_num; linarith [h.1]) (by norm_num; linarith [h.2]) hv⟩)
    switch_a switch_b switch_ab
  rw [key, ε_coe, ε_coe, (hasSign_iff_sgn _ (-1)).1 (negTrefoil_hasSign ha),
    (hasSign_iff_sgn _ (-1)).1 (negTrefoil_hasSign hb)]
  rfl

end Khovanov.PlaneDiagram.TrefoilSwitches
