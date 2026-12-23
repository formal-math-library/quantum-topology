import Canon.Lemmas.Skein.PerforatedDisc
import Canon.Skein.MultiCurve.DehnThurston
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# A closed surface of genus two with a parametrized pants decomposition

The surface is the double of the planar pair of pants `|x| ≤ 9/2`, `|x ± 2| ≥ 3/4`, realised in
`ℂ × ℝ` as the set of `(x, s)` with `|s|` the distance `depth x` from `x` to the nearest of the
three seam circles `|x| = 9/2`, `|x ± 2| = 3/4`: the sheet `s ≥ 0` and the sheet `s ≤ 0` are two
copies of the planar pants, glued along the seams `s = 0`.

Each sheet contains a copy of the model pair of pants `|x| ≤ 4`, `|x ± 2| ≥ 1` (the lower one
through the reflection `x ↦ -conj x` in the imaginary axis), and the three collars are the
annuli `4 ≤ |x| ≤ 9/2` and `3/4 ≤ |x ± 2| ≤ 1` of the two sheets, glued along the seams. This
gives `DehnThurston.GenusTwo.genusTwo`, a `ParametrizedPantsDecomposition` of a compact surface
without boundary with `3 = 3 · 2 - 3` pants curves and `2 = 2 · 2 - 2` pairs of pants.
-/

noncomputable section

open Set Topology Complex ComplexConjugate
open scoped Manifold

namespace DehnThurston.GenusTwo

/-! ### The three collars in the plane -/

/-- A point at distance `‖x - a‖` from `a` is at distance at least `‖a - b‖ - ‖x - a‖` from `b`. -/
theorem far (x a b : ℂ) : ‖a - b‖ - ‖x - a‖ ≤ ‖x - b‖ := by
  have := norm_sub_le (x - b) (x - a)
  rw [show x - b - (x - a) = a - b by ring] at this
  linarith

/-- The triangle inequality through `a`. -/
theorem near (x a b : ℂ) : ‖x - b‖ ≤ ‖x - a‖ + ‖a - b‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _

/-- The distances between the centres `0`, `-2`, `2` of the three seam circles. -/
theorem norm_sub_numeral :
    ‖(0 : ℂ) - -2‖ = 2 ∧ ‖(0 : ℂ) - 2‖ = 2 ∧ ‖(-2 : ℂ) - 0‖ = 2 ∧ ‖(-2 : ℂ) - 2‖ = 4 ∧
      ‖(2 : ℂ) - 0‖ = 2 ∧ ‖(2 : ℂ) - -2‖ = 4 := by
  norm_num

/-- The three collars of the planar pants: `collarMap k (z, h)` is the point of angle `z` on the
circle of radius `(9 - h) / 2` about `0` (`k = 0`) or of radius `(3 + h) / 4` about `∓2`
(`k = 1, 2`). The height `h = 1` is the boundary circle of the model pants, `h = 0` the seam. -/
def collarMap : Fin 3 → Circle × ℝ → ℂ :=
  ![fun p ↦ ((9 - p.2) / 2 : ℝ) * I * (p.1 : ℂ),
    fun p ↦ -2 + ((3 + p.2) / 4 : ℝ) * conj (p.1 : ℂ),
    fun p ↦ 2 - ((3 + p.2) / 4 : ℝ) * conj (p.1 : ℂ)]

/-- The outer boundary circle of the model pants is the end `h = 1` of the collar `0`. -/
theorem pinned_zero (θ : ℝ) :
    _root_.DehnThurston.pantsCircle 0 4 θ = collarMap 0 (Circle.exp θ, 1) := by
  rw [show collarMap 0 (Circle.exp θ, 1) = ((9 - 1) / 2 : ℝ) * I * cexp (θ * I) from rfl]
  simp only [_root_.DehnThurston.pantsCircle, Matrix.cons_val_zero]
  rw [ofReal_add, add_mul, Complex.exp_add, exp_mul_I ((Real.pi / 2 : ℝ) : ℂ), ← ofReal_cos,
    ← ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
  push_cast
  ring

/-- The left boundary circle of the model pants is the end `h = 1` of the collar `1`, run
backwards. -/
theorem pinned_one (θ : ℝ) :
    _root_.DehnThurston.pantsCircle 1 1 θ = collarMap 1 (Circle.exp (-θ), 1) := by
  rw [show collarMap 1 (Circle.exp (-θ), 1) =
    -2 + ((3 + 1) / 4 : ℝ) * conj (cexp ((-θ : ℝ) * I)) from rfl]
  rw [← Complex.exp_conj]
  simp only [_root_.DehnThurston.pantsCircle, map_mul, conj_ofReal, conj_I]
  simp
  ring_nf

/-- The right boundary circle of the model pants is the end `h = 1` of the collar `2`, run
backwards. -/
theorem pinned_two (θ : ℝ) :
    _root_.DehnThurston.pantsCircle 2 1 θ = collarMap 2 (Circle.exp (-θ), 1) := by
  rw [show collarMap 2 (Circle.exp (-θ), 1) =
    2 - ((3 + 1) / 4 : ℝ) * conj (cexp ((-θ : ℝ) * I)) from rfl]
  rw [← Complex.exp_conj]
  simp only [_root_.DehnThurston.pantsCircle, map_mul, conj_ofReal, conj_I]
  simp [add_mul, Complex.exp_add, exp_pi_mul_I]
  ring_nf

/-- The three boundary circles of the model pants, in the form of the gluing law of a
parametrized pants decomposition for a leg on the side `S¹ × {1}`. -/
theorem collarMap_pinned (k : Fin 3) (θ : ℝ) :
    _root_.DehnThurston.pantsCircle k (![4, 1, 1] k) θ =
      collarMap k (Circle.exp (if (k = 0 ↔ true = true) then θ else -θ),
        if true then 1 else -1) := by
  fin_cases k
  · simpa using pinned_zero θ
  · simpa using pinned_one θ
  · simpa using pinned_two θ

/-- For `h ≤ 1` the point `collarMap 0 (z, h)` is at distance `(9 - h) / 2` from `0`. -/
theorem norm_collarMap_zero (z : Circle) (h : ℝ) (hh : h ≤ 1) :
    ‖collarMap 0 (z, h) - 0‖ = (9 - h) / 2 := by
  rw [sub_zero, show collarMap 0 (z, h) = ((9 - h) / 2 : ℝ) * I * (z : ℂ) from rfl, norm_mul,
    norm_mul, norm_real, norm_I, Circle.norm_coe, Real.norm_of_nonneg (by linarith)]
  ring

/-- For `-1 ≤ h` the point `collarMap 1 (z, h)` is at distance `(3 + h) / 4` from `-2`. -/
theorem norm_collarMap_one (z : Circle) (h : ℝ) (hh : -1 ≤ h) :
    ‖collarMap 1 (z, h) - -2‖ = (3 + h) / 4 := by
  rw [show collarMap 1 (z, h) - -2 = ((3 + h) / 4 : ℝ) * conj (z : ℂ) by
    rw [show collarMap 1 (z, h) = -2 + ((3 + h) / 4 : ℝ) * conj (z : ℂ) from rfl]
    ring, norm_mul, norm_real, RCLike.norm_conj, Circle.norm_coe,
    Real.norm_of_nonneg (by linarith)]
  ring

/-- For `-1 ≤ h` the point `collarMap 2 (z, h)` is at distance `(3 + h) / 4` from `2`. -/
theorem norm_collarMap_two (z : Circle) (h : ℝ) (hh : -1 ≤ h) :
    ‖collarMap 2 (z, h) - 2‖ = (3 + h) / 4 := by
  rw [show collarMap 2 (z, h) - 2 = -(((3 + h) / 4 : ℝ) * conj (z : ℂ)) by
    rw [show collarMap 2 (z, h) = 2 - ((3 + h) / 4 : ℝ) * conj (z : ℂ) from rfl]
    ring, norm_neg, norm_mul, norm_real, RCLike.norm_conj, Circle.norm_coe,
    Real.norm_of_nonneg (by linarith)]
  ring

/-- The model pants in terms of the distances to `0`, `-2` and `2`. -/
theorem mem_pants_iff (x : ℂ) : x ∈ _root_.DehnThurston.pants ↔
    ‖x - 0‖ ≤ 4 ∧ 1 ≤ ‖x - -2‖ ∧ 1 ≤ ‖x - 2‖ := by
  simp only [_root_.DehnThurston.pants, mem_sdiff, Metric.mem_closedBall, mem_union,
    Metric.mem_ball, dist_eq_norm, not_or, not_lt]

/-- The distances from a point of the `k`-th collar to the three centres. -/
theorem collarMap_norms (k : Fin 3) (z : Circle) (h : ℝ) (hh : h ∈ Icc (-1 : ℝ) 1) :
    let x := collarMap k (z, h)
    (k = 0 → ‖x - 0‖ = (9 - h) / 2 ∧ 2 ≤ ‖x - -2‖ ∧ 2 ≤ ‖x - 2‖) ∧
    (k = 1 → ‖x - -2‖ = (3 + h) / 4 ∧ ‖x - 0‖ ≤ 3 ∧ 3 ≤ ‖x - 2‖) ∧
    (k = 2 → ‖x - 2‖ = (3 + h) / 4 ∧ ‖x - 0‖ ≤ 3 ∧ 3 ≤ ‖x - -2‖) := by
  intro x
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := norm_sub_numeral
  refine ⟨fun hk ↦ ?_, fun hk ↦ ?_, fun hk ↦ ?_⟩ <;> subst hk
  · have hn := norm_collarMap_zero z h hh.2
    have a := near x (-2) 0
    have b := near x 2 0
    rw [c3] at a; rw [c5] at b
    exact ⟨hn, by linarith [hh.2], by linarith [hh.2]⟩
  · have hn := norm_collarMap_one z h hh.1
    have a := near x (-2) 0
    have b := far x (-2) 2
    rw [c3] at a; rw [c4] at b
    exact ⟨hn, by linarith [hh.2], by linarith [hh.2]⟩
  · have hn := norm_collarMap_two z h hh.1
    have a := near x 2 0
    have b := far x 2 (-2)
    rw [c5] at a; rw [c6] at b
    exact ⟨hn, by linarith [hh.2], by linarith [hh.2]⟩

/-- A collar meets the model pants in its end `h = 1` only. -/
theorem collarMap_mem_pants_iff (k : Fin 3) (z : Circle) (h : ℝ) (hh : h ∈ Icc (-1 : ℝ) 1) :
    collarMap k (z, h) ∈ _root_.DehnThurston.pants ↔ h = 1 := by
  rw [mem_pants_iff]
  obtain ⟨n0, n1, n2⟩ := collarMap_norms k z h hh
  have := hh.1; have := hh.2
  fin_cases k
  · obtain ⟨a, b, c⟩ := n0 rfl
    simp only [Fin.zero_eta] at a b c ⊢
    constructor
    · rintro ⟨e, -, -⟩; linarith
    · rintro rfl; exact ⟨by linarith, by linarith, by linarith⟩
  · obtain ⟨a, b, c⟩ := n1 rfl
    simp only [Fin.mk_one] at a b c ⊢
    constructor
    · rintro ⟨-, e, -⟩; linarith
    · rintro rfl; exact ⟨by linarith, by linarith, by linarith⟩
  · obtain ⟨a, b, c⟩ := n2 rfl
    constructor
    · rintro ⟨-, -, e⟩; linarith
    · rintro rfl; exact ⟨by linarith, by linarith, by linarith⟩

/-- Each of the three collar maps is continuous. -/
theorem continuous_collarMap (k : Fin 3) : Continuous (collarMap k) := by
  have hc : Continuous fun p : Circle × ℝ ↦ (p.1 : ℂ) := continuous_subtype_val.comp continuous_fst
  have hs : Continuous fun p : Circle × ℝ ↦ p.2 := continuous_snd
  fin_cases k
  · show Continuous fun p : Circle × ℝ ↦ ((9 - p.2) / 2 : ℝ) * I * (p.1 : ℂ)
    fun_prop
  · show Continuous fun p : Circle × ℝ ↦ -2 + ((3 + p.2) / 4 : ℝ) * conj (p.1 : ℂ)
    have := Complex.continuous_conj
    fun_prop
  · show Continuous fun p : Circle × ℝ ↦ 2 - ((3 + p.2) / 4 : ℝ) * conj (p.1 : ℂ)
    have := Complex.continuous_conj
    fun_prop

/-- Each collar map is injective on `S¹ × [-1, 1]`. -/
theorem injOn_collarMap (k : Fin 3) :
    InjOn (collarMap k) (univ ×ˢ Icc (-1 : ℝ) 1) := by
  rintro ⟨z, h⟩ ⟨-, hh⟩ ⟨z', h'⟩ ⟨-, hh'⟩ e
  obtain ⟨n0, n1, n2⟩ := collarMap_norms k z h hh
  obtain ⟨n0', n1', n2'⟩ := collarMap_norms k z' h' hh'
  change collarMap k (z, h) = collarMap k (z', h') at e
  fin_cases k
  · have a := (n0 rfl).1; have a' := (n0' rfl).1
    rw [e] at a
    have hh2 : h = h' := by simp only [Fin.zero_eta] at a a'; linarith
    subst hh2
    refine Prod.ext (Circle.ext ?_) rfl
    have e' : ((9 - h) / 2 : ℝ) * I * (z : ℂ) = ((9 - h) / 2 : ℝ) * I * (z' : ℂ) := e
    refine mul_left_cancel₀ (mul_ne_zero ?_ I_ne_zero) e'
    exact ofReal_ne_zero.2 (by linarith [hh.2])
  · have a := (n1 rfl).1; have a' := (n1' rfl).1
    rw [e] at a
    have hh2 : h = h' := by simp only [Fin.mk_one] at a a'; linarith
    subst hh2
    refine Prod.ext (Circle.ext ?_) rfl
    have e' : -2 + ((3 + h) / 4 : ℝ) * conj (z : ℂ) = -2 + ((3 + h) / 4 : ℝ) * conj (z' : ℂ) := e
    have := mul_left_cancel₀ (ofReal_ne_zero.2 (by linarith [hh.1])) (add_left_cancel e')
    exact (starRingEnd ℂ).injective this
  · have a := (n2 rfl).1; have a' := (n2' rfl).1
    rw [e] at a
    have hh2 : h = h' := by linarith
    subst hh2
    refine Prod.ext (Circle.ext ?_) rfl
    have e' : 2 - ((3 + h) / 4 : ℝ) * conj (z : ℂ) = 2 - ((3 + h) / 4 : ℝ) * conj (z' : ℂ) := e
    have := mul_left_cancel₀ (ofReal_ne_zero.2 (by linarith [hh.1])) (sub_right_injective e')
    exact (starRingEnd ℂ).injective this

/-- The direction of a non-zero complex number, as a point of the circle. -/
def dirCircle (v : ℂ) (hv : v ≠ 0) : Circle where
  val := v / (‖v‖ : ℂ)
  property := mem_sphere_zero_iff_norm.2 <| by
    rw [norm_div, norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hv)]

/-- The direction of a non-zero complex number `v` is `v / ‖v‖`. -/
theorem coe_dirCircle (v : ℂ) (hv : v ≠ 0) : (dirCircle v hv : ℂ) = v / (‖v‖ : ℂ) := rfl

/-- The collar `0` fills the annulus `4 ≤ |x| ≤ 5`. -/
theorem collarMap_zero_surj (x : ℂ) (h1 : 4 ≤ ‖x - 0‖) (h2 : ‖x - 0‖ ≤ 5) :
    ∃ p ∈ univ ×ˢ Icc (-1 : ℝ) 1, collarMap 0 p = x := by
  rw [sub_zero] at h1 h2
  have hx : x ≠ 0 := by
    rintro rfl; rw [norm_zero] at h1; linarith
  have hv : x / I ≠ 0 := div_ne_zero hx I_ne_zero
  refine ⟨(dirCircle (x / I) hv, 9 - 2 * ‖x‖), ⟨trivial, by linarith, by linarith⟩, ?_⟩
  show ((9 - (9 - 2 * ‖x‖)) / 2 : ℝ) * I * (dirCircle (x / I) hv : ℂ) = x
  have hn : (‖x‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 hx)
  rw [coe_dirCircle, norm_div, norm_I, div_one,
    show ((9 - (9 - 2 * ‖x‖)) / 2 : ℝ) = ‖x‖ by ring]
  field_simp

/-- The collar `1` fills the annulus `1/2 ≤ |x + 2| ≤ 1`. -/
theorem collarMap_one_surj (x : ℂ) (h1 : 1 / 2 ≤ ‖x - -2‖) (h2 : ‖x - -2‖ ≤ 1) :
    ∃ p ∈ univ ×ˢ Icc (-1 : ℝ) 1, collarMap 1 p = x := by
  have hx : x - -2 ≠ 0 := by
    intro h; rw [h, norm_zero] at h1; linarith
  have hv : conj (x - -2) ≠ 0 := (map_ne_zero _).2 hx
  refine ⟨(dirCircle _ hv, 4 * ‖x - -2‖ - 3), ⟨trivial, by linarith, by linarith⟩, ?_⟩
  show -2 + ((3 + (4 * ‖x - -2‖ - 3)) / 4 : ℝ) * conj (dirCircle _ hv : ℂ) = x
  have hn : (‖x - -2‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 hx)
  rw [coe_dirCircle, map_div₀, conj_conj, RCLike.norm_conj, conj_ofReal,
    show ((3 + (4 * ‖x - -2‖ - 3)) / 4 : ℝ) = ‖x - -2‖ by ring, mul_div_cancel₀ _ hn]
  ring

/-- The collar `2` fills the annulus `1/2 ≤ |x - 2| ≤ 1`. -/
theorem collarMap_two_surj (x : ℂ) (h1 : 1 / 2 ≤ ‖x - 2‖) (h2 : ‖x - 2‖ ≤ 1) :
    ∃ p ∈ univ ×ˢ Icc (-1 : ℝ) 1, collarMap 2 p = x := by
  have hx : 2 - x ≠ 0 := by
    intro h; rw [norm_sub_rev, h, norm_zero] at h1; linarith
  have hv : conj (2 - x) ≠ 0 := (map_ne_zero _).2 hx
  have hr : ‖2 - x‖ = ‖x - 2‖ := norm_sub_rev _ _
  refine ⟨(dirCircle _ hv, 4 * ‖x - 2‖ - 3), ⟨trivial, by linarith, by linarith⟩, ?_⟩
  show 2 - ((3 + (4 * ‖x - 2‖ - 3)) / 4 : ℝ) * conj (dirCircle _ hv : ℂ) = x
  have hn : (‖2 - x‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 hx)
  rw [coe_dirCircle, map_div₀, conj_conj, RCLike.norm_conj, conj_ofReal,
    show ((3 + (4 * ‖x - 2‖ - 3)) / 4 : ℝ) = ‖2 - x‖ by rw [hr]; ring, mul_div_cancel₀ _ hn]
  ring

/-- The model pair of pants is a closed subset of the plane. -/
theorem isClosed_pants : IsClosed _root_.DehnThurston.pants :=
  Metric.isClosed_closedBall.sdiff (Metric.isOpen_ball.union Metric.isOpen_ball)

/-- The model pair of pants is compact. -/
theorem isCompact_pants : IsCompact _root_.DehnThurston.pants :=
  (isCompact_closedBall (0 : ℂ) 4).of_isClosed_subset isClosed_pants sdiff_subset

/-- The interior of the model pants. -/
theorem interior_pants : interior _root_.DehnThurston.pants =
    {x | ‖x - 0‖ < 4 ∧ 1 < ‖x - -2‖ ∧ 1 < ‖x - 2‖} := by
  rw [_root_.DehnThurston.pants, sdiff_eq, compl_union, interior_inter, interior_inter,
    interior_closedBall _ (by norm_num), interior_compl, interior_compl,
    closure_ball _ (by norm_num), closure_ball _ (by norm_num)]
  ext x
  simp only [mem_inter_iff, Metric.mem_ball, mem_compl_iff, Metric.mem_closedBall, dist_eq_norm,
    not_le, mem_ofPred_eq]

/-- The boundary of the model pants: its points on one of the three boundary circles. -/
theorem mem_frontier_pants (x : ℂ) : x ∈ frontier _root_.DehnThurston.pants ↔
    x ∈ _root_.DehnThurston.pants ∧ (‖x - 0‖ = 4 ∨ ‖x - -2‖ = 1 ∨ ‖x - 2‖ = 1) := by
  rw [isClosed_pants.frontier_eq, mem_sdiff, interior_pants]
  refine and_congr_right fun hx ↦ ?_
  rw [mem_pants_iff] at hx
  obtain ⟨a, b, c⟩ := hx
  show ¬ (‖x - 0‖ < 4 ∧ 1 < ‖x - -2‖ ∧ 1 < ‖x - 2‖) ↔ _
  constructor
  · intro h
    by_contra h'
    push Not at h'
    exact h ⟨lt_of_le_of_ne a h'.1, lt_of_le_of_ne b (Ne.symm h'.2.1),
      lt_of_le_of_ne c (Ne.symm h'.2.2)⟩
  · rintro (e | e | e) ⟨p, q, r⟩ <;> linarith

/-- Distinct collars are disjoint. -/
theorem collarMap_ne (i j : Fin 3) (hij : i ≠ j) (p q : Circle × ℝ)
    (hp : p ∈ univ ×ˢ Icc (-1 : ℝ) 1) (hq : q ∈ univ ×ˢ Icc (-1 : ℝ) 1) :
    collarMap i p ≠ collarMap j q := by
  intro e
  obtain ⟨n0, n1, n2⟩ := collarMap_norms i p.1 p.2 hp.2
  obtain ⟨m0, m1, m2⟩ := collarMap_norms j q.1 q.2 hq.2
  simp only [Prod.mk.eta] at n0 n1 n2 m0 m1 m2
  rw [← e] at m0 m1 m2
  have := hp.2.1; have := hp.2.2; have := hq.2.1; have := hq.2.2
  have key := far (collarMap i p) (-2) 2
  obtain ⟨-, -, -, c4, -⟩ := norm_sub_numeral
  rw [c4] at key
  fin_cases i <;> fin_cases j
  all_goals first
    | exact hij rfl
    | (obtain ⟨a, b, c⟩ := n0 rfl; obtain ⟨a', b', c'⟩ := m1 rfl; linarith)
    | (obtain ⟨a, b, c⟩ := n0 rfl; obtain ⟨a', b', c'⟩ := m2 rfl; linarith)
    | (obtain ⟨a, b, c⟩ := n1 rfl; obtain ⟨a', b', c'⟩ := m0 rfl; linarith)
    | (obtain ⟨a, b, c⟩ := n2 rfl; obtain ⟨a', b', c'⟩ := m0 rfl; linarith)
    | (obtain ⟨a, b, c⟩ := n1 rfl; obtain ⟨a', b', c'⟩ := m2 rfl; linarith)
    | (obtain ⟨a, b, c⟩ := n2 rfl; obtain ⟨a', b', c'⟩ := m1 rfl; linarith)
/-! ### The depth function and the surface -/

/-- The half-width of the `k`-th half-collar: `1/2` for `4 ≤ |x| ≤ 9/2` and `1/4` for
`3/4 ≤ |x ± 2| ≤ 1`. -/
def halfWidth : Fin 3 → ℝ := ![1 / 2, 1 / 4, 1 / 4]

/-- The half-width of each half-collar is positive. -/
theorem halfWidth_pos (k : Fin 3) : 0 < halfWidth k := by
  fin_cases k <;> norm_num [halfWidth]

/-- The distance from `x` to the nearest of the three seam circles `|x| = 9/2`, `|x + 2| = 3/4`,
`|x - 2| = 3/4`, counted negatively outside the planar pants that they bound. -/
def depth (x : ℂ) : ℝ := min (9 / 2 - ‖x - 0‖) (min (‖x - -2‖ - 3 / 4) (‖x - 2‖ - 3 / 4))

/-- The depth function is continuous. -/
theorem continuous_depth : Continuous depth := by
  unfold depth
  fun_prop

/-- The depth of a point `x` is one of `9 / 2 - ‖x‖`, `‖x + 2‖ - 3 / 4` and `‖x - 2‖ - 3 / 4`, its
signed distances to the three seam circles. -/
theorem depth_eq_or (x : ℂ) : depth x = 9 / 2 - ‖x - 0‖ ∨ depth x = ‖x - -2‖ - 3 / 4 ∨
    depth x = ‖x - 2‖ - 3 / 4 := by
  unfold depth
  rcases min_choice (9 / 2 - ‖x - 0‖) (min (‖x - -2‖ - 3 / 4) (‖x - 2‖ - 3 / 4)) with h | h
  · exact Or.inl h
  · rw [h]
    rcases min_choice (‖x - -2‖ - 3 / 4) (‖x - 2‖ - 3 / 4) with h' | h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr h')

/-- The depth is positive exactly on the open planar pants between the three seam circles. -/
theorem depth_pos_iff (x : ℂ) :
    0 < depth x ↔ ‖x - 0‖ < 9 / 2 ∧ 3 / 4 < ‖x - -2‖ ∧ 3 / 4 < ‖x - 2‖ := by
  rw [depth, lt_min_iff, lt_min_iff, sub_pos, sub_pos, sub_pos]

/-- Where `9 / 2 - ‖x‖ ≤ 7 / 8`, the depth of `x` is `9 / 2 - ‖x‖`: the outer seam circle is the
nearest. -/
theorem depth_of_outer (x : ℂ) (h : -1 * (‖x - 0‖ - 9 / 2) ≤ 7 / 8) :
    depth x = -1 * (‖x - 0‖ - 9 / 2) := by
  obtain ⟨-, -, c3, -, c5, -⟩ := norm_sub_numeral
  have a := near x (-2) 0
  have b := near x 2 0
  rw [c3] at a
  rw [c5] at b
  rw [depth, min_eq_left (le_min (by linarith) (by linarith))]
  ring

/-- Where `‖x + 2‖ - 3 / 4 ≤ 7 / 8`, the depth of `x` is `‖x + 2‖ - 3 / 4`: the seam circle about
`-2` is the nearest. -/
theorem depth_of_left (x : ℂ) (h : 1 * (‖x - -2‖ - 3 / 4) ≤ 7 / 8) :
    depth x = 1 * (‖x - -2‖ - 3 / 4) := by
  obtain ⟨-, -, c3, c4, -, -⟩ := norm_sub_numeral
  have a := near x (-2) 0
  have b := far x (-2) 2
  rw [c3] at a
  rw [c4] at b
  rw [depth, min_eq_left (show ‖x - -2‖ - 3 / 4 ≤ ‖x - 2‖ - 3 / 4 by linarith),
    min_eq_right (by linarith)]
  ring

/-- Where `‖x - 2‖ - 3 / 4 ≤ 7 / 8`, the depth of `x` is `‖x - 2‖ - 3 / 4`: the seam circle about
`2` is the nearest. -/
theorem depth_of_right (x : ℂ) (h : 1 * (‖x - 2‖ - 3 / 4) ≤ 7 / 8) :
    depth x = 1 * (‖x - 2‖ - 3 / 4) := by
  obtain ⟨-, -, -, -, c5, c6⟩ := norm_sub_numeral
  have a := near x 2 0
  have b := far x 2 (-2)
  rw [c5] at a
  rw [c6] at b
  rw [depth, min_eq_right (show ‖x - 2‖ - 3 / 4 ≤ ‖x - -2‖ - 3 / 4 by linarith),
    min_eq_right (by linarith)]
  ring

/-- On the `k`-th half-collar the depth is the height `h ∈ [0, 1]` times the half-width. -/
theorem depth_collarMap (k : Fin 3) (z : Circle) {h : ℝ} (hh : h ∈ Icc (0 : ℝ) 1) :
    depth (collarMap k (z, h)) = halfWidth k * h := by
  obtain ⟨n0, n1, n2⟩ := collarMap_norms k z h ⟨by linarith [hh.1], hh.2⟩
  have := hh.1
  have := hh.2
  fin_cases k
  · obtain ⟨a, -, -⟩ := n0 rfl
    simp only [Fin.zero_eta] at a ⊢
    rw [depth_of_outer _ (by rw [a]; linarith), a]
    simp only [halfWidth, Matrix.cons_val_zero]
    ring
  · obtain ⟨a, -, -⟩ := n1 rfl
    simp only [Fin.mk_one] at a ⊢
    rw [depth_of_left _ (by rw [a]; linarith), a]
    simp only [halfWidth, Matrix.cons_val_one, Matrix.cons_val_zero]
    ring
  · obtain ⟨a, -, -⟩ := n2 rfl
    rw [depth_of_right _ (by rw [a]; linarith), a]
    simp only [halfWidth, Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    ring

/-- The model pair of pants lies at depth at least `1/4`. -/
theorem quarter_le_depth {x : ℂ} (hx : x ∈ _root_.DehnThurston.pants) : 1 / 4 ≤ depth x := by
  obtain ⟨a, b, c⟩ := (mem_pants_iff x).1 hx
  exact le_min (by linarith) (le_min (by linarith) (by linarith))

/-- The reflection `x ↦ -conj x` in the imaginary axis fixes `0` and exchanges `-2` and `2`. -/
theorem norm_mirror (x : ℂ) :
    ‖-conj x - 0‖ = ‖x - 0‖ ∧ ‖-conj x - -2‖ = ‖x - 2‖ ∧ ‖-conj x - 2‖ = ‖x - -2‖ := by
  refine ⟨?_, ?_, ?_⟩
  · rw [sub_zero, sub_zero, norm_neg, RCLike.norm_conj]
  · rw [show -conj x - -2 = -conj (x - 2) by rw [map_sub, map_ofNat]; ring, norm_neg,
      RCLike.norm_conj]
  · rw [show -conj x - 2 = -conj (x - -2) by rw [map_sub, map_neg, map_ofNat]; ring, norm_neg,
      RCLike.norm_conj]

/-- The depth is invariant under the reflection `x ↦ -conj x`. -/
theorem depth_mirror (x : ℂ) : depth (-conj x) = depth x := by
  obtain ⟨a, b, c⟩ := norm_mirror x
  rw [depth, depth, a, b, c, min_comm (‖x - 2‖ - 3 / 4)]

/-- The reflection `x ↦ -conj x` maps the model pair of pants into itself. -/
theorem mirror_mem_pants {x : ℂ} (hx : x ∈ _root_.DehnThurston.pants) :
    -conj x ∈ _root_.DehnThurston.pants := by
  obtain ⟨a, b, c⟩ := norm_mirror x
  rw [mem_pants_iff] at hx ⊢
  rw [a, b, c]
  exact ⟨hx.1, hx.2.2, hx.2.1⟩

/-- The reflection `x ↦ -conj x` is an involution. -/
theorem mirror_mirror (x : ℂ) : -conj (-conj x) = x := by simp

/-- The double of the planar pants `depth ≥ 0`: two sheets `s = depth x` and `s = -depth x`. -/
def carrier : Set (ℂ × ℝ) := {p | |p.2| = depth p.1}

/-- The closed surface of genus two. -/
abbrev Surface : Type := ↥carrier

/-- The double of the planar pants is a closed subset of `ℂ × ℝ`. -/
theorem isClosed_carrier : IsClosed carrier :=
  isClosed_eq (continuous_abs.comp continuous_snd) (continuous_depth.comp continuous_fst)

/-- The double of the planar pants is compact. -/
theorem isCompact_carrier : IsCompact carrier := by
  refine ((isCompact_closedBall (0 : ℂ) (9 / 2)).prod
    (isCompact_Icc (a := -(9 / 2 : ℝ)) (b := 9 / 2))).of_isClosed_subset isClosed_carrier ?_
  rintro ⟨x, s⟩ hp
  have h1 : |s| = depth x := hp
  have h2 : depth x ≤ 9 / 2 - ‖x - 0‖ := min_le_left _ _
  have h3 := abs_nonneg s
  have h4 := norm_nonneg (x - 0)
  rw [sub_zero] at h2 h4
  exact ⟨by rw [Metric.mem_closedBall, dist_zero_right]; linarith,
    by rw [mem_Icc, ← abs_le]; linarith⟩

/-- The surface `Surface` is compact. -/
instance : CompactSpace Surface := isCompact_iff_compactSpace.1 isCompact_carrier

/-- The point `(0, 5 / 4)` lies in `carrier`. -/
theorem base_mem : ((0 : ℂ), (5 / 4 : ℝ)) ∈ carrier := by
  show |(5 / 4 : ℝ)| = depth 0
  norm_num [depth]

open Classical in
/-- The point of the surface with the given coordinates (a base point off the surface). -/
def toS (p : ℂ × ℝ) : Surface := if h : p ∈ carrier then ⟨p, h⟩ else ⟨(0, 5 / 4), base_mem⟩

/-- For a point `p` of `carrier`, `toS p` is the point `p` of the surface. -/
theorem toS_of_mem {p : ℂ × ℝ} (h : p ∈ carrier) : toS p = ⟨p, h⟩ := dif_pos h

/-- The coordinates of `toS p` are `p` when `p` lies in `carrier`. -/
theorem toS_val {p : ℂ × ℝ} (h : p ∈ carrier) : (toS p).1 = p := by rw [toS_of_mem h]

/-- The map `toS` sends the coordinates of a point of the surface back to that point. -/
theorem toS_coe (x : Surface) : toS x.1 = x := toS_of_mem x.2

/-- The map `toS` is injective on `carrier`. -/
theorem toS_injOn {p q : ℂ × ℝ} (hp : p ∈ carrier) (hq : q ∈ carrier) (h : toS p = toS q) :
    p = q := by
  rw [← toS_val hp, ← toS_val hq, h]

/-- If `f` is continuous on `s` and maps `s` into `carrier`, then `x ↦ toS (f x)` is continuous on
`s`. -/
theorem continuousOn_toS {X : Type*} [TopologicalSpace X] {f : X → ℂ × ℝ} {s : Set X}
    (hf : ContinuousOn f s) (hm : MapsTo f s carrier) :
    ContinuousOn (fun x ↦ toS (f x)) s := by
  rw [IsInducing.subtypeVal.continuousOn_iff]
  exact hf.congr fun x hx ↦ by simp only [Function.comp_apply, toS_val (hm hx)]

/-- If `f` is continuous and injective on a compact set `s` and maps it into `carrier`, then the map
`x ↦ toS (f x)` restricts to an embedding of `s` into the surface. -/
theorem isEmbedding_toS {X : Type*} [TopologicalSpace X] {s : Set X} (hs : IsCompact s)
    {f : X → ℂ × ℝ} (hf : ContinuousOn f s) (hinj : InjOn f s) (hm : MapsTo f s carrier) :
    IsEmbedding (s.domRestrict fun x ↦ toS (f x)) := by
  have := isCompact_iff_compactSpace.mp hs
  refine (Continuous.isClosedEmbedding ?_ ?_).isEmbedding
  · exact (continuousOn_toS hf hm).domRestrict
  · rintro ⟨a, ha⟩ ⟨b, hb⟩ h
    exact Subtype.ext (hinj ha hb (toS_injOn (hm ha) (hm hb) h))

/-- The seams: a point of the surface has `s = 0` exactly when it lies over one of the three
seam circles. -/
theorem snd_eq_zero_iff (p : Surface) : p.1.2 = 0 ↔
    ‖p.1.1 - 0‖ = 9 / 2 ∨ ‖p.1.1 - -2‖ = 3 / 4 ∨ ‖p.1.1 - 2‖ = 3 / 4 := by
  obtain ⟨⟨x, s⟩, hp⟩ := p
  have h0 : |s| = depth x := hp
  show s = 0 ↔ ‖x - 0‖ = 9 / 2 ∨ ‖x - -2‖ = 3 / 4 ∨ ‖x - 2‖ = 3 / 4
  constructor
  · rintro rfl
    rw [abs_zero] at h0
    rcases depth_eq_or x with h | h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr (by linarith))
  · rintro (h | h | h)
    · rw [depth_of_outer x (by rw [h]; norm_num), h] at h0
      exact abs_eq_zero.1 (by rw [h0]; norm_num)
    · rw [depth_of_left x (by rw [h]; norm_num), h] at h0
      exact abs_eq_zero.1 (by rw [h0]; norm_num)
    · rw [depth_of_right x (by rw [h]; norm_num), h] at h0
      exact abs_eq_zero.1 (by rw [h0]; norm_num)

/-! ### Charts -/

/-- The point of norm `r` in the direction of `v`. -/
def dir (r : ℝ) (v : ℂ) : ℂ := ((r / ‖v‖ : ℝ) : ℂ) * v

/-- For `0 ≤ r` and `v ≠ 0` the point `dir r v` has norm `r`. -/
theorem norm_dir {r : ℝ} {v : ℂ} (hr : 0 ≤ r) (hv : v ≠ 0) : ‖dir r v‖ = r := by
  rw [dir, norm_mul, norm_real, Real.norm_of_nonneg (div_nonneg hr (norm_nonneg v)),
    div_mul_cancel₀ _ (norm_ne_zero_iff.2 hv)]

/-- For `0 < r` and `v ≠ 0` the point `dir r v` is not zero. -/
theorem dir_ne_zero {r : ℝ} {v : ℂ} (hr : 0 < r) (hv : v ≠ 0) : dir r v ≠ 0 := by
  intro h
  have := norm_dir hr.le hv
  rw [h, norm_zero] at this
  linarith

/-- For `0 < r` and `v ≠ 0`, the point of norm `r'` in the direction of `dir r v` is `dir r' v`. -/
theorem dir_dir {r : ℝ} (r' : ℝ) {v : ℂ} (hr : 0 < r) (hv : v ≠ 0) :
    dir r' (dir r v) = dir r' v := by
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  rw [dir, norm_dir hr.le hv, dir, dir, ← mul_assoc, ← ofReal_mul]
  congr 2
  field_simp

/-- A non-zero `v` is the point of norm `‖v‖` in its own direction. -/
theorem dir_norm_self {v : ℂ} (hv : v ≠ 0) : dir ‖v‖ v = v := by
  rw [dir, div_self (norm_ne_zero_iff.2 hv), ofReal_one, one_mul]

/-- If `f` and `g` are continuous on `s` and `g` does not vanish there, then `x ↦ dir (f x) (g x)`
is continuous on `s`. -/
theorem continuousOn_dir {X : Type*} [TopologicalSpace X] {f : X → ℝ} {g : X → ℂ} {s : Set X}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) (h0 : ∀ x ∈ s, g x ≠ 0) :
    ContinuousOn (fun x ↦ dir (f x) (g x)) s :=
  (continuous_ofReal.comp_continuousOn
    (hf.div hg.norm fun x hx ↦ norm_ne_zero_iff.2 (h0 x hx))).mul hg

/-- The chart of a sheet `0 < η s` (`η = ±1`): the projection to the open planar pants. -/
def sheetChart (η : ℝ) (hη : η = 1 ∨ η = -1) : OpenPartialHomeomorph Surface ℂ where
  toFun p := p.1.1
  invFun x := toS (x, η * depth x)
  source := {p | 0 < η * p.1.2}
  target := {x | 0 < depth x}
  map_source' := by
    rintro ⟨⟨x, s⟩, hp⟩ hs
    have h1 : |s| = depth x := hp
    have h2 : 0 < η * s := hs
    show 0 < depth x
    rw [← h1]
    refine abs_pos.2 ?_
    rintro rfl
    simp at h2
  map_target' := by
    intro x hx
    have hx' : 0 < depth x := hx
    have hm : (x, η * depth x) ∈ carrier := by
      show |η * depth x| = depth x
      rcases hη with rfl | rfl
      · rw [one_mul, abs_of_pos hx']
      · rw [neg_one_mul, abs_neg, abs_of_pos hx']
    show 0 < η * (toS (x, η * depth x)).1.2
    rw [toS_val hm]
    rcases hη with rfl | rfl <;> simp [hx']
  left_inv' := by
    rintro ⟨⟨x, s⟩, hp⟩ hs
    have h1 : |s| = depth x := hp
    have h2 : 0 < η * s := hs
    have h3 : η * depth x = s := by
      rw [← h1]
      rcases hη with rfl | rfl
      · rw [one_mul] at h2 ⊢
        exact abs_of_pos h2
      · rw [neg_one_mul] at h2 ⊢
        rw [abs_of_neg (by linarith), neg_neg]
    show toS (x, η * depth x) = _
    rw [h3]
    exact toS_of_mem hp
  right_inv' := by
    intro x hx
    have hx' : 0 < depth x := hx
    have hm : (x, η * depth x) ∈ carrier := by
      show |η * depth x| = depth x
      rcases hη with rfl | rfl
      · rw [one_mul, abs_of_pos hx']
      · rw [neg_one_mul, abs_neg, abs_of_pos hx']
    show (toS (x, η * depth x)).1.1 = x
    rw [toS_val hm]
  open_source := isOpen_lt continuous_const
    (continuous_const.mul (continuous_snd.comp continuous_subtype_val))
  open_target := isOpen_lt continuous_const continuous_depth
  continuousOn_toFun := (continuous_fst.comp continuous_subtype_val).continuousOn
  continuousOn_invFun := by
    refine continuousOn_toS
      (continuous_id.prodMk (continuous_const.mul continuous_depth)).continuousOn ?_
    intro x hx
    have hx' : 0 < depth x := hx
    show |η * depth x| = depth x
    rcases hη with rfl | rfl
    · rw [one_mul, abs_of_pos hx']
    · rw [neg_one_mul, abs_neg, abs_of_pos hx']

section Seam

variable {c : ℂ} {ρ ε : ℝ}

/-- Near a seam circle `‖x - c‖ = ρ`, a point `(x, s)` of the surface has
`‖x - c‖ = ρ + ε |s|`: it lies at distance `|s|` from the seam, on the side `ε` of it. -/
theorem seam_source (hε : ε = 1 ∨ ε = -1) (hρ : 1 / 2 < ρ)
    (hd : ∀ x : ℂ, ε * (‖x - c‖ - ρ) ≤ 7 / 8 → depth x = ε * (‖x - c‖ - ρ)) {x : ℂ} {s : ℝ}
    (hp : (x, s) ∈ carrier) (hx : ε * (‖x - c‖ - ρ) < 1 / 2) :
    |s| < 1 / 2 ∧ ‖x - c‖ = ρ + ε * |s| ∧ 0 < ρ + ε * s ∧ x - c ≠ 0 := by
  have h1 := hd x (by linarith)
  have h2 : |s| = depth x := hp
  have h3 := le_abs_self s
  have h4 := neg_abs_le s
  rw [h1] at h2
  have h5 : ‖x - c‖ = ρ + ε * |s| := by
    rcases hε with rfl | rfl <;> linarith
  have h6 : |s| < 1 / 2 := by rw [h2]; exact hx
  refine ⟨h6, h5, ?_, ?_⟩
  · rcases hε with rfl | rfl <;> linarith
  · refine norm_pos_iff.1 ?_
    rw [h5]
    rcases hε with rfl | rfl <;> linarith

/-- The point of the surface over `y` near a seam circle: at signed height
`σ = ε (‖y - c‖ - ρ)`, pushed back to the side `ε` of the seam. -/
theorem seam_target (hε : ε = 1 ∨ ε = -1) (hρ : 1 / 2 < ρ)
    (hd : ∀ x : ℂ, ε * (‖x - c‖ - ρ) ≤ 7 / 8 → depth x = ε * (‖x - c‖ - ρ)) {y : ℂ}
    (hy : |‖y - c‖ - ρ| < 1 / 2) :
    y - c ≠ 0 ∧ 0 < ρ + ε * |ε * (‖y - c‖ - ρ)| ∧
      |ε * (‖y - c‖ - ρ)| < 1 / 2 ∧
      ε * (‖c + dir (ρ + ε * |ε * (‖y - c‖ - ρ)|) (y - c) - c‖ - ρ) = |ε * (‖y - c‖ - ρ)| ∧
      (c + dir (ρ + ε * |ε * (‖y - c‖ - ρ)|) (y - c), ε * (‖y - c‖ - ρ)) ∈ carrier := by
  have h1 : |ε * (‖y - c‖ - ρ)| = |‖y - c‖ - ρ| := by
    rcases hε with rfl | rfl
    · rw [one_mul]
    · rw [neg_one_mul, abs_neg]
  have h2 := abs_lt.1 hy
  have h3 : y - c ≠ 0 := norm_pos_iff.1 (by linarith [h2.1])
  have h4 : 0 < ρ + ε * |ε * (‖y - c‖ - ρ)| := by
    rw [h1]
    rcases hε with rfl | rfl <;> linarith [abs_nonneg (‖y - c‖ - ρ)]
  have h5 : ε * (‖c + dir (ρ + ε * |ε * (‖y - c‖ - ρ)|) (y - c) - c‖ - ρ) =
      |ε * (‖y - c‖ - ρ)| := by
    rw [add_sub_cancel_left, norm_dir h4.le h3]
    rcases hε with rfl | rfl <;> ring
  refine ⟨h3, h4, by rw [h1]; exact hy, h5, ?_⟩
  show |ε * (‖y - c‖ - ρ)| = depth _
  rw [hd _ (by rw [h5, h1]; linarith), h5]

/-- The chart of the double around the seam circle `‖x - c‖ = ρ` (the surface lies on the side
`ε = ±1` of it): the sheet `s ≥ 0` is kept and the sheet `s ≤ 0` is unfolded radially across the
seam, `(x, s) ↦` the point at distance `ρ + ε s` from `c` in the direction of `x`. -/
def seamChart (c : ℂ) (ρ ε : ℝ) (hε : ε = 1 ∨ ε = -1) (hρ : 1 / 2 < ρ)
    (hd : ∀ x : ℂ, ε * (‖x - c‖ - ρ) ≤ 7 / 8 → depth x = ε * (‖x - c‖ - ρ)) :
    OpenPartialHomeomorph Surface ℂ where
  toFun p := c + dir (ρ + ε * p.1.2) (p.1.1 - c)
  invFun y := toS (c + dir (ρ + ε * |ε * (‖y - c‖ - ρ)|) (y - c), ε * (‖y - c‖ - ρ))
  source := {p | ε * (‖p.1.1 - c‖ - ρ) < 1 / 2}
  target := {y | |‖y - c‖ - ρ| < 1 / 2}
  map_source' := by
    rintro ⟨⟨x, s⟩, hp⟩ hs
    obtain ⟨h1, h2, h3, h4⟩ := seam_source hε hρ hd hp hs
    show |‖c + dir (ρ + ε * s) (x - c) - c‖ - ρ| < 1 / 2
    rw [add_sub_cancel_left, norm_dir h3.le h4, add_sub_cancel_left]
    rcases hε with rfl | rfl
    · rwa [one_mul]
    · rwa [neg_one_mul, abs_neg]
  map_target' := by
    intro y hy
    obtain ⟨h1, h2, h3, h4, h5⟩ := seam_target hε hρ hd hy
    show ε * (‖(toS _).1.1 - c‖ - ρ) < 1 / 2
    rw [toS_val h5, h4]
    exact h3
  left_inv' := by
    rintro ⟨⟨x, s⟩, hp⟩ hs
    obtain ⟨h1, h2, h3, h4⟩ := seam_source hε hρ hd hp hs
    show toS (c + dir (ρ + ε * |ε * (‖c + dir (ρ + ε * s) (x - c) - c‖ - ρ)|)
      (c + dir (ρ + ε * s) (x - c) - c), ε * (‖c + dir (ρ + ε * s) (x - c) - c‖ - ρ)) = _
    rw [add_sub_cancel_left, norm_dir h3.le h4, dir_dir _ h3 h4, add_sub_cancel_left]
    have h5 : ε * (ε * s) = s := by
      rcases hε with rfl | rfl <;> ring
    rw [h5, ← h2, dir_norm_self h4, add_sub_cancel]
    exact toS_of_mem hp
  right_inv' := by
    intro y hy
    obtain ⟨h1, h2, h3, h4, h5⟩ := seam_target hε hρ hd hy
    show c + dir (ρ + ε * (toS _).1.2) ((toS _).1.1 - c) = y
    rw [toS_val h5]
    show c + dir (ρ + ε * (ε * (‖y - c‖ - ρ)))
      (c + dir (ρ + ε * |ε * (‖y - c‖ - ρ)|) (y - c) - c) = y
    rw [add_sub_cancel_left, dir_dir _ h2 h1]
    have h6 : ρ + ε * (ε * (‖y - c‖ - ρ)) = ‖y - c‖ := by
      rcases hε with rfl | rfl <;> ring
    rw [h6, dir_norm_self h1, add_sub_cancel]
  open_source := by
    refine isOpen_lt ?_ continuous_const
    have : Continuous fun p : Surface ↦ p.1.1 := continuous_fst.comp continuous_subtype_val
    fun_prop
  open_target := isOpen_lt (by fun_prop) continuous_const
  continuousOn_toFun := by
    have h1 : Continuous fun p : Surface ↦ p.1.1 := continuous_fst.comp continuous_subtype_val
    have h2 : Continuous fun p : Surface ↦ p.1.2 := continuous_snd.comp continuous_subtype_val
    refine continuousOn_const.add (continuousOn_dir (by fun_prop) (by fun_prop) ?_)
    rintro ⟨⟨x, s⟩, hp⟩ hs
    exact (seam_source hε hρ hd hp hs).2.2.2
  continuousOn_invFun := by
    refine continuousOn_toS ((continuousOn_const.add
      (continuousOn_dir (by fun_prop) (by fun_prop) ?_)).prodMk (by fun_prop)) ?_
    · intro y hy
      exact (seam_target hε hρ hd hy).1
    · intro y hy
      exact (seam_target hε hρ hd hy).2.2.2.2

end Seam

open Classical in
/-- The chart at a point of the double: the sheet chart off the seams, a seam chart on them. -/
def chartAtS (p : Surface) : OpenPartialHomeomorph Surface ℂ :=
  if 0 < p.1.2 then sheetChart 1 (Or.inl rfl)
  else if p.1.2 < 0 then sheetChart (-1) (Or.inr rfl)
  else if ‖p.1.1 - 0‖ = 9 / 2 then
    seamChart 0 (9 / 2) (-1) (Or.inr rfl) (by norm_num) depth_of_outer
  else if ‖p.1.1 - -2‖ = 3 / 4 then
    seamChart (-2) (3 / 4) 1 (Or.inl rfl) (by norm_num) depth_of_left
  else seamChart 2 (3 / 4) 1 (Or.inl rfl) (by norm_num) depth_of_right

/-- The surface is a charted space over `ℂ`, with the charts `chartAtS`. -/
instance : ChartedSpace ℂ Surface where
  atlas := range chartAtS
  chartAt := chartAtS
  mem_chart_source := by
    rintro ⟨⟨x, s⟩, hp⟩
    have h0 : |s| = depth x := hp
    unfold chartAtS
    split_ifs with h1 h2 h3 h4
    · show 0 < 1 * s
      simpa using h1
    · show 0 < -1 * s
      simpa using h2
    · show -1 * (‖x - 0‖ - 9 / 2) < 1 / 2
      have h3' : ‖x - 0‖ = 9 / 2 := h3
      rw [h3']
      norm_num
    · show 1 * (‖x - -2‖ - 3 / 4) < 1 / 2
      have h4' : ‖x - -2‖ = 3 / 4 := h4
      rw [h4']
      norm_num
    · show 1 * (‖x - 2‖ - 3 / 4) < 1 / 2
      have h1' : ¬ 0 < s := h1
      have h2' : ¬ s < 0 := h2
      have h3' : ¬ ‖x - 0‖ = 9 / 2 := h3
      have h4' : ¬ ‖x - -2‖ = 3 / 4 := h4
      have hs : s = 0 := le_antisymm (not_lt.1 h1') (not_lt.1 h2')
      rw [hs, abs_zero] at h0
      rcases depth_eq_or x with h | h | h
      · exact absurd (by linarith) h3'
      · exact absurd (by linarith) h4'
      · linarith
  chart_mem_atlas p := mem_range_self p

/-- The double has no boundary. -/
theorem boundary_eq_empty : (𝓘(ℝ, ℂ)).boundary Surface = ∅ :=
  ModelWithCorners.Boundaryless.boundary_eq_empty

/-! ### The collars, the two pairs of pants and the pants decomposition -/

/-- The reflection `x ↦ -conj x` maps the collar `0` to itself and inverts the angle. -/
theorem mirror_collarMap_zero (w : Circle) (h : ℝ) :
    -conj (collarMap 0 (w, h)) = collarMap 0 (w⁻¹, h) := by
  show -conj (((9 - h) / 2 : ℝ) * I * (w : ℂ)) = ((9 - h) / 2 : ℝ) * I * ((w⁻¹ : Circle) : ℂ)
  rw [Circle.coe_inv_eq_conj, map_mul, map_mul, conj_ofReal, conj_I]
  ring

/-- The reflection `x ↦ -conj x` maps the collar `1` to the collar `2` and inverts the angle. -/
theorem mirror_collarMap_one (w : Circle) (h : ℝ) :
    -conj (collarMap 1 (w, h)) = collarMap 2 (w⁻¹, h) := by
  show -conj (-2 + ((3 + h) / 4 : ℝ) * conj (w : ℂ)) =
    2 - ((3 + h) / 4 : ℝ) * conj ((w⁻¹ : Circle) : ℂ)
  rw [Circle.coe_inv_eq_conj, map_add, map_neg, map_mul, conj_ofReal, map_ofNat]
  ring

/-- The reflection `x ↦ -conj x` maps the collar `2` to the collar `1` and inverts the angle. -/
theorem mirror_collarMap_two (w : Circle) (h : ℝ) :
    -conj (collarMap 2 (w, h)) = collarMap 1 (w⁻¹, h) := by
  show -conj (2 - ((3 + h) / 4 : ℝ) * conj (w : ℂ)) =
    -2 + ((3 + h) / 4 : ℝ) * conj ((w⁻¹ : Circle) : ℂ)
  rw [Circle.coe_inv_eq_conj, map_sub, map_mul, conj_ofReal, map_ofNat]
  ring

/-- The `i`-th collar in coordinates: the half `h ≥ 0` on the upper sheet and the half `h ≤ 0` on
the lower sheet, over the half-collar of the plane at height `|h|`. -/
def annulusMap (i : Fin 3) (p : Circle × ℝ) : ℂ × ℝ :=
  (collarMap i (p.1, |p.2|), halfWidth i * p.2)

/-- The absolute value of a number of `[-1, 1]` lies in `[0, 1]`. -/
theorem abs_mem_Icc {h : ℝ} (hh : h ∈ Icc (-1 : ℝ) 1) : |h| ∈ Icc (0 : ℝ) 1 :=
  ⟨abs_nonneg h, abs_le.2 hh⟩

/-- The absolute value of a number of `[-1, 1]` lies in `[-1, 1]`. -/
theorem abs_mem_Icc' {h : ℝ} (hh : h ∈ Icc (-1 : ℝ) 1) : |h| ∈ Icc (-1 : ℝ) 1 :=
  ⟨by linarith [abs_nonneg h], abs_le.2 hh⟩

/-- The map `annulusMap i` sends `S¹ × [-1, 1]` into `carrier`. -/
theorem annulusMap_mem (i : Fin 3) {p : Circle × ℝ} (hp : p ∈ univ ×ˢ Icc (-1 : ℝ) 1) :
    annulusMap i p ∈ carrier := by
  show |halfWidth i * p.2| = depth (collarMap i (p.1, |p.2|))
  rw [depth_collarMap i p.1 (abs_mem_Icc hp.2), abs_mul, abs_of_pos (halfWidth_pos i)]

/-- Each map `annulusMap i` is continuous. -/
theorem continuous_annulusMap (i : Fin 3) : Continuous (annulusMap i) :=
  ((continuous_collarMap i).comp
    (continuous_fst.prodMk (continuous_abs.comp continuous_snd))).prodMk
    (continuous_const.mul continuous_snd)

/-- Each map `annulusMap i` is injective on `S¹ × [-1, 1]`. -/
theorem injOn_annulusMap (i : Fin 3) : InjOn (annulusMap i) (univ ×ˢ Icc (-1 : ℝ) 1) := by
  rintro ⟨z, h⟩ ⟨-, hh⟩ ⟨z', h'⟩ ⟨-, hh'⟩ e
  have e1 : collarMap i (z, |h|) = collarMap i (z', |h'|) := congrArg Prod.fst e
  have e2 : halfWidth i * h = halfWidth i * h' := congrArg Prod.snd e
  have e3 : h = h' := mul_left_cancel₀ (halfWidth_pos i).ne' e2
  subst e3
  have e4 := injOn_collarMap i (x₁ := (z, |h|)) (x₂ := (z', |h|))
    ⟨mem_univ _, abs_mem_Icc' hh⟩ ⟨mem_univ _, abs_mem_Icc' hh⟩ e1
  have e5 : z = z' := congrArg Prod.fst e4
  rw [e5]

/-- The two copies of the model pair of pants in coordinates: the identity on the upper sheet,
the reflection `x ↦ -conj x` on the lower sheet. -/
def sheet (b : Bool) (z : ℂ) : ℂ × ℝ := if b then (-conj z, -depth z) else (z, depth z)

/-- Each of the two sheet maps sends a point of non-negative depth into `carrier`. -/
theorem sheet_mem (b : Bool) {z : ℂ} (hz : 0 ≤ depth z) : sheet b z ∈ carrier := by
  cases b
  · show |depth z| = depth z
    exact abs_of_nonneg hz
  · show |-depth z| = depth (-conj z)
    rw [abs_neg, abs_of_nonneg hz, depth_mirror]

/-- Each of the two sheet maps sends the model pair of pants into `carrier`. -/
theorem sheet_mem_of_pants (b : Bool) {z : ℂ} (hz : z ∈ _root_.DehnThurston.pants) :
    sheet b z ∈ carrier :=
  sheet_mem b (by linarith [quarter_le_depth hz])

/-- Both sheet maps are continuous. -/
theorem continuous_sheet (b : Bool) : Continuous (sheet b) := by
  cases b
  · exact continuous_id.prodMk continuous_depth
  · exact (continuous_conj.neg).prodMk continuous_depth.neg

/-- Both sheet maps are injective. -/
theorem injective_sheet (b : Bool) : Function.Injective (sheet b) := by
  intro z z' e
  cases b
  · exact congrArg Prod.fst e
  · have e1 : -conj z = -conj z' := congrArg Prod.fst e
    rw [← mirror_mirror z, e1, mirror_mirror]

/-- Every point of the boundary of the model pants is the end `h = 1` of a half-collar. -/
theorem exists_collarMap_of_mem_frontier {x : ℂ} (hx : x ∈ frontier _root_.DehnThurston.pants) :
    ∃ (i : Fin 3) (w : Circle), collarMap i (w, 1) = x := by
  obtain ⟨hP, hx'⟩ := (mem_frontier_pants x).1 hx
  obtain ⟨a, b, c⟩ := (mem_pants_iff x).1 hP
  rcases hx' with e | e | e
  · obtain ⟨⟨w, h⟩, ⟨-, hh⟩, e'⟩ := collarMap_zero_surj x (by linarith) (by linarith)
    have hn := norm_collarMap_zero w h hh.2
    rw [e', e] at hn
    have h1 : h = 1 := by linarith
    subst h1
    exact ⟨0, w, e'⟩
  · obtain ⟨⟨w, h⟩, ⟨-, hh⟩, e'⟩ := collarMap_one_surj x (by linarith) (by linarith)
    have hn := norm_collarMap_one w h hh.1
    rw [e', e] at hn
    have h1 : h = 1 := by linarith
    subst h1
    exact ⟨1, w, e'⟩
  · obtain ⟨⟨w, h⟩, ⟨-, hh⟩, e'⟩ := collarMap_two_surj x (by linarith) (by linarith)
    have hn := norm_collarMap_two w h hh.1
    rw [e', e] at hn
    have h1 : h = 1 := by linarith
    subst h1
    exact ⟨2, w, e'⟩

/-- The end `h = 1` of a half-collar is on the boundary of the model pants. -/
theorem collarMap_one_mem_frontier (i : Fin 3) (w : Circle) :
    collarMap i (w, 1) ∈ frontier _root_.DehnThurston.pants := by
  have h1 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  refine (mem_frontier_pants _).2 ⟨(collarMap_mem_pants_iff i w 1 h1).2 rfl, ?_⟩
  obtain ⟨n0, n1, n2⟩ := collarMap_norms i w 1 h1
  fin_cases i
  · left; rw [(n0 rfl).1]; norm_num
  · right; left; rw [(n1 rfl).1]; norm_num
  · right; right; rw [(n2 rfl).1]; norm_num

/-- Every point of the boundary of the model pants is on one of its three pinned circles. -/
theorem exists_pantsCircle_of_mem_frontier {x : ℂ}
    (hx : x ∈ frontier _root_.DehnThurston.pants) :
    ∃ (k : Fin 3) (θ : ℝ), x = _root_.DehnThurston.pantsCircle k (![4, 1, 1] k) θ := by
  obtain ⟨i, w, rfl⟩ := exists_collarMap_of_mem_frontier hx
  fin_cases i
  · have := pinned_zero (Complex.arg (w : ℂ))
    rw [Circle.exp_arg] at this
    exact ⟨0, _, this.symm⟩
  · have := pinned_one (-Complex.arg (w : ℂ))
    rw [neg_neg, Circle.exp_arg] at this
    exact ⟨1, _, this.symm⟩
  · have := pinned_two (-Complex.arg (w : ℂ))
    rw [neg_neg, Circle.exp_arg] at this
    exact ⟨2, _, this.symm⟩

/-- The reflection exchanges the collars `1` and `2` and keeps the collar `0`. -/
def mirrorIndex : Fin 3 → Fin 3 := ![0, 2, 1]

/-- The map `mirrorIndex` is an involution of the three collar indices. -/
theorem mirrorIndex_mirrorIndex (i : Fin 3) : mirrorIndex (mirrorIndex i) = i := by
  fin_cases i <;> rfl

/-- Two collars exchanged by the reflection have the same half-width. -/
theorem halfWidth_mirrorIndex (i : Fin 3) : halfWidth (mirrorIndex i) = halfWidth i := by
  fin_cases i <;> rfl

/-- The reflection `x ↦ -conj x` maps the collar `i` to the collar `mirrorIndex i` and inverts the
angle. -/
theorem mirror_collarMap (i : Fin 3) (w : Circle) (h : ℝ) :
    -conj (collarMap i (w, h)) = collarMap (mirrorIndex i) (w⁻¹, h) := by
  fin_cases i
  · exact mirror_collarMap_zero w h
  · exact mirror_collarMap_one w h
  · exact mirror_collarMap_two w h

/-- Every point of the surface is on a collar, at height `s / halfWidth i`, or on one of the two
pairs of pants: the upper one if `s ≥ 0`, the lower one if `s ≤ 0`. -/
theorem surface_cases (p : Surface) :
    (∃ (i : Fin 3) (w : Circle), p.1.2 / halfWidth i ∈ Icc (-1 : ℝ) 1 ∧
        p = toS (annulusMap i (w, p.1.2 / halfWidth i))) ∨
      (p.1.1 ∈ _root_.DehnThurston.pants ∧ (0 ≤ p.1.2 → p = toS (sheet false p.1.1)) ∧
        (p.1.2 ≤ 0 → p = toS (sheet true (-conj p.1.1)))) := by
  obtain ⟨⟨x, s⟩, hp⟩ := p
  have h0 : |s| = depth x := hp
  have hd : 0 ≤ depth x := h0 ▸ abs_nonneg s
  have hA : 0 ≤ 9 / 2 - ‖x - 0‖ := hd.trans (min_le_left _ _)
  have hB : 0 ≤ ‖x - -2‖ - 3 / 4 := hd.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hC : 0 ≤ ‖x - 2‖ - 3 / 4 := hd.trans ((min_le_right _ _).trans (min_le_right _ _))
  have key : ∀ (i : Fin 3) (w : Circle) (h : ℝ), h ∈ Icc (0 : ℝ) 1 → collarMap i (w, h) = x →
      s / halfWidth i ∈ Icc (-1 : ℝ) 1 ∧
        (⟨(x, s), hp⟩ : Surface) = toS (annulusMap i (w, s / halfWidth i)) := by
    intro i w h hh e
    have hw := halfWidth_pos i
    have h1 : |s| = halfWidth i * h := by rw [h0, ← e, depth_collarMap i w hh]
    have h2 : |s / halfWidth i| = h := by
      rw [abs_div, abs_of_pos hw, h1, mul_div_cancel_left₀ _ hw.ne']
    refine ⟨abs_le.1 (by rw [h2]; exact hh.2), ?_⟩
    rw [show annulusMap i (w, s / halfWidth i) = (x, s) by
      show (collarMap i (w, |s / halfWidth i|), halfWidth i * (s / halfWidth i)) = (x, s)
      rw [h2, e, mul_div_cancel₀ _ hw.ne']]
    exact (toS_of_mem hp).symm
  by_cases c0 : 4 ≤ ‖x - 0‖
  · obtain ⟨⟨w, h⟩, ⟨-, hh⟩, e⟩ := collarMap_zero_surj x c0 (by linarith)
    have hn := norm_collarMap_zero w h hh.2
    rw [e] at hn
    exact Or.inl ⟨0, w, key 0 w h ⟨by linarith, hh.2⟩ e⟩
  by_cases c1 : ‖x - -2‖ ≤ 1
  · obtain ⟨⟨w, h⟩, ⟨-, hh⟩, e⟩ := collarMap_one_surj x (by linarith) c1
    have hn := norm_collarMap_one w h hh.1
    rw [e] at hn
    exact Or.inl ⟨1, w, key 1 w h ⟨by linarith, hh.2⟩ e⟩
  by_cases c2 : ‖x - 2‖ ≤ 1
  · obtain ⟨⟨w, h⟩, ⟨-, hh⟩, e⟩ := collarMap_two_surj x (by linarith) c2
    have hn := norm_collarMap_two w h hh.1
    rw [e] at hn
    exact Or.inl ⟨2, w, key 2 w h ⟨by linarith, hh.2⟩ e⟩
  push Not at c0 c1 c2
  refine Or.inr ⟨(mem_pants_iff x).2 ⟨c0.le, c1.le, c2.le⟩, fun hs ↦ ?_, fun hs ↦ ?_⟩
  · rw [show sheet false x = (x, s) by
      show (x, depth x) = (x, s)
      rw [← h0, abs_of_nonneg hs]]
    exact (toS_of_mem hp).symm
  · rw [show sheet true (-conj x) = (x, s) by
      show (-conj (-conj x), -depth (-conj x)) = (x, s)
      rw [mirror_mirror, depth_mirror, ← h0, abs_of_nonpos hs, neg_neg]]
    exact (toS_of_mem hp).symm

/-- The double is connected: each sheet is the image of a disc with two holes, and the two sheets
meet along the seams. -/
theorem connectedSpace_surface : ConnectedSpace Surface := by
  refine isConnected_iff_connectedSpace.1 ?_
  set D := {x : ℂ | ‖x‖ ≤ 9 / 2 ∧ 3 / 4 ≤ ‖x - -2‖ ∧ 3 / 4 ≤ ‖x - 2‖} with hDdef
  have hD : IsConnected D :=
    Complex.isConnected_perforatedDisc (by norm_num) (by norm_num)
  have hmem : ∀ x, x ∈ D ↔ 0 ≤ depth x := fun x ↦ by simp [hDdef, depth, le_min_iff]
  have hedge : ((9 / 2 : ℝ) : ℂ) ∈ D ∧ depth ((9 / 2 : ℝ) : ℂ) = 0 := by
    have h : depth ((9 / 2 : ℝ) : ℂ) = 0 := by
      have h0 : ‖((9 / 2 : ℝ) : ℂ) - 0‖ = 9 / 2 := by simp
      rw [depth, h0, sub_self, min_eq_left]
      refine le_min ?_ ?_
      · have := Complex.abs_re_le_norm (((9 / 2 : ℝ) : ℂ) - -2)
        norm_num at this ⊢
      · have := Complex.abs_re_le_norm (((9 / 2 : ℝ) : ℂ) - 2)
        norm_num at this ⊢
    exact ⟨(hmem _).2 h.ge, h⟩
  have hc : carrier = (fun x ↦ (x, depth x)) '' D ∪ (fun x ↦ (x, -depth x)) '' D := by
    ext ⟨x, t⟩
    simp only [carrier, mem_ofPred_eq, mem_union, mem_image, Prod.mk.injEq]
    constructor
    · intro h
      have hx : x ∈ D := (hmem x).2 (h ▸ abs_nonneg t)
      rcases le_total 0 t with ht | ht
      · exact Or.inl ⟨x, hx, rfl, by rw [← h, abs_of_nonneg ht]⟩
      · exact Or.inr ⟨x, hx, rfl, by rw [← h, abs_of_nonpos ht, neg_neg]⟩
    · rintro (⟨y, hy, rfl, rfl⟩ | ⟨y, hy, rfl, rfl⟩)
      · exact abs_of_nonneg ((hmem y).1 hy)
      · rw [abs_neg]; exact abs_of_nonneg ((hmem y).1 hy)
  rw [hc]
  exact IsConnected.union
    ⟨_, ⟨_, hedge.1, rfl⟩, _, hedge.1, Prod.ext rfl (show -depth _ = depth _ by rw [hedge.2, neg_zero])⟩
    (hD.image _ (continuous_id.prodMk continuous_depth).continuousOn)
    (hD.image _ (continuous_id.prodMk continuous_depth.neg).continuousOn)

/-- The pants decomposition of the double: no boundary curve, the three seams as interior curves,
and the two sheets as pairs of pants. The upper pair of pants meets the collar `k` along the
side `h = 1`, the lower one meets the collar `mirrorIndex k` along the side `h = -1`. -/
def genusTwo : ParametrizedPantsDecomposition 𝓘(ℝ, ℂ) Surface ∅ where
  d := 0
  s := 3
  isConnectedSurface := ⟨Complex.finrank_real_complex, inferInstance, connectedSpace_surface⟩
  annulus i p := toS (annulusMap i p)
  isEmbedding_annulus i := isEmbedding_toS (isCompact_univ.prod isCompact_Icc)
    (continuous_annulusMap i).continuousOn (injOn_annulusMap i) fun _ hp ↦ annulusMap_mem i hp
  disjoint_annulus i j hij := by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, e⟩
    have e1 := congrArg Prod.fst (toS_injOn (annulusMap_mem i hp) (annulusMap_mem j hq) e.symm)
    exact collarMap_ne i j hij (p.1, |p.2|) (q.1, |q.2|) ⟨mem_univ _, abs_mem_Icc' hp.2⟩
      ⟨mem_univ _, abs_mem_Icc' hq.2⟩ e1
  Pants := Bool
  finite_pants := inferInstanceAs (Finite Bool)
  leg b k := (if b then mirrorIndex k else k, !b)
  leg_injective := by
    have h : ∀ q q' : Bool × Fin 3, ((if q.1 then mirrorIndex q.2 else q.2), !q.1) =
        ((if q'.1 then mirrorIndex q'.2 else q'.2), !q'.1) → q = q' := by decide
    exact fun q q' e ↦ h q q' e
  exists_leg_bottom i :=
    ⟨fun _ ↦ Nat.zero_le _, fun _ ↦ ⟨true, mirrorIndex i, by revert i; decide⟩⟩
  exists_leg_top i := Or.inr ⟨false, i, rfl⟩
  inter_boundary i := by
    rw [boundary_eq_empty, inter_empty, eq_comm, image_eq_empty, eq_empty_iff_forall_notMem]
    rintro p ⟨-, ⟨-, h⟩ | ⟨-, h⟩⟩
    · exact Nat.not_lt_zero _ h
    · exact h.false true
  boundary_subset := by
    rw [boundary_eq_empty]
    exact empty_subset _
  subset_boundary := by
    rw [Finset.coe_empty]
    exact empty_subset _
  base_mem i _ _ h := by
    rw [Finset.coe_empty, inter_empty] at h
    exact absurd h not_nonempty_empty
  chart b z := toS (sheet b z)
  isEmbedding_chart b := isEmbedding_toS isCompact_pants (continuous_sheet b).continuousOn
    (injective_sheet b).injOn fun _ hz ↦ sheet_mem_of_pants b hz
  chart_boundary b k θ := by
    have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
    cases b
    · show toS (sheet false _) = toS (annulusMap k (_, if (!false) = true then 1 else -1))
      rw [collarMap_pinned k θ]
      show toS (collarMap k (_, 1), depth (collarMap k (_, 1))) =
        toS (collarMap k (_, |(1 : ℝ)|), halfWidth k * 1)
      rw [depth_collarMap k _ h1, abs_one]
      rfl
    · show toS (sheet true _) =
        toS (annulusMap (mirrorIndex k) (_, if (!true) = true then 1 else -1))
      rw [collarMap_pinned k θ]
      show toS (-conj (collarMap k (_, 1)), -depth (collarMap k (_, 1))) =
        toS (collarMap (mirrorIndex k) (_, |(-1 : ℝ)|), halfWidth (mirrorIndex k) * -1)
      rw [depth_collarMap k _ h1, mirror_collarMap, abs_neg, abs_one, halfWidth_mirrorIndex,
        ← Circle.exp_neg]
      have e : (if (k = 0 ↔ (!true) = true) then θ else -θ) =
          -(if (k = 0 ↔ true = true) then θ else -θ) := by
        by_cases hk : k = 0 <;> simp [hk]
      rw [e, mul_neg]
  inter_annulus b := by
    ext y
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hU⟩
      obtain ⟨i, ⟨w, h⟩, hp, e⟩ := mem_iUnion.1 hU
      have e' := congrArg Prod.fst
        (toS_injOn (annulusMap_mem i hp) (sheet_mem_of_pants b hx) e)
      have e1 : collarMap i (w, |h|) = (sheet b x).1 := e'
      have hm : (sheet b x).1 ∈ _root_.DehnThurston.pants := by
        cases b
        · exact hx
        · exact mirror_mem_pants hx
      have h1 : |h| = 1 := (collarMap_mem_pants_iff i w |h| (abs_mem_Icc' hp.2)).1 (e1 ▸ hm)
      rw [h1] at e1
      have hf := collarMap_one_mem_frontier i w
      rw [e1] at hf
      refine ⟨x, ?_, rfl⟩
      cases b
      · exact hf
      · have hf' : -conj x ∈ frontier _root_.DehnThurston.pants := hf
        obtain ⟨-, hn⟩ := (mem_frontier_pants _).1 hf'
        obtain ⟨a, b, c⟩ := norm_mirror x
        rw [a, b, c] at hn
        exact (mem_frontier_pants x).2 ⟨hx, by tauto⟩
    · rintro ⟨x, hx, rfl⟩
      have hP : x ∈ _root_.DehnThurston.pants := isClosed_pants.frontier_subset hx
      refine ⟨⟨x, hP, rfl⟩, ?_⟩
      obtain ⟨i, w, e⟩ := exists_collarMap_of_mem_frontier hx
      have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
      have hd : depth x = halfWidth i * 1 := by rw [← e, depth_collarMap i w h1]
      cases b
      · refine mem_iUnion.2 ⟨i, (w, 1), ⟨mem_univ _, by norm_num⟩, ?_⟩
        show toS (collarMap i (w, |(1 : ℝ)|), halfWidth i * 1) = toS (x, depth x)
        rw [abs_one, e, hd]
      · refine mem_iUnion.2 ⟨mirrorIndex i, (w⁻¹, -1), ⟨mem_univ _, by norm_num⟩, ?_⟩
        show toS (collarMap (mirrorIndex i) (w⁻¹, |(-1 : ℝ)|), halfWidth (mirrorIndex i) * -1) =
          toS (-conj x, -depth x)
        rw [abs_neg, abs_one, ← mirror_collarMap, e, hd, halfWidth_mirrorIndex, mul_neg]
  disjoint_chart b b' hbb' := by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨x', hx', e⟩
    have hx0 := quarter_le_depth (interior_subset hx)
    have hx0' := quarter_le_depth hx'
    have e2 := congrArg Prod.snd (toS_injOn (sheet_mem_of_pants b' hx')
      (sheet_mem_of_pants b (interior_subset hx)) e)
    cases b <;> cases b'
    · exact hbb' rfl
    · have e3 : -depth x' = depth x := e2
      linarith
    · have e3 : depth x' = -depth x := e2
      linarith
    · exact hbb' rfl
  cover := by
    refine eq_univ_of_forall fun y ↦ ?_
    rcases surface_cases y with ⟨i, w, hh, e⟩ | ⟨hP, h1, h2⟩
    · exact Or.inl (mem_iUnion.2 ⟨i, (w, _), ⟨mem_univ _, hh⟩, e.symm⟩)
    · rcases le_total 0 y.1.2 with hs | hs
      · exact Or.inr (mem_iUnion.2 ⟨false, y.1.1, hP, (h1 hs).symm⟩)
      · exact Or.inr (mem_iUnion.2 ⟨true, -conj y.1.1, mirror_mem_pants hP, (h2 hs).symm⟩)

end DehnThurston.GenusTwo
