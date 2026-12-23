/-
The loop that runs twice around the torus, and its two resolutions.
-/
import Canon.Lemmas.MarkedSurface.CircleDiagram
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The loop that runs twice around the torus

On the torus `Circle × Circle` a point `q` has the two angles `x = arg q.1` and `y = arg q.2` in
`(-π, π]`.  The set `|y| = min |x| 2` is a closed curve that runs twice around the first factor
and crosses itself once, at the point `(1, 1)`: near this point it is the pair of diagonals
`|y| = |x|`, and for `|x| ≥ 2` it consists of the two arcs `y = ±2`.  Replacing the diagonals
inside the square `|x|, |y| ≤ 1` by the upper and lower side of the square gives two parallel
loops, the graphs `y = ±max (min |x| 2) 1`; replacing them by the left and right side gives a
single loop, which bounds a disc.

* `MarkedSurface.torusGraph c`: the graph `q.2 = exp (i c(q.1))` of a function on the circle.
  For a continuous function it is a loop ambient isotopic to `Circle × {1}`
  (`MarkedSurface.ambientIsotopic_torusGraph`, by the shear `MarkedSurface.torusShear`).
* `MarkedSurface.torusDouble`, `MarkedSurface.torusDoubleParallel`,
  `MarkedSurface.torusDoubleKink`, `MarkedSurface.torusDoubleDisc`: the loop that runs twice
  around, its two resolutions, and the disc that the second resolution bounds.
* `MarkedSurface.torusDouble_eq`, `MarkedSurface.torusDoubleParallel_eq`: the loop that runs
  twice around is the union of two graphs that meet in `(1, 1)`, and the two parallel loops
  are two disjoint graphs.
* `MarkedSurface.isResolution_torusDouble`, `MarkedSurface.isDisk_torusDoubleDisc`.
-/

open Topology Set

namespace MarkedSurface

/-- The graph of the map `a ↦ exp (i c(a))` from the circle to the circle: a subset of the
torus that meets each circle `{a} × Circle` once. -/
def torusGraph (c : Circle → ℝ) : Set (Circle × Circle) := {q | q.2 = Circle.exp (c q.1)}

/-- The angle `min |x| 2` at the point of the circle with angle `x ∈ (-π, π]`. -/
noncomputable def cutAngle (a : Circle) : ℝ := min |(a : ℂ).arg| 2

/-- The angle `max (min |x| 2) 1` at the point of the circle with angle `x ∈ (-π, π]`. -/
noncomputable def clampAngle (a : Circle) : ℝ := max (cutAngle a) 1

/-- The loop that runs twice around the first factor of the torus: in the angles `x` and `y` of
the two factors, the set `|y| = min |x| 2`.  It crosses itself once, at the point `(1, 1)`. -/
def torusDouble : Set (Circle × Circle) := {q | |(q.2 : ℂ).arg| = cutAngle q.1}

/-- Two parallel loops of the torus: in the angles `x` and `y` of the two factors, the set
`|y| = max (min |x| 2) 1`. -/
def torusDoubleParallel : Set (Circle × Circle) := {q | |(q.2 : ℂ).arg| = clampAngle q.1}

/-- A loop of the torus that bounds a disc: in the angles `x` and `y` of the two factors, the
part `|x| ≥ 1` of the set `|y| = min |x| 2` and the two segments `|x| = 1`, `|y| ≤ 1`. -/
def torusDoubleKink : Set (Circle × Circle) :=
  {q | (1 ≤ |(q.1 : ℂ).arg| ∧ |(q.2 : ℂ).arg| = cutAngle q.1) ∨
    (|(q.1 : ℂ).arg| = 1 ∧ |(q.2 : ℂ).arg| ≤ 1)}

/-- The closed disc of the torus bounded by `torusDoubleKink`: in the angles `x` and `y` of the
two factors, the set `|x| ≥ 1`, `|y| ≤ min |x| 2`. -/
def torusDoubleDisc : Set (Circle × Circle) :=
  {q | 1 ≤ |(q.1 : ℂ).arg| ∧ |(q.2 : ℂ).arg| ≤ cutAngle q.1}

/-! ### Graphs -/

/-- The shear of the torus that turns the second factor, over the point `a` of the first factor,
by the angle `c a`. -/
noncomputable def torusShear (c : Circle → ℝ) (hc : Continuous c) :
    Circle × Circle ≃ₜ Circle × Circle where
  toFun q := (q.1, q.2 * Circle.exp (c q.1))
  invFun q := (q.1, q.2 * Circle.exp (-c q.1))
  left_inv q := by
    refine Prod.ext rfl ?_
    change q.2 * Circle.exp (c q.1) * Circle.exp (-c q.1) = q.2
    rw [mul_assoc, ← Circle.exp_add, add_neg_cancel, Circle.exp_zero, mul_one]
  right_inv q := by
    refine Prod.ext rfl ?_
    change q.2 * Circle.exp (-c q.1) * Circle.exp (c q.1) = q.2
    rw [mul_assoc, ← Circle.exp_add, neg_add_cancel, Circle.exp_zero, mul_one]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The shear by `c` moves the graph of `c₀` onto the graph of `c₀ + c`. -/
theorem image_torusShear_torusGraph (c : Circle → ℝ) (hc : Continuous c) (c₀ : Circle → ℝ) :
    torusShear c hc '' torusGraph c₀ = torusGraph fun a => c₀ a + c a := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    have hp' : p.2 = Circle.exp (c₀ p.1) := hp
    change p.2 * Circle.exp (c p.1) = Circle.exp (c₀ p.1 + c p.1)
    rw [Circle.exp_add, hp']
  · intro hq
    have hq' : q.2 = Circle.exp (c₀ q.1 + c q.1) := hq
    refine ⟨(q.1, q.2 * Circle.exp (-c q.1)), ?_, ?_⟩
    · change q.2 * Circle.exp (-c q.1) = Circle.exp (c₀ q.1)
      rw [hq', ← Circle.exp_add, add_neg_cancel_right]
    · refine Prod.ext rfl ?_
      change q.2 * Circle.exp (-c q.1) * Circle.exp (c q.1) = q.2
      rw [mul_assoc, ← Circle.exp_add, neg_add_cancel, Circle.exp_zero, mul_one]

/-- The graph of the zero function is the loop `Circle × {1}`. -/
theorem torusGraph_zero : torusGraph (fun _ => 0) = {q : Circle × Circle | q.2 = 1} := by
  ext q
  change q.2 = Circle.exp 0 ↔ q.2 = 1
  rw [Circle.exp_zero]

/-- The graph of a continuous function is closed. -/
theorem isClosed_torusGraph {c : Circle → ℝ} (hc : Continuous c) : IsClosed (torusGraph c) := by
  exact isClosed_eq continuous_snd (Circle.exp.continuous.comp (hc.comp continuous_fst))

/-- The graphs of two continuous functions are ambient isotopic: turn the second factor of the
torus by the difference of the two functions. -/
theorem ambientIsotopic_torusGraph {c c' : Circle → ℝ} (hc : Continuous c)
    (hc' : Continuous c') :
    AmbientIsotopic (∅ : Set (Circle × Circle)) (torusGraph c) (torusGraph c') := by
  refine ⟨fun t => torusShear (fun a => (t : ℝ) * (c' a - c a)) (by fun_prop), ?_, ?_,
    fun _ x hx => absurd hx (Set.notMem_empty x), ?_⟩
  · change Continuous fun x : unitInterval × (Circle × Circle) =>
      (x.2.1, x.2.2 * Circle.exp ((x.1 : ℝ) * (c' x.2.1 - c x.2.1)))
    fun_prop
  · ext x
    · rfl
    · change ((x.2 * Circle.exp (((0 : unitInterval) : ℝ) * (c' x.1 - c x.1)) : Circle) : ℂ) = x.2
      rw [Set.Icc.coe_zero, zero_mul, Circle.exp_zero, mul_one]
  · rw [image_torusShear_torusGraph]
    congr 1
    funext a
    rw [Set.Icc.coe_one]
    ring

/-- The graph of a continuous function is a curve diagram of the torus without marked
points. -/
theorem isCurveDiagram_torusGraph {c : Circle → ℝ} (hc : Continuous c) :
    IsCurveDiagram (∅ : Set (Circle × Circle)) (torusGraph c) := by
  have h := (isIrreducible_torus_loop.1).image (torusShear c hc)
  rw [← torusGraph_zero, image_torusShear_torusGraph, Set.image_empty] at h
  simpa only [zero_add] using h

/-- At each of its points the graph of a continuous function is a line in a planar chart. -/
theorem planarAt_torusGraph {c : Circle → ℝ} (hc : Continuous c) {p : Circle × Circle}
    (hp : p ∈ torusGraph c) : PlanarAt (torusGraph c) p {z : ℂ | z.im = 0} := by
  have hp' : p.2 = Circle.exp (c p.1) := hp
  have h1 : (torusShear c hc).symm p ∈ {q : Circle × Circle | q.2 = 1} := by
    change p.2 * Circle.exp (-c p.1) = 1
    rw [hp', ← Circle.exp_add, add_neg_cancel, Circle.exp_zero]
  have h := (planarAt_torus_loop h1).image (torusShear c hc)
  rw [← torusGraph_zero, image_torusShear_torusGraph, Homeomorph.apply_symm_apply] at h
  simpa only [zero_add] using h

/-! ### The angles and the two pairs of graphs -/

/-- On the circle the absolute value of the angle is the arc cosine of the real part. -/
theorem abs_arg_eq_arccos_re (a : Circle) : |(a : ℂ).arg| = Real.arccos (a : ℂ).re := by
  have hn : ‖(a : ℂ)‖ = 1 := Circle.norm_coe a
  have h0 : (a : ℂ) ≠ 0 := Circle.coe_ne_zero a
  rcases le_or_gt 0 (a : ℂ).im with h | h
  · rw [Complex.arg_of_im_nonneg_of_ne_zero h h0, hn, div_one,
      abs_of_nonneg (Real.arccos_nonneg _)]
  · rw [Complex.arg_of_im_neg h, hn, div_one, abs_neg, abs_of_nonneg (Real.arccos_nonneg _)]

/-- The absolute value of the angle is a continuous function on the circle. -/
theorem continuous_abs_arg : Continuous fun a : Circle => |(a : ℂ).arg| := by
  have h : (fun a : Circle => |(a : ℂ).arg|) = fun a : Circle => Real.arccos (a : ℂ).re :=
    funext abs_arg_eq_arccos_re
  rw [h]
  exact Real.continuous_arccos.comp (Complex.continuous_re.comp continuous_subtype_val)

/-- The function `cutAngle` is continuous. -/
theorem continuous_cutAngle : Continuous cutAngle :=
  continuous_abs_arg.min continuous_const

/-- The function `clampAngle` is continuous. -/
theorem continuous_clampAngle : Continuous clampAngle :=
  continuous_cutAngle.max continuous_const

/-- The function `cutAngle` has nonnegative values. -/
theorem cutAngle_nonneg (a : Circle) : 0 ≤ cutAngle a :=
  le_min (abs_nonneg _) zero_le_two

/-- The function `cutAngle` has values below `π`. -/
theorem cutAngle_lt_pi (a : Circle) : cutAngle a < Real.pi :=
  (min_le_right _ _).trans_lt (by linarith [Real.pi_gt_three])

/-- The function `clampAngle` has values at least `1`. -/
theorem one_le_clampAngle (a : Circle) : 1 ≤ clampAngle a :=
  le_max_right _ _

/-- The function `clampAngle` has values below `π`. -/
theorem clampAngle_lt_pi (a : Circle) : clampAngle a < Real.pi :=
  max_lt (cutAngle_lt_pi a) (by linarith [Real.pi_gt_three])

/-- A point of the circle has angle `t` or `-t`, for `0 ≤ t < π`, exactly if it is `exp (i t)`
or `exp (-i t)`. -/
theorem abs_arg_eq_iff {b : Circle} {t : ℝ} (h0 : 0 ≤ t) (ht : t < Real.pi) :
    |(b : ℂ).arg| = t ↔ b = Circle.exp t ∨ b = Circle.exp (-t) := by
  constructor
  · intro h
    rcases (abs_eq h0).1 h with h | h
    · exact Or.inl (by rw [← h, Circle.exp_arg])
    · exact Or.inr (by rw [← h, Circle.exp_arg])
  · rintro (rfl | rfl)
    · rw [Circle.arg_exp (by linarith) ht.le, abs_of_nonneg h0]
    · rw [Circle.arg_exp (by linarith) (by linarith), abs_neg, abs_of_nonneg h0]

/-- For `0 ≤ t < π` the points `exp (i t)` and `exp (-i t)` of the circle agree only if
`t = 0`. -/
theorem eq_zero_of_exp_eq_exp_neg {t : ℝ} (h0 : 0 ≤ t) (ht : t < Real.pi)
    (h : Circle.exp t = Circle.exp (-t)) : t = 0 := by
  have h' : ((Circle.exp t : Circle) : ℂ).arg = ((Circle.exp (-t) : Circle) : ℂ).arg := by
    rw [h]
  rw [Circle.arg_exp (by linarith) ht.le, Circle.arg_exp (by linarith) (by linarith)] at h'
  linarith

/-- The loop that runs twice around the torus is the union of the graphs of `cutAngle` and of
`-cutAngle`. -/
theorem torusDouble_eq :
    torusDouble = torusGraph cutAngle ∪ torusGraph fun a => -cutAngle a := by
  ext q
  exact abs_arg_eq_iff (cutAngle_nonneg q.1) (cutAngle_lt_pi q.1)

/-- The graphs of `cutAngle` and of `-cutAngle` meet only in the point `(1, 1)`. -/
theorem torusGraph_cutAngle_inter :
    torusGraph cutAngle ∩ torusGraph (fun a => -cutAngle a) = {(1, 1)} := by
  ext q
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : q.2 = Circle.exp (cutAngle q.1) := h1
    have h2' : q.2 = Circle.exp (-cutAngle q.1) := h2
    have ht : cutAngle q.1 = 0 :=
      eq_zero_of_exp_eq_exp_neg (cutAngle_nonneg q.1) (cutAngle_lt_pi q.1) (h1'.symm.trans h2')
    have ha : |((q.1 : Circle) : ℂ).arg| = 0 := by
      have h := ht
      unfold cutAngle at h
      rcases min_choice |((q.1 : Circle) : ℂ).arg| 2 with h' | h'
      · rw [← h', h]
      · rw [h'] at h
        norm_num at h
    have hq1 : q.1 = 1 := by
      rcases (abs_arg_eq_iff le_rfl Real.pi_pos).1 ha with h | h
      · rw [h, Circle.exp_zero]
      · rw [h, neg_zero, Circle.exp_zero]
    have hq2 : q.2 = 1 := by rw [h1', ht, Circle.exp_zero]
    exact Set.mem_singleton_iff.2 (Prod.ext hq1 hq2)
  · intro h
    rw [Set.mem_singleton_iff.1 h]
    have hc : cutAngle 1 = 0 := by simp [cutAngle]
    constructor
    · change (1 : Circle) = Circle.exp (cutAngle 1)
      rw [hc, Circle.exp_zero]
    · change (1 : Circle) = Circle.exp (-cutAngle 1)
      rw [hc, neg_zero, Circle.exp_zero]

/-- The two parallel loops are the graphs of `clampAngle` and of `-clampAngle`. -/
theorem torusDoubleParallel_eq :
    torusDoubleParallel = torusGraph clampAngle ∪ torusGraph fun a => -clampAngle a := by
  ext q
  exact abs_arg_eq_iff (zero_le_one.trans (one_le_clampAngle q.1)) (clampAngle_lt_pi q.1)

/-- The graphs of `clampAngle` and of `-clampAngle` are disjoint. -/
theorem disjoint_torusGraph_clampAngle :
    Disjoint (torusGraph clampAngle) (torusGraph fun a => -clampAngle a) := by
  refine Set.disjoint_left.2 fun q h1 h2 => ?_
  have h1' : q.2 = Circle.exp (clampAngle q.1) := h1
  have h2' : q.2 = Circle.exp (-clampAngle q.1) := h2
  have ht : clampAngle q.1 = 0 :=
    eq_zero_of_exp_eq_exp_neg (zero_le_one.trans (one_le_clampAngle q.1))
      (clampAngle_lt_pi q.1) (h1'.symm.trans h2')
  linarith [one_le_clampAngle q.1]

/-! ### The resolutions -/

/-- On the arc of the circle of the angles of absolute value less than `2` the angle is a chart. -/
theorem exists_arcChart : ∃ c : OpenPartialHomeomorph Circle ℝ,
    c.source = {z : Circle | |(z : ℂ).arg| < 2} ∧ c.target = Ioo (-2) 2 ∧
      ∀ z : Circle, c z = (z : ℂ).arg := by
  have h2 : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  exact ⟨(OpenPartialHomeomorph.ofContinuousOpen
    { toFun := Circle.exp
      invFun := fun z => (z : ℂ).arg
      source := Ioo (-2) 2
      target := {z : Circle | |(z : ℂ).arg| < 2}
      map_source' := fun x hx => by
        change |(Circle.exp x : ℂ).arg| < 2
        rw [Circle.arg_exp (by linarith [hx.1]) (by linarith [hx.2])]
        exact abs_lt.2 hx
      map_target' := fun z hz => abs_lt.1 hz
      left_inv' := fun x hx => Circle.arg_exp (by linarith [hx.1]) (by linarith [hx.2])
      right_inv' := fun z _ => Circle.exp_arg z }
    Circle.exp.continuous.continuousOn isLocalHomeomorph_circleExp.isOpenMap isOpen_Ioo).symm,
    rfl, rfl, fun _ => rfl⟩

/-- The loop that runs twice around the torus is resolved at its crossing `(1, 1)` into the two
parallel loops and the loop that bounds a disc: in the chart that sends a point with angles
`x` and `y`, for `|x|, |y| < 2`, to `(x + i y) (1 - i) / 2`, these are the two smoothings of the
cross. -/
theorem isResolution_torusDouble :
    IsResolution (∅ : Set (Circle × Circle)) torusDouble (1, 1) torusDoubleParallel
      torusDoubleKink := by
  obtain ⟨c, hcs, hct, hc⟩ := exists_arcChart
  have hne : ((1 - Complex.I) / 2 : ℂ) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    norm_num at this
  set e : OpenPartialHomeomorph (Circle × Circle) ℂ :=
    ((c.prod c).transHomeomorph Complex.equivRealProdCLM.symm.toHomeomorph).transHomeomorph
      (Homeomorph.mulLeft₀ _ hne) with he
  have hsrc : ∀ q : Circle × Circle,
      q ∈ e.source ↔ |(q.1 : ℂ).arg| < 2 ∧ |(q.2 : ℂ).arg| < 2 := fun q => by
    change q ∈ c.source ×ˢ c.source ↔ _
    rw [hcs]
    rfl
  have hre : ∀ q : Circle × Circle, (e q).re = ((q.1 : ℂ).arg + (q.2 : ℂ).arg) / 2 :=
    fun q => by
      change ((1 - Complex.I) / 2 * Complex.equivRealProdCLM.symm (c q.1, c q.2)).re = _
      rw [hc, hc, Complex.equivRealProdCLM_symm_apply]
      simp
      ring
  have him : ∀ q : Circle × Circle, (e q).im = ((q.2 : ℂ).arg - (q.1 : ℂ).arg) / 2 :=
    fun q => by
      change ((1 - Complex.I) / 2 * Complex.equivRealProdCLM.symm (c q.1, c q.2)).im = _
      rw [hc, hc, Complex.equivRealProdCLM_symm_apply]
      simp
      ring
  have hinv : ((1 - Complex.I) / 2 : ℂ)⁻¹ = 1 + Complex.I :=
    inv_eq_of_mul_eq_one_right (by linear_combination (-1 / 2 : ℂ) * Complex.I_sq)
  have htgt : ∀ w : ℂ, w ∈ e.target ↔ |w.re - w.im| < 2 ∧ |w.re + w.im| < 2 := fun w => by
    have h1 : ((1 + Complex.I) * w).re = w.re - w.im := by simp
    have h2 : ((1 + Complex.I) * w).im = w.re + w.im := by
      simp
      ring
    change Complex.equivRealProdCLM (((1 - Complex.I) / 2)⁻¹ * w) ∈ c.target ×ˢ c.target ↔ _
    rw [hinv, hct]
    change ((1 + Complex.I) * w).re ∈ Ioo (-2 : ℝ) 2 ∧
      ((1 + Complex.I) * w).im ∈ Ioo (-2 : ℝ) 2 ↔ _
    rw [h1, h2, abs_lt, abs_lt]
    rfl
  refine ⟨e, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hsrc]
    simp
  · change (1 - Complex.I) / 2 * Complex.equivRealProdCLM.symm (c 1, c 1) = 0
    rw [hc, Complex.equivRealProdCLM_symm_apply]
    simp
  · intro w hw
    rw [htgt]
    have hw' : |w.re| + |w.im| ≤ 1 := hw
    exact ⟨lt_of_le_of_lt ((abs_sub _ _).trans hw') one_lt_two,
      lt_of_le_of_lt ((abs_add_le _ _).trans hw') one_lt_two⟩
  · exact fun x hx => hx.2.elim
  · rw [image_inter_source_eq_iff]
    intro q hq
    rw [hsrc] at hq
    change _ ↔ (e q).re = 0 ∨ (e q).im = 0
    rw [hre, him, half_add_eq_zero_or_half_sub_eq_zero_iff]
    simp only [torusDouble, cutAngle, mem_ofPred_eq]
    generalize |(q.1 : ℂ).arg| = a at *
    generalize |(q.2 : ℂ).arg| = b at *
    clear * - hq
    grind
  · rw [image_inter_source_eq_iff]
    intro q hq
    rw [hsrc] at hq
    change _ ↔ (1 ≤ |(e q).re| + |(e q).im| ∧ ((e q).re = 0 ∨ (e q).im = 0)) ∨
      (|(e q).re| + |(e q).im| = 1 ∧ 0 ≤ 1 * ((e q).re * (e q).im))
    rw [hre, him, half_add_eq_zero_or_half_sub_eq_zero_iff, abs_half_add_add_abs_half_sub,
      one_mul, half_add_mul_half_sub_nonneg_iff]
    simp only [torusDoubleParallel, clampAngle, cutAngle, mem_ofPred_eq]
    generalize |(q.1 : ℂ).arg| = a at *
    generalize |(q.2 : ℂ).arg| = b at *
    clear * - hq
    grind
  · rw [image_inter_source_eq_iff]
    intro q hq
    rw [hsrc] at hq
    change _ ↔ (1 ≤ |(e q).re| + |(e q).im| ∧ ((e q).re = 0 ∨ (e q).im = 0)) ∨
      (|(e q).re| + |(e q).im| = 1 ∧ 0 ≤ -1 * ((e q).re * (e q).im))
    rw [hre, him, half_add_eq_zero_or_half_sub_eq_zero_iff, abs_half_add_add_abs_half_sub,
      half_add_mul_half_sub_nonpos_iff]
    simp only [torusDoubleKink, cutAngle, mem_ofPred_eq]
    generalize |(q.1 : ℂ).arg| = a at *
    generalize |(q.2 : ℂ).arg| = b at *
    clear * - hq
    grind
  · ext q
    simp only [torusDouble, torusDoubleParallel, clampAngle, cutAngle, mem_sdiff, hsrc,
      mem_ofPred_eq]
    generalize |(q.1 : ℂ).arg| = a
    generalize |(q.2 : ℂ).arg| = b
    clear * - a b
    grind
  · ext q
    simp only [torusDouble, torusDoubleKink, cutAngle, mem_sdiff, hsrc, mem_ofPred_eq]
    generalize |(q.1 : ℂ).arg| = a
    generalize |(q.2 : ℂ).arg| = b
    clear * - a b
    grind

/-! ### The disc bounded by the kink -/

/-- A map that is continuous and injective on a closed disc carries it, with its boundary
circle, to a closed disc of a Hausdorff space. -/
theorem IsDisk.image_of_injOn {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] {B C : Set X} (hD : IsDisk B C) {ψ : X → Y} (hψ : ContinuousOn ψ B)
    (hinj : InjOn ψ B) : IsDisk (ψ '' B) (ψ '' C) := by
  obtain ⟨f, hf, rfl, rfl⟩ := hD
  have : CompactSpace (Metric.closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
  have hc : Continuous (ψ ∘ f) := hψ.comp_continuous hf.continuous fun x => mem_range_self x
  have hi : Function.Injective (ψ ∘ f) := fun x y h =>
    hf.injective (hinj (mem_range_self x) (mem_range_self y) h)
  exact ⟨ψ ∘ f, (hc.isClosedEmbedding hi).isEmbedding, range_comp ψ f, image_comp ψ f _⟩

/-- The point `exp (i (x + π))` of the circle, for `|x| < π`, has an angle of absolute value
`π - |x|`. -/
theorem abs_arg_exp_add_pi {x : ℝ} (h1 : -Real.pi < x) (h2 : x < Real.pi) :
    |(Circle.exp (x + Real.pi) : ℂ).arg| = Real.pi - |x| := by
  rcases le_or_gt x 0 with h | h
  · rw [Circle.arg_exp (by linarith) (by linarith), abs_of_nonneg (by linarith),
      abs_of_nonpos h]
    ring
  · have h3 : Circle.exp (x + Real.pi) = Circle.exp (x - Real.pi) := by
      rw [← Circle.exp_sub_two_pi]
      congr 1
      ring
    rw [h3, Circle.arg_exp (by linarith) (by linarith), abs_of_nonpos (by linarith),
      abs_of_pos h]
    ring

/-- Every point of the circle is `exp (i (x + π))` for some `x` such that `π - |x|` is the
absolute value of its angle. -/
theorem exists_exp_add_pi (a : Circle) :
    ∃ x : ℝ, Circle.exp (x + Real.pi) = a ∧ Real.pi - |x| = |(a : ℂ).arg| := by
  have h1 := Complex.neg_pi_lt_arg (a : ℂ)
  have h2 := Complex.arg_le_pi (a : ℂ)
  rcases lt_or_ge 0 (a : ℂ).arg with h | h
  · refine ⟨(a : ℂ).arg - Real.pi, ?_, ?_⟩
    · rw [sub_add_cancel, Circle.exp_arg]
    · rw [abs_of_nonpos (by linarith), abs_of_pos h]
      ring
  · refine ⟨(a : ℂ).arg + Real.pi, ?_, ?_⟩
    · rw [show (a : ℂ).arg + Real.pi + Real.pi = (a : ℂ).arg + 2 * Real.pi by ring,
        Circle.exp_add_two_pi, Circle.exp_arg]
    · rw [abs_of_nonneg (by linarith), abs_of_nonpos h]
      ring

/-- The angles of the image of a point `x + i y` of the strip `|x| ≤ π - 1`, `|y| ≤ 2` under
the map `x + i y ↦ (exp (i (x + π)), exp (i y))` to the torus. -/
theorem arg_kinkMap {z : ℂ} (hx : |z.re| ≤ Real.pi - 1) (hy : |z.im| ≤ 2) :
    |(Circle.exp (z.re + Real.pi) : ℂ).arg| = Real.pi - |z.re| ∧
      (Circle.exp z.im : ℂ).arg = z.im := by
  have hpi := Real.pi_gt_three
  have h1 := abs_le.mp hx
  have h2 := abs_le.mp hy
  exact ⟨abs_arg_exp_add_pi (by linarith) (by linarith),
    Circle.arg_exp (by linarith) (by linarith)⟩

/-- Every point of the torus whose first angle is at least one in absolute value is the image
of a point `x + i y` with `|x| ≤ π - 1` under the map `x + i y ↦ (exp (i (x + π)), exp (i y))`,
where `π - |x|` is the absolute value of its first angle and `y` is its second angle. -/
theorem exists_kinkMap_eq {q : Circle × Circle} (hq : 1 ≤ |(q.1 : ℂ).arg|) :
    ∃ z : ℂ, |z.re| ≤ Real.pi - 1 ∧ Real.pi - |z.re| = |(q.1 : ℂ).arg| ∧
      z.im = (q.2 : ℂ).arg ∧ (Circle.exp (z.re + Real.pi), Circle.exp z.im) = q := by
  obtain ⟨x, hx1, hx2⟩ := exists_exp_add_pi q.1
  refine ⟨⟨x, (q.2 : ℂ).arg⟩, by linarith, hx2, rfl, ?_⟩
  exact Prod.ext hx1 (Circle.exp_arg q.2)

/-- The height `max (min (π - |x|) 2) 1` of the plane model of the disc is `min (π - |x|) 2`
over the points `x` with `|x| ≤ π - 1`. -/
theorem max_min_pi_sub_abs {x : ℝ} (hx : |x| ≤ Real.pi - 1) :
    max (min (Real.pi - |x|) 2) 1 = min (Real.pi - |x|) 2 :=
  max_eq_left (le_min (by linarith) one_le_two)

/-- The map `x + i y ↦ (exp (i (x + π)), exp (i y))` carries the region `|x| ≤ π - 1`,
`|y| ≤ max (min (π - |x|) 2) 1` of the plane onto the disc of the torus bounded by the kink. -/
theorem image_graphRegion_eq_torusDoubleDisc :
    (fun z : ℂ => (Circle.exp (z.re + Real.pi), Circle.exp z.im)) ''
        graphRegion (-(Real.pi - 1)) (Real.pi - 1) (fun x => max (min (Real.pi - |x|) 2) 1) =
      torusDoubleDisc := by
  ext q
  simp only [mem_image, graphRegion, torusDoubleDisc, mem_ofPred_eq, mem_Icc, cutAngle]
  constructor
  · rintro ⟨z, ⟨hz1, hz2⟩, rfl⟩
    have hx : |z.re| ≤ Real.pi - 1 := abs_le.mpr hz1
    rw [max_min_pi_sub_abs hx] at hz2
    obtain ⟨h1, h2⟩ := arg_kinkMap hx (hz2.trans (min_le_right _ _))
    rw [h1, h2]
    exact ⟨by linarith, hz2⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨z, hz1, hz2, hz3, rfl⟩ := exists_kinkMap_eq h1
    refine ⟨z, ⟨abs_le.mp hz1, ?_⟩, rfl⟩
    rw [max_min_pi_sub_abs hz1, hz2, hz3]
    exact h2

/-- The map `x + i y ↦ (exp (i (x + π)), exp (i y))` carries the boundary curve of the region
`|x| ≤ π - 1`, `|y| ≤ max (min (π - |x|) 2) 1` of the plane onto the kink. -/
theorem image_graphCurve_eq_torusDoubleKink :
    (fun z : ℂ => (Circle.exp (z.re + Real.pi), Circle.exp z.im)) ''
        graphCurve (-(Real.pi - 1)) (Real.pi - 1) (fun x => max (min (Real.pi - |x|) 2) 1) =
      torusDoubleKink := by
  ext q
  simp only [mem_image, graphCurve, torusDoubleKink, mem_ofPred_eq, mem_Icc, cutAngle,
    mem_union]
  constructor
  · rintro ⟨z, ⟨hz1, hz2⟩ | ⟨hz1, hz2⟩, rfl⟩
    · have hx : |z.re| ≤ Real.pi - 1 := abs_le.mpr hz1
      rw [max_min_pi_sub_abs hx] at hz2
      obtain ⟨h1, h2⟩ := arg_kinkMap hx (hz2.le.trans (min_le_right _ _))
      rw [h1, h2]
      exact Or.inl ⟨by linarith, hz2⟩
    · have hx : |z.re| = Real.pi - 1 := by
        have hpi := Real.pi_gt_three
        rcases hz1 with h | h
        · rw [h, abs_neg, abs_of_nonneg (by linarith)]
        · rw [h, abs_of_nonneg (by linarith)]
      rw [max_min_pi_sub_abs hx.le, hx] at hz2
      have hy : |z.im| ≤ 1 := hz2.trans (min_le_left _ _ |>.trans (by linarith))
      obtain ⟨h1, h2⟩ := arg_kinkMap hx.le (hy.trans one_le_two)
      rw [h1, h2]
      exact Or.inr ⟨by linarith, hy⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · obtain ⟨z, hz1, hz2, hz3, rfl⟩ := exists_kinkMap_eq h1
      refine ⟨z, Or.inl ⟨abs_le.mp hz1, ?_⟩, rfl⟩
      rw [max_min_pi_sub_abs hz1, hz2, hz3]
      exact h2
    · obtain ⟨z, hz1, hz2, hz3, rfl⟩ := exists_kinkMap_eq h1.ge
      refine ⟨z, Or.inr ⟨?_, ?_⟩, rfl⟩
      · have hx : |z.re| = Real.pi - 1 := by linarith
        have hpi := Real.pi_gt_three
        rcases abs_choice z.re with h | h
        · exact Or.inr (by linarith)
        · exact Or.inl (by linarith)
      · rw [max_min_pi_sub_abs hz1, hz2, hz3, h1]
        exact h2.trans (le_min le_rfl one_le_two)

/-- The map `x + i y ↦ (exp (i (x + π)), exp (i y))` is injective on the region `|x| ≤ π - 1`,
`|y| ≤ max (min (π - |x|) 2) 1` of the plane. -/
theorem injOn_kinkMap :
    InjOn (fun z : ℂ => (Circle.exp (z.re + Real.pi), Circle.exp z.im))
      (graphRegion (-(Real.pi - 1)) (Real.pi - 1) fun x => max (min (Real.pi - |x|) 2) 1) := by
  have hpi := Real.pi_gt_three
  have key : ∀ z ∈ graphRegion (-(Real.pi - 1)) (Real.pi - 1)
      (fun x => max (min (Real.pi - |x|) 2) 1),
      z.re + Real.pi ∈ Icc 1 (2 * Real.pi - 1) ∧ z.im ∈ Icc (-2 : ℝ) 2 := by
    rintro z ⟨⟨hz1, hz2⟩, hz3⟩
    beta_reduce at hz3
    rw [max_min_pi_sub_abs (abs_le.mpr ⟨hz1, hz2⟩)] at hz3
    have h := abs_le.mp (hz3.trans (min_le_right _ _))
    exact ⟨⟨by linarith, by linarith⟩, h⟩
  intro z hz w hw h
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  have h3 := Circle.exp_injOn_Icc (a := 1) (b := 2 * Real.pi - 1) (by linarith) (key z hz).1
    (key w hw).1 h1
  have h4 := Circle.exp_injOn_Icc (a := -2) (b := 2) (by linarith) (key z hz).2 (key w hw).2 h2
  exact Complex.ext (by linarith) h4

/-- The second resolution of the loop that runs twice around the torus bounds a disc. -/
theorem isDisk_torusDoubleDisc : IsDisk torusDoubleDisc torusDoubleKink := by
  have hpi := Real.pi_gt_three
  have hm : Continuous fun x : ℝ => max (min (Real.pi - |x|) 2) 1 := by fun_prop
  have hD := isDisk_graphRegion hm (fun x => lt_of_lt_of_le one_pos (le_max_right _ _))
    (a := -(Real.pi - 1)) (b := Real.pi - 1) (by linarith)
  have hψ : Continuous fun z : ℂ => (Circle.exp (z.re + Real.pi), Circle.exp z.im) := by
    fun_prop
  have h := hD.image_of_injOn hψ.continuousOn injOn_kinkMap
  rwa [image_graphRegion_eq_torusDoubleDisc, image_graphCurve_eq_torusDoubleKink] at h

end MarkedSurface
