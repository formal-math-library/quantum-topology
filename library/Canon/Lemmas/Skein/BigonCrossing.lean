/-
A crossing of two arcs of the bigon and its two smoothings.
-/
import Canon.Lemmas.Skein.BigonRibbons
import Canon.Lemmas.Skein.BigonCharts
import Canon.Skein.Bigon
import Canon.Lemmas.Skein.MarkedHalfPlane
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# A skein triple in the bigon

This file constructs three stated tangles of the thickened strip `[0, 1] × ℝ`, each consisting of
two ribbons with the same four ends, which form a skein triple
(`Skein.StatedTangle.IsSkeinTriple`): a crossing of two arcs joining the two edges, and its two
smoothings.  The coordinate ball is `(u, v, z) ↦ ((sigmoid (u - v), u + v), z)`; it carries the
two coordinate axes of the plane to the graphs `x = sigmoid y` and `x = sigmoid (-y)`, which
cross over the point `(1 / 2, 0)`.  The curves are written with the function `Skein.Bigon.xi`, a
sigmoid cut off so as to reach the two edges.

In the crossing, the upper ribbon runs from the point `(0, -8)` of the left edge to the point
`(1, 8)` of the right edge and the lower ribbon from `(0, 8)` to `(1, -8)`; the ends of the upper
ribbon are at the height `1` and those of the lower ribbon at the height `-1`.  The
`0`-smoothing consists of two arcs returning to the edge they start from, the `∞`-smoothing of
two arcs crossing the strip.

## Main definitions and statements

* `Skein.Bigon.xi`: the cut-off sigmoid.
* `Skein.Bigon.isRibbonFamily_xi`: a criterion for ribbons over curves written with `xi`.
* `Skein.Bigon.crossTangle`, `Skein.Bigon.zeroTangle`, `Skein.Bigon.inftyTangle`: the crossing
  and its two smoothings.
* `Skein.Bigon.isSkeinTriple_crossTangle`: they form a skein triple.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

namespace Bigon

open HalfPlaneCrossing (param param_zero param_one param_mem_Icc param_injective exists_param_eq
  contDiff_param hasDerivAt_param smoothAbs_of_ge smoothAbs_of_le_neg hill_of_ge hill_of_le_neg
  mk_mem_standardBall)

/-! ### The cut-off sigmoid -/

/-- The cut-off sigmoid: a smooth function with values in `[0, 1]` which is `0` exactly on
`(-∞, -8]`, is `1` exactly on `[8, ∞)`, is strictly increasing in between and coincides with the
sigmoid function on `[-7, 7]`. -/
def xi (w : ℝ) : ℝ :=
  1 - Real.smoothTransition (8 - w) * (1 - Real.sigmoid w * Real.smoothTransition (w + 8))

/-- The cut-off sigmoid is smooth. -/
theorem contDiff_xi : ContDiff ℝ ∞ xi := by
  have h1 : ContDiff ℝ ∞ Real.sigmoid := contDiff_sigmoid.of_le le_top
  have h2 : ContDiff ℝ ∞ fun w : ℝ => Real.smoothTransition (8 - w) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)
  have h3 : ContDiff ℝ ∞ fun w : ℝ => Real.smoothTransition (w + 8) :=
    Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)
  exact contDiff_const.sub (h2.mul (contDiff_const.sub (h1.mul h3)))

/-- Left of `7` the cut-off sigmoid is the sigmoid times a cutoff. -/
theorem xi_of_le {w : ℝ} (h : w ≤ 7) :
    xi w = Real.sigmoid w * Real.smoothTransition (w + 8) := by
  rw [xi, Real.smoothTransition.one_of_one_le (x := 8 - w) (by linarith)]
  ring

/-- Right of `-7` the cut-off sigmoid is `1` minus the reflected sigmoid times a cutoff. -/
theorem xi_of_ge {w : ℝ} (h : -7 ≤ w) :
    xi w = 1 - Real.sigmoid (-w) * Real.smoothTransition (8 - w) := by
  rw [xi, Real.smoothTransition.one_of_one_le (x := w + 8) (by linarith), Real.sigmoid_neg]
  ring

/-- On `[-7, 7]` the cut-off sigmoid is the sigmoid. -/
theorem xi_of_abs_le {w : ℝ} (h : |w| ≤ 7) : xi w = Real.sigmoid w := by
  rw [xi_of_le (abs_le.1 h).2,
    Real.smoothTransition.one_of_one_le (x := w + 8) (by linarith [(abs_le.1 h).1]), mul_one]

/-- The cut-off sigmoid is symmetric about the point `(0, 1 / 2)`. -/
theorem xi_neg (w : ℝ) : xi (-w) = 1 - xi w := by
  rcases le_or_gt w 7 with h | h
  · rw [xi_of_le h, xi_of_ge (by linarith), neg_neg]
    congr 2
    ring_nf
  · rw [xi_of_ge (w := w) (by linarith), xi_of_le (w := -w) (by linarith)]
    ring_nf

/-- The cut-off sigmoid is nonnegative. -/
theorem xi_nonneg (w : ℝ) : 0 ≤ xi w := by
  have h1 := Real.smoothTransition.nonneg (8 - w)
  have h2 := Real.smoothTransition.le_one (8 - w)
  have h3 := mul_nonneg (Real.sigmoid_nonneg w) (Real.smoothTransition.nonneg (w + 8))
  have h4 : Real.sigmoid w * Real.smoothTransition (w + 8) ≤ 1 :=
    mul_le_one₀ (Real.sigmoid_le_one w) (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)
  rw [xi]
  nlinarith

/-- The cut-off sigmoid is at most `1`. -/
theorem xi_le_one (w : ℝ) : xi w ≤ 1 := by
  have h := xi_nonneg (-w)
  rw [xi_neg] at h
  linarith

/-- The cut-off sigmoid vanishes exactly on `(-∞, -8]`. -/
theorem xi_eq_zero_iff {w : ℝ} : xi w = 0 ↔ w ≤ -8 := by
  constructor
  · intro h
    by_contra hw
    rw [not_le] at hw
    rcases le_or_gt w 7 with h7 | h7
    · rw [xi_of_le h7] at h
      rcases mul_eq_zero.1 h with h | h
      · exact (Real.sigmoid_pos w).ne' h
      · exact (Real.smoothTransition.pos_of_pos (x := w + 8) (by linarith)).ne' h
    · rw [xi_of_ge (by linarith)] at h
      have h1 : Real.sigmoid (-w) * Real.smoothTransition (8 - w) < 1 := by
        have := Real.sigmoid_lt_one (-w)
        have := Real.sigmoid_pos (-w)
        have := Real.smoothTransition.le_one (8 - w)
        have := Real.smoothTransition.nonneg (8 - w)
        nlinarith
      linarith
  · intro h
    rw [xi_of_le (by linarith), Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]

/-- The cut-off sigmoid takes the value `1` exactly on `[8, ∞)`. -/
theorem xi_eq_one_iff {w : ℝ} : xi w = 1 ↔ 8 ≤ w := by
  have h := xi_eq_zero_iff (w := -w)
  rw [xi_neg] at h
  constructor
  · intro hw
    linarith [h.1 (by linarith)]
  · intro hw
    linarith [h.2 (by linarith)]

/-- The value of the cut-off sigmoid at `0`. -/
theorem xi_zero : xi 0 = 1 / 2 := by
  rw [xi_of_abs_le (by norm_num), Real.sigmoid_zero]
  norm_num

/-- The cut-off sigmoid is strictly increasing on `[-8, 8]`. -/
theorem xi_lt_xi {a b : ℝ} (ha : -8 ≤ a) (hab : a < b) (hb : b ≤ 8) : xi a < xi b := by
  have key : ∀ {a b : ℝ}, -8 ≤ a → a < b → b ≤ 7 → xi a < xi b := by
    intro a b ha hab hb
    rw [xi_of_le (by linarith), xi_of_le hb]
    have h1 : Real.smoothTransition (a + 8) ≤ Real.smoothTransition (b + 8) :=
      Real.smoothTransition.monotone (by linarith)
    have h2 : 0 < Real.smoothTransition (b + 8) :=
      Real.smoothTransition.pos_of_pos (by linarith)
    have h3 := Real.sigmoid_lt hab
    have h4 := Real.sigmoid_pos a
    nlinarith
  rcases le_or_gt b 7 with h7 | h7
  · exact key ha hab h7
  · rcases le_or_gt (-7) a with h7' | h7'
    · have h := key (a := -b) (b := -a) (by linarith) (by linarith) (by linarith)
      rw [xi_neg, xi_neg] at h
      linarith
    · have h1 := key (a := a) (b := 0) ha (by linarith) (by norm_num)
      have h2 := key (a := -b) (b := 0) (by linarith) (by linarith) (by norm_num)
      rw [xi_neg] at h2
      rw [xi_zero] at h1 h2
      linarith

/-- The cut-off sigmoid is injective on `[-8, 8]`. -/
theorem xi_injOn : InjOn xi (Icc (-8 : ℝ) 8) := by
  intro a ha b hb h
  rcases lt_trichotomy a b with hab | hab | hab
  · exact absurd h (xi_lt_xi ha.1 hab hb.2).ne
  · exact hab
  · exact absurd h (xi_lt_xi hb.1 hab ha.2).ne'

/-- The cut-off sigmoid is less than `1 / 2` at negative arguments. -/
theorem xi_lt_half {a : ℝ} (h : a < 0) : xi a < 1 / 2 := by
  rcases le_or_gt a (-8) with h8 | h8
  · rw [xi_eq_zero_iff.2 h8]
    norm_num
  · rw [← xi_zero]
    exact xi_lt_xi h8.le h (by norm_num)

/-- The cut-off sigmoid is greater than `1 / 2` at positive arguments. -/
theorem half_lt_xi {a : ℝ} (h : 0 < a) : 1 / 2 < xi a := by
  have h1 := xi_lt_half (a := -a) (by linarith)
  rw [xi_neg] at h1
  linarith

/-- On `(-7, 7)` the cut-off sigmoid has the derivative of the sigmoid. -/
theorem hasDerivAt_xi {w : ℝ} (h : |w| < 7) :
    HasDerivAt xi (Real.sigmoid w * (1 - Real.sigmoid w)) w := by
  refine (Real.hasDerivAt_sigmoid w).congr_of_eventuallyEq ?_
  have hopen : IsOpen {v : ℝ | |v| < 7} := isOpen_lt continuous_abs continuous_const
  filter_upwards [hopen.mem_nhds h] with v hv
  exact xi_of_abs_le (le_of_lt hv)

/-- The rounded absolute value is at least `8` exactly outside `(-8, 8)`. -/
theorem eight_le_smoothAbs_iff {s : ℝ} : 8 ≤ smoothAbs s ↔ 8 ≤ |s| := by
  constructor
  · intro h
    by_contra hs
    rw [not_le] at hs
    rcases le_or_gt (3 / 2) |s| with h1 | h1
    · rw [smoothAbs_eq_abs_of_le h1] at h
      linarith
    · have := smoothAbs_le s
      linarith
  · intro h
    exact h.trans (abs_le_smoothAbs s)

/-! ### Ribbons over curves written with the cut-off sigmoid -/

/-- The ribbon of half-width `1 / 4` standing vertically over the curve `s ↦ (xi (M s), W s)`,
`-8 ≤ s ≤ 8`, of the strip, with its middle line at the height `G s`. -/
def ribbon (M W G : ℝ → ℝ) : Set ((Icc (0 : ℝ) 1 × ℝ) × ℝ) :=
  {q | ∃ s ∈ Icc (-8 : ℝ) 8, (q.1.1 : ℝ) = xi (M s) ∧ q.1.2 = W s ∧ |q.2 - G s| ≤ 1 / 4}

/-- An end segment: the vertical segment of half-length `1 / 4` over the point `(x, y)` of the
strip, centred at the height `h`. -/
def endSeg (x y h : ℝ) : Set ((Icc (0 : ℝ) 1 × ℝ) × ℝ) :=
  {q | (q.1.1 : ℝ) = x ∧ q.1.2 = y ∧ |q.2 - h| ≤ 1 / 4}

section Family

variable {m : ℕ} {M W G : Fin m → ℝ → ℝ}

/-- **Ribbons over curves written with the cut-off sigmoid.**  Let the curves
`s ↦ (xi (M j s), W j s)`, `-8 ≤ s ≤ 8`, with the height functions `G j`, be such that `M j`
leaves the interval `(-8, 8)` exactly at the two end points, that at each point either `M j` has
nonzero derivative and its value in `(-7, 7)` or `W j` has nonzero derivative, that where two
curves cross, or one crosses itself, the heights differ by more than `1 / 2`, and that the
heights of two distinct end points on the same edge differ by more than `1 / 2`.  Then the
curves, read in the parameter `t ∈ [0, 1]`, are the middle lines of the ribbons of a tangle. -/
theorem isRibbonFamily_xi (hM : ∀ j, ContDiff ℝ ∞ (M j)) (hW : ∀ j, ContDiff ℝ ∞ (W j))
    (hG : ∀ j, ContDiff ℝ ∞ (G j))
    (hb : ∀ j, ∀ s ∈ Icc (-8 : ℝ) 8, (M j s ≤ -8 ∨ 8 ≤ M j s) ↔ (s = -8 ∨ s = 8))
    (hvel : ∀ j, ∀ s ∈ Icc (-8 : ℝ) 8,
      (|M j s| < 7 ∧ deriv (M j) s ≠ 0) ∨ deriv (W j) s ≠ 0)
    (hsep : ∀ j j', ∀ s ∈ Icc (-8 : ℝ) 8, ∀ s' ∈ Icc (-8 : ℝ) 8, xi (M j s) = xi (M j' s') →
      W j s = W j' s' → (j = j' ∧ s = s') ∨ 1 / 2 < |G j s - G j' s'|)
    (hend : ∀ j j', ∀ s ∈ ({-8, 8} : Set ℝ), ∀ s' ∈ ({-8, 8} : Set ℝ),
      xi (M j s) = xi (M j' s') → (j = j' ∧ s = s') ∨ 1 / 2 < |G j s - G j' s'|) :
    IsRibbonFamily (fun j t => xi (M j (param (-8) 8 t))) (fun j t => W j (param (-8) 8 t))
      (fun j t => G j (param (-8) 8 t)) := by
  have h88 : (-8 : ℝ) < 8 := by norm_num
  have hp := contDiff_param (-8) 8
  have hpar : ∀ t : ℝ, param (-8) 8 t = -8 + 16 * t := fun t => by
    unfold param
    ring
  refine ⟨fun j => ((contDiff_xi.comp (hM j)).comp hp).contDiffOn,
    fun j => ((hW j).comp hp).contDiffOn, fun j => ((hG j).comp hp).contDiffOn,
    fun j t _ => ⟨xi_nonneg _, xi_le_one _⟩, ?_, ?_, ?_, ?_⟩
  · intro j t ht
    rw [xi_eq_zero_iff, xi_eq_one_iff, hb j _ (param_mem_Icc h88.le ht), hpar]
    constructor
    · rintro (h | h)
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    · rintro (rfl | rfl)
      · exact Or.inl (by ring)
      · exact Or.inr (by ring)
  · intro j t ht
    have hpd := hasDerivAt_param (-8) 8 t
    rcases hvel j _ (param_mem_Icc h88.le ht) with ⟨h7, hd⟩ | hd
    · left
      have hMd : HasDerivAt (M j) (deriv (M j) (param (-8) 8 t)) (param (-8) 8 t) :=
        (((hM j).differentiable (by simp)) _).hasDerivAt
      have h1 : HasDerivAt (xi ∘ (M j ∘ param (-8) 8))
          (Real.sigmoid (M j (param (-8) 8 t)) * (1 - Real.sigmoid (M j (param (-8) 8 t))) *
            (deriv (M j) (param (-8) 8 t) * (8 - -8))) t :=
        (hasDerivAt_xi h7).comp t (hMd.comp t hpd)
      refine ⟨_, ?_, h1.hasDerivWithinAt⟩
      have h2 := Real.sigmoid_pos (M j (param (-8) 8 t))
      have h3 := Real.sigmoid_lt_one (M j (param (-8) 8 t))
      exact mul_ne_zero (mul_ne_zero h2.ne' (by linarith)) (mul_ne_zero hd (by norm_num))
    · right
      have hWd : HasDerivAt (W j) (deriv (W j) (param (-8) 8 t)) (param (-8) 8 t) :=
        (((hW j).differentiable (by simp)) _).hasDerivAt
      have h1 : HasDerivAt (fun t => W j (param (-8) 8 t))
          (deriv (W j) (param (-8) 8 t) * (8 - -8)) t := hWd.comp t hpd
      exact ⟨_, mul_ne_zero hd (by norm_num), h1.hasDerivWithinAt⟩
  · intro j j' t ht t' ht' e0 e1
    rcases hsep j j' _ (param_mem_Icc h88.le ht) _ (param_mem_Icc h88.le ht') e0 e1
      with ⟨rfl, h⟩ | h
    · exact Or.inl ⟨rfl, param_injective h88 h⟩
    · exact Or.inr h
  · intro j j' t ht t' ht' e0
    have hw : ∀ t ∈ ({0, 1} : Set ℝ), param (-8) 8 t ∈ ({-8, 8} : Set ℝ) := by
      rintro t (rfl | rfl)
      · exact Or.inl (param_zero _ _)
      · exact Or.inr (param_one _ _)
    rcases hend j j' _ (hw t ht) _ (hw t' ht') e0 with ⟨rfl, h⟩ | h
    · exact Or.inl ⟨rfl, param_injective h88 h⟩
    · exact Or.inr h

variable {L : Type*}
  (h : IsRibbonFamily (fun j t => xi (M j (param (-8) 8 t))) (fun j t => W j (param (-8) 8 t))
    (fun j t => G j (param (-8) 8 t)))
  (σ : Fin m → Bool → L)

/-- The points of a tangle of ribbons over curves written with the cut-off sigmoid. -/
theorem mem_ribbonTangle_xi (q : (Icc (0 : ℝ) 1 × ℝ) × ℝ) :
    q ∈ (ribbonTangle _ _ _ h σ).1.1 ↔ ∃ j, q ∈ ribbon (M j) (W j) (G j) := by
  have h88 : (-8 : ℝ) < 8 := by norm_num
  rw [mem_ribbonTangle_bands]
  refine exists_congr fun j => ?_
  constructor
  · rintro ⟨t, ht, e⟩
    exact ⟨_, param_mem_Icc h88.le ht, e⟩
  · rintro ⟨s, hs, e⟩
    obtain ⟨t, ht, rfl⟩ := exists_param_eq h88 hs
    exact ⟨t, ht, e⟩

/-- The ends with the label `l` of a tangle of ribbons over curves written with the cut-off
sigmoid. -/
theorem mem_ribbonTangle_xi_ends (l : L) (q : (Icc (0 : ℝ) 1 × ℝ) × ℝ) :
    q ∈ (ribbonTangle _ _ _ h σ).1.2 l ↔
      ∃ j, (σ j false = l ∧ q ∈ endSeg (xi (M j (-8))) (W j (-8)) (G j (-8))) ∨
        (σ j true = l ∧ q ∈ endSeg (xi (M j 8)) (W j 8) (G j 8)) := by
  rw [mem_ribbonTangle_ends]
  simp only [param_zero, param_one]
  rfl

end Family

/-! ### The coordinate ball -/

/-- A chart of the open strip by the plane: the point `(u, v)` goes to
`(sigmoid (u - v), u + v)`.  It carries the first coordinate axis to the graph `x = sigmoid y`
and the second to the graph `x = sigmoid (-y)`. -/
def crossChart (p : ℝ × ℝ) : Icc (0 : ℝ) 1 × ℝ :=
  (projIcc 0 1 zero_le_one (Real.sigmoid (p.1 - p.2)), p.1 + p.2)

/-- The first coordinate of a point of the chart. -/
theorem crossChart_fst_coe (p : ℝ × ℝ) : ((crossChart p).1 : ℝ) = Real.sigmoid (p.1 - p.2) := by
  rw [crossChart, projIcc_of_mem zero_le_one ⟨Real.sigmoid_nonneg _, Real.sigmoid_le_one _⟩]

/-- The second coordinate of a point of the chart. -/
theorem crossChart_snd (p : ℝ × ℝ) : (crossChart p).2 = p.1 + p.2 := rfl

/-- The sigmoid as a smooth map from the line to the segment `[0, 1]`. -/
theorem contMDiff_projIcc_sigmoid :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 1) ∞ (fun t : ℝ => projIcc (0 : ℝ) 1 zero_le_one (Real.sigmoid t)) :=
  contMDiffOn_projIcc.comp_contMDiff (contDiff_sigmoid.of_le le_top).contMDiff
    fun t => ⟨Real.sigmoid_nonneg t, Real.sigmoid_le_one t⟩

/-- The chart is smooth. -/
theorem contMDiff_crossChart :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) ∞ crossChart := by
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × ℝ => p.1 - p.2) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact (contDiff_fst.sub contDiff_snd).contMDiff
  have h2 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × ℝ => p.1 + p.2) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact (contDiff_fst.add contDiff_snd).contMDiff
  exact (contMDiff_projIcc_sigmoid.comp h1).prodMk h2

/-- The chart preserves orientation. -/
theorem preserves_crossChart :
    (Manifold3.realLine.prod Manifold3.realLine).Preserves orientation crossChart := by
  have h1 : Manifold3.realLine.Preserves (Manifold.Orientation.icc 0 1)
      (fun t : ℝ => projIcc (0 : ℝ) 1 zero_le_one (Real.sigmoid t)) :=
    preserves_projIcc_comp (contDiff_sigmoid.of_le le_top)
      (fun t => ⟨Real.sigmoid_pos t, Real.sigmoid_lt_one t⟩) (fun t => by
        rw [Real.deriv_sigmoid]
        exact mul_pos (Real.sigmoid_pos t) (by linarith [Real.sigmoid_lt_one t]))
  have hd1 : MDifferentiable 𝓘(ℝ, ℝ) (𝓡∂ 1)
      (fun t : ℝ => projIcc (0 : ℝ) 1 zero_le_one (Real.sigmoid t)) :=
    contMDiff_projIcc_sigmoid.mdifferentiable (by simp)
  have h2 : (Manifold3.realLine.prod Manifold3.realLine).Preserves orientation
      (Prod.map (fun t : ℝ => projIcc (0 : ℝ) 1 zero_le_one (Real.sigmoid t)) (id : ℝ → ℝ)) :=
    Manifold.Orientation.Preserves.prodMap h1
      (fun t => Manifold.Orientation.preservesAt_id Manifold3.realLine t) hd1 mdifferentiable_id
  have h3 := preserves_plane_linear (a := 1) (b := -1) (c := 1) (d := 1) (by norm_num)
  have hG : MDifferentiable (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))
      (fun q : ℝ × ℝ => (1 * q.1 + -1 * q.2, 1 * q.1 + 1 * q.2)) := fun q =>
    (Manifold.hasMFDerivAt_plane (Manifold.hasFDerivAt_plane_linear 1 (-1) 1 1 q)).mdifferentiableAt
  have he : crossChart = Prod.map (fun t : ℝ => projIcc (0 : ℝ) 1 zero_le_one (Real.sigmoid t))
      (id : ℝ → ℝ) ∘ fun q : ℝ × ℝ => (1 * q.1 + -1 * q.2, 1 * q.1 + 1 * q.2) := by
    funext q
    simp only [crossChart, Function.comp_apply, Prod.map_apply, id_eq, one_mul, neg_mul]
    rfl
  rw [he]
  intro q
  exact Manifold.Orientation.PreservesAt.comp (h2 _) (h3 q)
    ((hd1 _).prodMap' mdifferentiableAt_id) (hG q)

/-- The chart is injective. -/
theorem injective_crossChart : Function.Injective crossChart := by
  intro p q h
  have h1 : Real.sigmoid (p.1 - p.2) = Real.sigmoid (q.1 - q.2) := by
    rw [← crossChart_fst_coe, ← crossChart_fst_coe, h]
  have h2 : p.1 + p.2 = q.1 + q.2 := congrArg Prod.snd h
  have h3 := Real.sigmoid_injective h1
  exact Prod.ext (by linarith) (by linarith)

/-- An oriented coordinate ball of the thickened strip: the point `(u, v, z)` of `ℝ³` goes to
the point over `(sigmoid (u - v), u + v)` at the height `z`. -/
def crossBall (p : EuclideanSpace ℝ (Fin 3)) : (Icc (0 : ℝ) 1 × ℝ) × ℝ :=
  (crossChart (p 0, p 1), p 2)

/-- The map `crossBall` parametrises an oriented coordinate ball of the thickened strip. -/
theorem isOrientedBall_crossBall :
    IsOrientedBall (thickenedOrientation orientation) crossBall :=
  isOrientedBall_planeChart contMDiff_crossChart preserves_crossChart injective_crossChart.injOn

/-- The first coordinate of a point of the coordinate ball. -/
theorem crossBall_fst_coe (p : EuclideanSpace ℝ (Fin 3)) :
    ((crossBall p).1.1 : ℝ) = Real.sigmoid (p 0 - p 1) :=
  crossChart_fst_coe _

/-- The second coordinate of a point of the coordinate ball. -/
theorem crossBall_fst_snd (p : EuclideanSpace ℝ (Fin 3)) : (crossBall p).1.2 = p 0 + p 1 := rfl

/-- The height of a point of the coordinate ball. -/
theorem crossBall_snd (p : EuclideanSpace ℝ (Fin 3)) : (crossBall p).2 = p 2 := rfl

/-- A point of the thickened strip over `(sigmoid (u - v), u + v)` with `|u| ≤ 3`, `|v| ≤ 3` at a
height of absolute value at most `3` lies in the image of the standard ball. -/
theorem mem_image_crossBall {q : (Icc (0 : ℝ) 1 × ℝ) × ℝ} {u v : ℝ} (hu : |u| ≤ 3)
    (hv : |v| ≤ 3) (hz : |q.2| ≤ 3) (h0 : (q.1.1 : ℝ) = Real.sigmoid (u - v))
    (h1 : q.1.2 = u + v) : q ∈ crossBall '' standardBall := by
  refine ⟨!₂[u, v, q.2], mk_mem_standardBall hu hv hz, ?_⟩
  refine Prod.ext (Prod.ext (Subtype.ext ?_) ?_) ?_
  · rw [crossBall_fst_coe, h0]
    simp
  · rw [crossBall_fst_snd, h1]
    simp
  · rw [crossBall_snd]
    simp

/-- If the points of the coordinate ball lying on `T` are those of the picture `P`, then `T`
meets the image of the standard ball in the image of `P`. -/
theorem inter_image_crossBall {T : Set ((Icc (0 : ℝ) 1 × ℝ) × ℝ)}
    {P : Set (EuclideanSpace ℝ (Fin 3))}
    (h : ∀ p ∈ standardBall, crossBall p ∈ T ↔ p ∈ P) :
    T ∩ crossBall '' standardBall = crossBall '' (P ∩ standardBall) := by
  ext x
  constructor
  · rintro ⟨hx, p, hp, rfl⟩
    exact ⟨p, ⟨(h p hp).1 hx, hp⟩, rfl⟩
  · rintro ⟨p, ⟨hpP, hp⟩, rfl⟩
    exact ⟨(h p hp).2 hpP, p, hp, rfl⟩

/-! ### The heights near the ends -/

/-- The rise of the heights near the two ends of a strand: `0` on `[-6, 6]` and `1` outside
`(-7, 7)`. -/
def rise (s : ℝ) : ℝ :=
  Real.smoothTransition (s - 6) + Real.smoothTransition (-s - 6)

/-- The odd rise: `0` on `[-6, 6]`, equal to `1` on `[7, ∞)` and to `-1` on `(-∞, -7]`. -/
def orise (s : ℝ) : ℝ :=
  Real.smoothTransition (s - 6) - Real.smoothTransition (-s - 6)

/-- The rise is smooth. -/
theorem contDiff_rise : ContDiff ℝ ∞ rise :=
  (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)).add
    (Real.smoothTransition.contDiff.comp (contDiff_neg.sub contDiff_const))

/-- The odd rise is smooth. -/
theorem contDiff_orise : ContDiff ℝ ∞ orise :=
  (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)).sub
    (Real.smoothTransition.contDiff.comp (contDiff_neg.sub contDiff_const))

/-- Right of `-6` the odd rise is the rise. -/
theorem orise_eq_rise {s : ℝ} (h : -6 ≤ s) : orise s = rise s := by
  rw [orise, rise, Real.smoothTransition.zero_of_nonpos (x := -s - 6) (by linarith)]
  ring

/-- Left of `6` the odd rise is the opposite of the rise. -/
theorem orise_eq_neg_rise {s : ℝ} (h : s ≤ 6) : orise s = -rise s := by
  rw [orise, rise, Real.smoothTransition.zero_of_nonpos (x := s - 6) (by linarith)]
  ring

/-- The rise vanishes on `[-6, 6]`. -/
theorem rise_of_abs_le {s : ℝ} (h : |s| ≤ 6) : rise s = 0 := by
  rw [rise, Real.smoothTransition.zero_of_nonpos (x := s - 6) (by linarith [(abs_le.1 h).2]),
    Real.smoothTransition.zero_of_nonpos (x := -s - 6) (by linarith [(abs_le.1 h).1]), add_zero]

/-- The odd rise vanishes on `[-6, 6]`. -/
theorem orise_of_abs_le {s : ℝ} (h : |s| ≤ 6) : orise s = 0 := by
  rw [orise_eq_rise (abs_le.1 h).1, rise_of_abs_le h]

/-- The rise is even. -/
theorem rise_neg (s : ℝ) : rise (-s) = rise s := by
  rw [rise, rise, neg_neg, add_comm]

/-- The odd rise is odd. -/
theorem orise_neg (s : ℝ) : orise (-s) = -orise s := by
  rw [orise, orise, neg_neg]
  ring

/-- The rise is `1` at `8`. -/
theorem rise_eight : rise 8 = 1 := by
  rw [rise, Real.smoothTransition.one_of_one_le (by norm_num),
    Real.smoothTransition.zero_of_nonpos (by norm_num), add_zero]

/-- The rise is `1` at `-8`. -/
theorem rise_neg_eight : rise (-8) = 1 := by
  rw [rise_neg, rise_eight]

/-- The odd rise is `1` at `8`. -/
theorem orise_eight : orise 8 = 1 := by
  rw [orise_eq_rise (by norm_num), rise_eight]

/-- The odd rise is `-1` at `-8`. -/
theorem orise_neg_eight : orise (-8) = -1 := by
  rw [orise_neg, orise_eight]

/-- The cut-off sigmoid vanishes at `-8`. -/
theorem xi_neg_eight : xi (-8) = 0 :=
  xi_eq_zero_iff.2 le_rfl

/-- The cut-off sigmoid is `1` at `8`. -/
theorem xi_eight : xi 8 = 1 :=
  xi_eq_one_iff.2 le_rfl

/-- A point of `[-8, 8]` has absolute value at least `8` exactly if it is an end point. -/
theorem eight_le_abs_iff {s : ℝ} (hs : s ∈ Icc (-8 : ℝ) 8) : 8 ≤ |s| ↔ s = -8 ∨ s = 8 := by
  rw [le_abs]
  constructor
  · rintro (h | h)
    · exact Or.inr (le_antisymm hs.2 h)
    · exact Or.inl (by linarith [hs.1])
  · rintro (rfl | rfl)
    · exact Or.inr (by norm_num)
    · exact Or.inl le_rfl

/-! ### The six ribbons -/

/-- The upper ribbon of the crossing: it stands over the graph `x = xi y`, `-8 ≤ y ≤ 8`, at the
heights `hill y + rise y`. -/
def strandOver : Set ((Icc (0 : ℝ) 1 × ℝ) × ℝ) :=
  ribbon (fun s => s) (fun s => s) (fun s => hill s + rise s)

/-- The lower ribbon of the crossing: it stands over the graph `x = xi (-y)`, `-8 ≤ y ≤ 8`, at
the heights `-hill y - rise y`. -/
def strandUnder : Set ((Icc (0 : ℝ) 1 × ℝ) × ℝ) :=
  ribbon (fun s => s) (fun s => -s) (fun s => -hill s - rise s)

/-- The left ribbon of the `0`-smoothing: it stands over the graph `x = xi (-smoothAbs y)`,
`-8 ≤ y ≤ 8`, which leaves the left edge and returns to it, at the heights `-orise y`. -/
def zeroLeft : Set ((Icc (0 : ℝ) 1 × ℝ) × ℝ) :=
  ribbon (fun s => -smoothAbs s) (fun s => s) (fun s => -orise s)

/-- The right ribbon of the `0`-smoothing: it stands over the graph `x = xi (smoothAbs y)`,
`-8 ≤ y ≤ 8`, which leaves the right edge and returns to it, at the heights `orise y`. -/
def zeroRight : Set ((Icc (0 : ℝ) 1 × ℝ) × ℝ) :=
  ribbon (fun s => smoothAbs s) (fun s => s) (fun s => orise s)

/-- The lower ribbon of the `∞`-smoothing: it stands over the curve `s ↦ (xi s, -smoothAbs s)`,
`-8 ≤ s ≤ 8`, which crosses the strip, at the heights `-orise s`. -/
def inftyLower : Set ((Icc (0 : ℝ) 1 × ℝ) × ℝ) :=
  ribbon (fun s => s) (fun s => -smoothAbs s) (fun s => -orise s)

/-- The upper ribbon of the `∞`-smoothing: it stands over the curve `s ↦ (xi s, smoothAbs s)`,
`-8 ≤ s ≤ 8`, which crosses the strip, at the heights `orise s`. -/
def inftyUpper : Set ((Icc (0 : ℝ) 1 × ℝ) × ℝ) :=
  ribbon (fun s => s) (fun s => smoothAbs s) (fun s => orise s)

/-- The two ribbons of the crossing form a tangle: the lower ribbon first, the upper ribbon
second. -/
theorem isRibbonFamily_cross :
    IsRibbonFamily (fun (j : Fin 2) t => xi ((![fun s => s, fun s => s] : Fin 2 → ℝ → ℝ) j
        (param (-8) 8 t)))
      (fun j t => (![fun s => -s, fun s => s] : Fin 2 → ℝ → ℝ) j (param (-8) 8 t))
      (fun j t => (![fun s => -hill s - rise s, fun s => hill s + rise s] : Fin 2 → ℝ → ℝ) j
        (param (-8) 8 t)) := by
  have hg : ∀ s ∈ ({-8, 8} : Set ℝ), hill s + rise s = 1 := by
    rintro s (rfl | rfl)
    · rw [hill_of_one_le (by norm_num), rise_neg_eight, zero_add]
    · rw [hill_of_one_le (by norm_num), rise_eight, zero_add]
  have h8 : ∀ s ∈ ({-8, 8} : Set ℝ), s ∈ Icc (-8 : ℝ) 8 := by
    rintro s (rfl | rfl) <;> constructor <;> norm_num
  have hcross : ∀ s ∈ Icc (-8 : ℝ) 8, ∀ s' ∈ Icc (-8 : ℝ) 8, xi s = xi s' → -s = s' →
      1 / 2 < |-hill s - rise s - (hill s' + rise s')| := by
    intro s hs s' hs' e0 e1
    have h0 : s = 0 := by
      have h1 : xi s = xi 0 := by
        rw [← e1, xi_neg] at e0
        rw [xi_zero]
        linarith
      exact xi_injOn hs ⟨by norm_num, by norm_num⟩ h1
    rw [← e1, h0, neg_zero, hill_zero, rise_of_abs_le (by norm_num)]
    norm_num
  refine isRibbonFamily_xi ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [Fin.forall_fin_two]
    exact ⟨contDiff_id, contDiff_id⟩
  · rw [Fin.forall_fin_two]
    exact ⟨contDiff_neg, contDiff_id⟩
  · rw [Fin.forall_fin_two]
    exact ⟨contDiff_hill.neg.sub contDiff_rise, contDiff_hill.add contDiff_rise⟩
  · have key : ∀ s ∈ Icc (-8 : ℝ) 8, (s ≤ -8 ∨ 8 ≤ s) ↔ (s = -8 ∨ s = 8) := by
      intro s hs
      constructor
      · rintro (h | h)
        · exact Or.inl (le_antisymm h hs.1)
        · exact Or.inr (le_antisymm hs.2 h)
      · rintro (rfl | rfl)
        · exact Or.inl le_rfl
        · exact Or.inr le_rfl
    rw [Fin.forall_fin_two]
    exact ⟨key, key⟩
  · rw [Fin.forall_fin_two]
    refine ⟨fun s _ => Or.inr ?_, fun s _ => Or.inr ?_⟩
    · simp
    · simp
  · intro j j' s hs s' hs' e0 e1
    fin_cases j <;> fin_cases j'
    · exact Or.inl ⟨rfl, neg_injective e1⟩
    · exact Or.inr (hcross s hs s' hs' e0 e1)
    · right
      rw [abs_sub_comm]
      exact hcross s' hs' s hs e0.symm e1.symm
    · exact Or.inl ⟨rfl, e1⟩
  · intro j j' s hs s' hs' e0
    have hG := hg s hs
    have hG' := hg s' hs'
    fin_cases j <;> fin_cases j'
    · exact Or.inl ⟨rfl, xi_injOn (h8 s hs) (h8 s' hs') e0⟩
    · right
      change 1 / 2 < |-hill s - rise s - (hill s' + rise s')|
      rw [show -hill s - rise s - (hill s' + rise s') = -(hill s + rise s) - (hill s' + rise s')
        by ring, hG, hG']
      norm_num
    · right
      change 1 / 2 < |hill s + rise s - (-hill s' - rise s')|
      rw [show hill s + rise s - (-hill s' - rise s') = hill s + rise s + (hill s' + rise s') by
        ring, hG, hG']
      norm_num
    · exact Or.inl ⟨rfl, xi_injOn (h8 s hs) (h8 s' hs') e0⟩

/-- The two ribbons of the `0`-smoothing form a tangle: the left ribbon first, the right ribbon
second. -/
theorem isRibbonFamily_zero :
    IsRibbonFamily (fun (j : Fin 2) t => xi ((![fun s => -smoothAbs s, fun s => smoothAbs s] :
        Fin 2 → ℝ → ℝ) j (param (-8) 8 t)))
      (fun j t => (![fun s => s, fun s => s] : Fin 2 → ℝ → ℝ) j (param (-8) 8 t))
      (fun j t => (![fun s => -orise s, fun s => orise s] : Fin 2 → ℝ → ℝ) j
        (param (-8) 8 t)) := by
  have hne : ∀ s s' : ℝ, xi (-smoothAbs s) ≠ xi (smoothAbs s') := by
    intro s s' h
    have h1 := xi_lt_half (a := -smoothAbs s) (by linarith [smoothAbs_pos s])
    have h2 := half_lt_xi (smoothAbs_pos s')
    linarith
  have hg : ∀ s ∈ ({-8, 8} : Set ℝ), ∀ s' ∈ ({-8, 8} : Set ℝ),
      s = s' ∨ 1 / 2 < |orise s - orise s'| := by
    rintro s (rfl | rfl) s' (rfl | rfl)
    · exact Or.inl rfl
    · right
      rw [orise_neg_eight, orise_eight]
      norm_num
    · right
      rw [orise_neg_eight, orise_eight]
      norm_num
    · exact Or.inl rfl
  refine isRibbonFamily_xi ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [Fin.forall_fin_two]
    exact ⟨contDiff_smoothAbs.neg, contDiff_smoothAbs⟩
  · rw [Fin.forall_fin_two]
    exact ⟨contDiff_id, contDiff_id⟩
  · rw [Fin.forall_fin_two]
    exact ⟨contDiff_orise.neg, contDiff_orise⟩
  · rw [Fin.forall_fin_two]
    constructor
    · intro s hs
      change (-smoothAbs s ≤ -8 ∨ 8 ≤ -smoothAbs s) ↔ _
      rw [← eight_le_abs_iff hs, ← eight_le_smoothAbs_iff]
      constructor
      · rintro (h | h)
        · linarith
        · linarith [smoothAbs_pos s]
      · intro h
        exact Or.inl (by linarith)
    · intro s hs
      change (smoothAbs s ≤ -8 ∨ 8 ≤ smoothAbs s) ↔ _
      rw [← eight_le_abs_iff hs, ← eight_le_smoothAbs_iff]
      constructor
      · rintro (h | h)
        · linarith [smoothAbs_pos s]
        · exact h
      · intro h
        exact Or.inr h
  · rw [Fin.forall_fin_two]
    refine ⟨fun s _ => Or.inr ?_, fun s _ => Or.inr ?_⟩
    · simp
    · simp
  · intro j j' s hs s' hs' e0 e1
    fin_cases j <;> fin_cases j'
    · exact Or.inl ⟨rfl, e1⟩
    · exact absurd e0 (hne s s')
    · exact absurd e0.symm (hne s' s)
    · exact Or.inl ⟨rfl, e1⟩
  · intro j j' s hs s' hs' e0
    fin_cases j <;> fin_cases j'
    · rcases hg s hs s' hs' with h | h
      · exact Or.inl ⟨rfl, h⟩
      · right
        change 1 / 2 < |-orise s - -orise s'|
        rw [show -orise s - -orise s' = -(orise s - orise s') by ring, abs_neg]
        exact h
    · exact absurd e0 (hne s s')
    · exact absurd e0.symm (hne s' s)
    · rcases hg s hs s' hs' with h | h
      · exact Or.inl ⟨rfl, h⟩
      · exact Or.inr h

/-- The two ribbons of the `∞`-smoothing form a tangle: the lower ribbon first, the upper ribbon
second. -/
theorem isRibbonFamily_infty :
    IsRibbonFamily (fun (j : Fin 2) t => xi ((![fun s => s, fun s => s] : Fin 2 → ℝ → ℝ) j
        (param (-8) 8 t)))
      (fun j t => (![fun s => -smoothAbs s, fun s => smoothAbs s] : Fin 2 → ℝ → ℝ) j
        (param (-8) 8 t))
      (fun j t => (![fun s => -orise s, fun s => orise s] : Fin 2 → ℝ → ℝ) j
        (param (-8) 8 t)) := by
  have h8 : ∀ s ∈ ({-8, 8} : Set ℝ), s ∈ Icc (-8 : ℝ) 8 := by
    rintro s (rfl | rfl) <;> constructor <;> norm_num
  have hg : ∀ s ∈ ({-8, 8} : Set ℝ), 1 / 2 < |orise s + orise s| := by
    rintro s (rfl | rfl)
    · rw [orise_neg_eight]
      norm_num
    · rw [orise_eight]
      norm_num
  have hvel : ∀ (f : ℝ → ℝ) (c : ℝ), (∀ s, deriv f s = c * deriv smoothAbs s) → c ≠ 0 →
      ∀ s : ℝ, (|s| < 7 ∧ deriv (fun s : ℝ => s) s ≠ 0) ∨ deriv f s ≠ 0 := by
    intro f c hf hc s
    rcases lt_or_ge |s| 7 with h | h
    · exact Or.inl ⟨h, by simp⟩
    · right
      rw [hf]
      rcases le_abs.1 h with h' | h'
      · rw [HalfPlaneCrossing.deriv_smoothAbs_of_lt (by linarith), mul_one]
        exact hc
      · rw [HalfPlaneCrossing.deriv_smoothAbs_of_lt_neg (by linarith), mul_neg, mul_one]
        exact neg_ne_zero.2 hc
  refine isRibbonFamily_xi ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [Fin.forall_fin_two]
    exact ⟨contDiff_id, contDiff_id⟩
  · rw [Fin.forall_fin_two]
    exact ⟨contDiff_smoothAbs.neg, contDiff_smoothAbs⟩
  · rw [Fin.forall_fin_two]
    exact ⟨contDiff_orise.neg, contDiff_orise⟩
  · have key : ∀ s ∈ Icc (-8 : ℝ) 8, (s ≤ -8 ∨ 8 ≤ s) ↔ (s = -8 ∨ s = 8) := by
      intro s hs
      constructor
      · rintro (h | h)
        · exact Or.inl (le_antisymm h hs.1)
        · exact Or.inr (le_antisymm hs.2 h)
      · rintro (rfl | rfl)
        · exact Or.inl le_rfl
        · exact Or.inr le_rfl
    rw [Fin.forall_fin_two]
    exact ⟨key, key⟩
  · rw [Fin.forall_fin_two]
    refine ⟨fun s _ => hvel (fun s => -smoothAbs s) (-1) (fun s => ?_) (by norm_num) s,
      fun s _ => hvel (fun s => smoothAbs s) 1 (fun s => ?_) one_ne_zero s⟩
    · rw [deriv.fun_neg]
      ring
    · rw [one_mul]
  · intro j j' s hs s' hs' e0 e1
    fin_cases j <;> fin_cases j'
    · exact Or.inl ⟨rfl, xi_injOn hs hs' e0⟩
    · have h1 := smoothAbs_pos s
      have h2 := smoothAbs_pos s'
      have e1' : -smoothAbs s = smoothAbs s' := e1
      linarith
    · have h1 := smoothAbs_pos s
      have h2 := smoothAbs_pos s'
      have e1' : smoothAbs s = -smoothAbs s' := e1
      linarith
    · exact Or.inl ⟨rfl, xi_injOn hs hs' e0⟩
  · intro j j' s hs s' hs' e0
    fin_cases j <;> fin_cases j'
    · exact Or.inl ⟨rfl, xi_injOn (h8 s hs) (h8 s' hs') e0⟩
    · right
      obtain rfl : s = s' := xi_injOn (h8 s hs) (h8 s' hs') e0
      change 1 / 2 < |-orise s - orise s|
      rw [show -orise s - orise s = -(orise s + orise s) by ring, abs_neg]
      exact hg s hs
    · right
      obtain rfl : s = s' := xi_injOn (h8 s hs) (h8 s' hs') e0
      change 1 / 2 < |orise s - -orise s|
      rw [show orise s - -orise s = orise s + orise s by ring]
      exact hg s hs
    · exact Or.inl ⟨rfl, xi_injOn (h8 s hs) (h8 s' hs') e0⟩

section Membership

variable {q : (Icc (0 : ℝ) 1 × ℝ) × ℝ}

/-- The points of the upper ribbon of the crossing. -/
theorem mem_strandOver : q ∈ strandOver ↔ ∃ s ∈ Icc (-8 : ℝ) 8,
    (q.1.1 : ℝ) = xi s ∧ q.1.2 = s ∧ |q.2 - (hill s + rise s)| ≤ 1 / 4 := Iff.rfl

/-- The points of the lower ribbon of the crossing. -/
theorem mem_strandUnder : q ∈ strandUnder ↔ ∃ s ∈ Icc (-8 : ℝ) 8,
    (q.1.1 : ℝ) = xi s ∧ q.1.2 = -s ∧ |q.2 - (-hill s - rise s)| ≤ 1 / 4 := Iff.rfl

/-- The points of the left ribbon of the `0`-smoothing. -/
theorem mem_zeroLeft : q ∈ zeroLeft ↔ ∃ s ∈ Icc (-8 : ℝ) 8,
    (q.1.1 : ℝ) = xi (-smoothAbs s) ∧ q.1.2 = s ∧ |q.2 - -orise s| ≤ 1 / 4 := Iff.rfl

/-- The points of the right ribbon of the `0`-smoothing. -/
theorem mem_zeroRight : q ∈ zeroRight ↔ ∃ s ∈ Icc (-8 : ℝ) 8,
    (q.1.1 : ℝ) = xi (smoothAbs s) ∧ q.1.2 = s ∧ |q.2 - orise s| ≤ 1 / 4 := Iff.rfl

/-- The points of the lower ribbon of the `∞`-smoothing. -/
theorem mem_inftyLower : q ∈ inftyLower ↔ ∃ s ∈ Icc (-8 : ℝ) 8,
    (q.1.1 : ℝ) = xi s ∧ q.1.2 = -smoothAbs s ∧ |q.2 - -orise s| ≤ 1 / 4 := Iff.rfl

/-- The points of the upper ribbon of the `∞`-smoothing. -/
theorem mem_inftyUpper : q ∈ inftyUpper ↔ ∃ s ∈ Icc (-8 : ℝ) 8,
    (q.1.1 : ℝ) = xi s ∧ q.1.2 = smoothAbs s ∧ |q.2 - orise s| ≤ 1 / 4 := Iff.rfl

end Membership

/-! ### The pictures in the coordinate ball -/

section Pictures

variable {p : EuclideanSpace ℝ (Fin 3)}

/-- In the coordinate ball the upper ribbon of the crossing is the ribbon over the first
coordinate axis at the height of the hill. -/
theorem crossBall_mem_strandOver (hp : p ∈ standardBall) :
    crossBall p ∈ strandOver ↔ p 1 = 0 ∧ |p 2 - hill (p 0)| ≤ 1 / 4 := by
  have h0 := abs_le.1 (hp 0)
  have h1 := abs_le.1 (hp 1)
  rw [mem_strandOver]
  simp only [crossBall_fst_coe, crossBall_fst_snd, crossBall_snd]
  constructor
  · rintro ⟨s, -, e0, rfl, e2⟩
    have hs : |p 0 + p 1| ≤ 6 := abs_le.2 ⟨by linarith, by linarith⟩
    rw [xi_of_abs_le (hs.trans (by norm_num))] at e0
    have hp1 : p 1 = 0 := by linarith [Real.sigmoid_injective e0]
    rw [rise_of_abs_le hs, add_zero, hp1, add_zero] at e2
    exact ⟨hp1, e2⟩
  · rintro ⟨hp1, e2⟩
    have hs : |p 0| ≤ 6 := abs_le.2 ⟨by linarith, by linarith⟩
    refine ⟨p 0, ⟨by linarith, by linarith⟩, ?_, by rw [hp1, add_zero], ?_⟩
    · rw [xi_of_abs_le (hs.trans (by norm_num)), hp1, sub_zero]
    · rw [rise_of_abs_le hs, add_zero]
      exact e2

/-- In the coordinate ball the lower ribbon of the crossing is the ribbon over the second
coordinate axis at the depth of the hill. -/
theorem crossBall_mem_strandUnder (hp : p ∈ standardBall) :
    crossBall p ∈ strandUnder ↔ p 0 = 0 ∧ |p 2 + hill (p 1)| ≤ 1 / 4 := by
  have h0 := abs_le.1 (hp 0)
  have h1 := abs_le.1 (hp 1)
  rw [mem_strandUnder]
  simp only [crossBall_fst_coe, crossBall_fst_snd, crossBall_snd]
  constructor
  · rintro ⟨s, -, e0, e1, e2⟩
    obtain rfl : s = -(p 0 + p 1) := by linarith
    have hs : |(-(p 0 + p 1))| ≤ 6 := abs_le.2 ⟨by linarith, by linarith⟩
    rw [xi_of_abs_le (hs.trans (by norm_num))] at e0
    have hp0 : p 0 = 0 := by linarith [Real.sigmoid_injective e0]
    rw [rise_of_abs_le hs, hill_neg, hp0, zero_add] at e2
    refine ⟨hp0, ?_⟩
    rw [show p 2 + hill (p 1) = p 2 - (-hill (p 1) - 0) by ring]
    exact e2
  · rintro ⟨hp0, e2⟩
    have hs : |(-p 1)| ≤ 6 := abs_le.2 ⟨by linarith, by linarith⟩
    refine ⟨-p 1, ⟨by linarith, by linarith⟩, ?_, by rw [hp0, zero_add, neg_neg], ?_⟩
    · rw [xi_of_abs_le (hs.trans (by norm_num)), hp0, zero_sub]
    · rw [rise_of_abs_le hs, hill_neg, show p 2 - (-hill (p 1) - 0) = p 2 + hill (p 1) by ring]
      exact e2

/-- In the coordinate ball the left ribbon of the `0`-smoothing is the flat ribbon over the arc
`v - u = smoothAbs (u + v)`. -/
theorem crossBall_mem_zeroLeft (hp : p ∈ standardBall) :
    crossBall p ∈ zeroLeft ↔ |p 2| ≤ 1 / 4 ∧ p 1 - p 0 = smoothAbs (p 0 + p 1) := by
  have h0 := abs_le.1 (hp 0)
  have h1 := abs_le.1 (hp 1)
  have hs : |p 0 + p 1| ≤ 6 := abs_le.2 ⟨by linarith, by linarith⟩
  have hs7 : |(-smoothAbs (p 0 + p 1))| ≤ 7 := by
    rw [abs_neg, abs_of_pos (smoothAbs_pos _)]
    linarith [smoothAbs_le (p 0 + p 1)]
  rw [mem_zeroLeft]
  simp only [crossBall_fst_coe, crossBall_fst_snd, crossBall_snd]
  constructor
  · rintro ⟨s, -, e0, rfl, e2⟩
    rw [xi_of_abs_le hs7] at e0
    rw [orise_of_abs_le hs, neg_zero, sub_zero] at e2
    exact ⟨e2, by linarith [Real.sigmoid_injective e0]⟩
  · rintro ⟨e2, e⟩
    refine ⟨p 0 + p 1, ⟨by linarith, by linarith⟩, ?_, rfl, ?_⟩
    · rw [xi_of_abs_le hs7, ← e]
      congr 1
      ring
    · rw [orise_of_abs_le hs, neg_zero, sub_zero]
      exact e2

/-- In the coordinate ball the right ribbon of the `0`-smoothing is the flat ribbon over the arc
`v - u = -smoothAbs (u + v)`. -/
theorem crossBall_mem_zeroRight (hp : p ∈ standardBall) :
    crossBall p ∈ zeroRight ↔ |p 2| ≤ 1 / 4 ∧ p 1 - p 0 = -smoothAbs (p 0 + p 1) := by
  have h0 := abs_le.1 (hp 0)
  have h1 := abs_le.1 (hp 1)
  have hs : |p 0 + p 1| ≤ 6 := abs_le.2 ⟨by linarith, by linarith⟩
  have hs7 : |smoothAbs (p 0 + p 1)| ≤ 7 := by
    rw [abs_of_pos (smoothAbs_pos _)]
    linarith [smoothAbs_le (p 0 + p 1)]
  rw [mem_zeroRight]
  simp only [crossBall_fst_coe, crossBall_fst_snd, crossBall_snd]
  constructor
  · rintro ⟨s, -, e0, rfl, e2⟩
    rw [xi_of_abs_le hs7] at e0
    rw [orise_of_abs_le hs, sub_zero] at e2
    exact ⟨e2, by linarith [Real.sigmoid_injective e0]⟩
  · rintro ⟨e2, e⟩
    refine ⟨p 0 + p 1, ⟨by linarith, by linarith⟩, ?_, rfl, ?_⟩
    · rw [xi_of_abs_le hs7]
      congr 1
      linarith
    · rw [orise_of_abs_le hs, sub_zero]
      exact e2

/-- In the coordinate ball the lower ribbon of the `∞`-smoothing is the flat ribbon over the arc
`u + v = -smoothAbs (v - u)`. -/
theorem crossBall_mem_inftyLower (hp : p ∈ standardBall) :
    crossBall p ∈ inftyLower ↔ |p 2| ≤ 1 / 4 ∧ p 0 + p 1 = -smoothAbs (p 1 - p 0) := by
  have h0 := abs_le.1 (hp 0)
  have h1 := abs_le.1 (hp 1)
  have hs : |p 0 - p 1| ≤ 6 := abs_le.2 ⟨by linarith, by linarith⟩
  have hneg : smoothAbs (p 1 - p 0) = smoothAbs (p 0 - p 1) := by
    rw [← smoothAbs_neg, neg_sub]
  rw [mem_inftyLower]
  simp only [crossBall_fst_coe, crossBall_fst_snd, crossBall_snd]
  constructor
  · rintro ⟨s, -, e0, e1, e2⟩
    have hs' : |s| ≤ 6 := (abs_le_smoothAbs s).trans (by linarith)
    rw [xi_of_abs_le (hs'.trans (by norm_num))] at e0
    obtain rfl : s = p 0 - p 1 := (Real.sigmoid_injective e0).symm
    rw [orise_of_abs_le hs, neg_zero, sub_zero] at e2
    exact ⟨e2, by rw [hneg]; exact e1⟩
  · rintro ⟨e2, e⟩
    refine ⟨p 0 - p 1, ⟨by linarith, by linarith⟩, ?_, by rw [← hneg]; exact e, ?_⟩
    · rw [xi_of_abs_le (hs.trans (by norm_num))]
    · rw [orise_of_abs_le hs, neg_zero, sub_zero]
      exact e2

/-- In the coordinate ball the upper ribbon of the `∞`-smoothing is the flat ribbon over the arc
`u + v = smoothAbs (v - u)`. -/
theorem crossBall_mem_inftyUpper (hp : p ∈ standardBall) :
    crossBall p ∈ inftyUpper ↔ |p 2| ≤ 1 / 4 ∧ p 0 + p 1 = smoothAbs (p 1 - p 0) := by
  have h0 := abs_le.1 (hp 0)
  have h1 := abs_le.1 (hp 1)
  have hs : |p 0 - p 1| ≤ 6 := abs_le.2 ⟨by linarith, by linarith⟩
  have hneg : smoothAbs (p 1 - p 0) = smoothAbs (p 0 - p 1) := by
    rw [← smoothAbs_neg, neg_sub]
  rw [mem_inftyUpper]
  simp only [crossBall_fst_coe, crossBall_fst_snd, crossBall_snd]
  constructor
  · rintro ⟨s, -, e0, e1, e2⟩
    have hs' : |s| ≤ 6 := (abs_le_smoothAbs s).trans (by linarith)
    rw [xi_of_abs_le (hs'.trans (by norm_num))] at e0
    obtain rfl : s = p 0 - p 1 := (Real.sigmoid_injective e0).symm
    rw [orise_of_abs_le hs, sub_zero] at e2
    exact ⟨e2, by rw [hneg]; exact e1⟩
  · rintro ⟨e2, e⟩
    refine ⟨p 0 - p 1, ⟨by linarith, by linarith⟩, ?_, by rw [← hneg]; exact e, ?_⟩
    · rw [xi_of_abs_le (hs.trans (by norm_num))]
    · rw [orise_of_abs_le hs, sub_zero]
      exact e2

end Pictures

/-! ### Outside the coordinate ball -/

section Outside

variable {q : (Icc (0 : ℝ) 1 × ℝ) × ℝ}

/-- A point of the upper ribbon of the crossing lies in the coordinate ball, or on both
smoothings. -/
theorem strandOver_subset (hq : q ∈ strandOver) :
    q ∈ crossBall '' standardBall ∨
      (q ∈ zeroLeft ∪ zeroRight ∧ q ∈ inftyLower ∪ inftyUpper) := by
  obtain ⟨s, hs, e0, e1, e2⟩ := mem_strandOver.1 hq
  rcases le_or_gt s (-(3 / 2)) with hneg | hneg
  · right
    rw [hill_of_le_neg hneg, zero_add] at e2
    have hsa : smoothAbs s = -s := smoothAbs_of_le_neg hneg
    have ho : -orise s = rise s := by rw [orise_eq_neg_rise (by linarith), neg_neg]
    refine ⟨Or.inl (mem_zeroLeft.2 ⟨s, hs, ?_, e1, ?_⟩),
      Or.inl (mem_inftyLower.2 ⟨s, hs, e0, ?_, ?_⟩)⟩
    · rw [hsa, neg_neg]
      exact e0
    · rw [ho]
      exact e2
    · rw [hsa, neg_neg]
      exact e1
    · rw [ho]
      exact e2
  · rcases le_or_gt (3 / 2) s with hpos | hpos
    · right
      rw [hill_of_ge hpos, zero_add] at e2
      have hsa : smoothAbs s = s := smoothAbs_of_ge hpos
      have ho : orise s = rise s := orise_eq_rise (by linarith)
      refine ⟨Or.inr (mem_zeroRight.2 ⟨s, hs, ?_, e1, ?_⟩),
        Or.inr (mem_inftyUpper.2 ⟨s, hs, e0, ?_, ?_⟩)⟩
      · rw [hsa]
        exact e0
      · rw [ho]
        exact e2
      · rw [hsa]
        exact e1
      · rw [ho]
        exact e2
    · left
      have hh0 := hill_nonneg s
      have hh1 := hill_le_one s
      have hs6 : |s| ≤ 6 := abs_le.2 ⟨by linarith, by linarith⟩
      rw [rise_of_abs_le hs6, add_zero] at e2
      have e2' := abs_le.1 e2
      refine mem_image_crossBall (u := s) (v := 0) (abs_le.2 ⟨by linarith, by linarith⟩)
        (by norm_num) (abs_le.2 ⟨by linarith, by linarith⟩) ?_ (by rw [e1, add_zero])
      rw [e0, xi_of_abs_le (hs6.trans (by norm_num)), sub_zero]

/-- A point of the lower ribbon of the crossing lies in the coordinate ball, or on both
smoothings. -/
theorem strandUnder_subset (hq : q ∈ strandUnder) :
    q ∈ crossBall '' standardBall ∨
      (q ∈ zeroLeft ∪ zeroRight ∧ q ∈ inftyLower ∪ inftyUpper) := by
  obtain ⟨s, hs, e0, e1, e2⟩ := mem_strandUnder.1 hq
  rcases le_or_gt s (-(3 / 2)) with hneg | hneg
  · right
    rw [hill_of_le_neg hneg, neg_zero, zero_sub] at e2
    have hsa : smoothAbs s = -s := smoothAbs_of_le_neg hneg
    have ho : orise s = -rise s := orise_eq_neg_rise (by linarith)
    refine ⟨Or.inl (mem_zeroLeft.2 ⟨-s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, ?_, e1, ?_⟩),
      Or.inr (mem_inftyUpper.2 ⟨s, hs, e0, ?_, ?_⟩)⟩
    · rw [smoothAbs_neg, hsa, neg_neg]
      exact e0
    · rw [orise_neg, neg_neg, ho]
      exact e2
    · rw [hsa]
      exact e1
    · rw [ho]
      exact e2
  · rcases le_or_gt (3 / 2) s with hpos | hpos
    · right
      rw [hill_of_ge hpos, neg_zero, zero_sub] at e2
      have hsa : smoothAbs s = s := smoothAbs_of_ge hpos
      have ho : orise s = rise s := orise_eq_rise (by linarith)
      refine ⟨Or.inr (mem_zeroRight.2 ⟨-s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, ?_, e1, ?_⟩),
        Or.inl (mem_inftyLower.2 ⟨s, hs, e0, ?_, ?_⟩)⟩
      · rw [smoothAbs_neg, hsa]
        exact e0
      · rw [orise_neg, ho]
        exact e2
      · rw [hsa]
        exact e1
      · rw [ho]
        exact e2
    · left
      have hh0 := hill_nonneg s
      have hh1 := hill_le_one s
      have hs6 : |s| ≤ 6 := abs_le.2 ⟨by linarith, by linarith⟩
      rw [rise_of_abs_le hs6, sub_zero] at e2
      have e2' := abs_le.1 e2
      refine mem_image_crossBall (u := 0) (v := -s) (by norm_num)
        (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩) ?_
        (by rw [e1, zero_add])
      rw [e0, xi_of_abs_le (hs6.trans (by norm_num)), zero_sub, neg_neg]

/-- For a point `s` of `(-3/2, 3/2)`, the rounded absolute value of `s` lies in `[1, 5/2]`. -/
theorem smoothAbs_mem_of_abs_lt {s : ℝ} (h1 : -(3 / 2) < s) (h2 : s < 3 / 2) :
    1 ≤ smoothAbs s ∧ smoothAbs s ≤ 5 / 2 := by
  refine ⟨one_le_smoothAbs s, (smoothAbs_le s).trans ?_⟩
  have : |s| ≤ 3 / 2 := abs_le.2 ⟨h1.le, h2.le⟩
  linarith

/-- A point of the left ribbon of the `0`-smoothing lies in the coordinate ball or on the
crossing. -/
theorem zeroLeft_subset (hq : q ∈ zeroLeft) :
    q ∈ crossBall '' standardBall ∨ q ∈ strandUnder ∪ strandOver := by
  obtain ⟨s, hs, e0, e1, e2⟩ := mem_zeroLeft.1 hq
  rcases le_or_gt s (-(3 / 2)) with hneg | hneg
  · right
    rw [smoothAbs_of_le_neg hneg, neg_neg] at e0
    refine Or.inr (mem_strandOver.2 ⟨s, hs, e0, e1, ?_⟩)
    rw [hill_of_le_neg hneg, zero_add, ← neg_neg (rise s), ← orise_eq_neg_rise (by linarith)]
    exact e2
  · rcases le_or_gt (3 / 2) s with hpos | hpos
    · right
      rw [smoothAbs_of_ge hpos] at e0
      refine Or.inl (mem_strandUnder.2 ⟨-s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, e0,
        by rw [neg_neg]; exact e1, ?_⟩)
      rw [hill_neg, hill_of_ge hpos, neg_zero, zero_sub, rise_neg,
        ← orise_eq_rise (by linarith)]
      exact e2
    · left
      obtain ⟨ha1, ha2⟩ := smoothAbs_mem_of_abs_lt hneg hpos
      have hs6 : |s| ≤ 6 := abs_le.2 ⟨by linarith, by linarith⟩
      rw [orise_of_abs_le hs6, neg_zero, sub_zero] at e2
      refine mem_image_crossBall (u := (s - smoothAbs s) / 2) (v := (s + smoothAbs s) / 2)
        (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
        (e2.trans (by norm_num)) ?_ (by rw [e1]; ring)
      rw [e0, xi_of_abs_le (abs_le.2 ⟨by linarith, by linarith⟩)]
      congr 1
      ring

/-- A point of the right ribbon of the `0`-smoothing lies in the coordinate ball or on the
crossing. -/
theorem zeroRight_subset (hq : q ∈ zeroRight) :
    q ∈ crossBall '' standardBall ∨ q ∈ strandUnder ∪ strandOver := by
  obtain ⟨s, hs, e0, e1, e2⟩ := mem_zeroRight.1 hq
  rcases le_or_gt s (-(3 / 2)) with hneg | hneg
  · right
    rw [smoothAbs_of_le_neg hneg] at e0
    refine Or.inl (mem_strandUnder.2 ⟨-s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, e0,
      by rw [neg_neg]; exact e1, ?_⟩)
    rw [hill_neg, hill_of_le_neg hneg, neg_zero, zero_sub, rise_neg,
      ← orise_eq_neg_rise (by linarith)]
    exact e2
  · rcases le_or_gt (3 / 2) s with hpos | hpos
    · right
      rw [smoothAbs_of_ge hpos] at e0
      refine Or.inr (mem_strandOver.2 ⟨s, hs, e0, e1, ?_⟩)
      rw [hill_of_ge hpos, zero_add, ← orise_eq_rise (by linarith)]
      exact e2
    · left
      obtain ⟨ha1, ha2⟩ := smoothAbs_mem_of_abs_lt hneg hpos
      have hs6 : |s| ≤ 6 := abs_le.2 ⟨by linarith, by linarith⟩
      rw [orise_of_abs_le hs6, sub_zero] at e2
      refine mem_image_crossBall (u := (s + smoothAbs s) / 2) (v := (s - smoothAbs s) / 2)
        (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
        (e2.trans (by norm_num)) ?_ (by rw [e1]; ring)
      rw [e0, xi_of_abs_le (abs_le.2 ⟨by linarith, by linarith⟩)]
      congr 1
      ring

/-- A point of the lower ribbon of the `∞`-smoothing lies in the coordinate ball or on the
crossing. -/
theorem inftyLower_subset (hq : q ∈ inftyLower) :
    q ∈ crossBall '' standardBall ∨ q ∈ strandUnder ∪ strandOver := by
  obtain ⟨s, hs, e0, e1, e2⟩ := mem_inftyLower.1 hq
  rcases le_or_gt s (-(3 / 2)) with hneg | hneg
  · right
    rw [smoothAbs_of_le_neg hneg, neg_neg] at e1
    refine Or.inr (mem_strandOver.2 ⟨s, hs, e0, e1, ?_⟩)
    rw [hill_of_le_neg hneg, zero_add, ← neg_neg (rise s), ← orise_eq_neg_rise (by linarith)]
    exact e2
  · rcases le_or_gt (3 / 2) s with hpos | hpos
    · right
      rw [smoothAbs_of_ge hpos] at e1
      refine Or.inl (mem_strandUnder.2 ⟨s, hs, e0, e1, ?_⟩)
      rw [hill_of_ge hpos, neg_zero, zero_sub, ← orise_eq_rise (by linarith)]
      exact e2
    · left
      obtain ⟨ha1, ha2⟩ := smoothAbs_mem_of_abs_lt hneg hpos
      have hs6 : |s| ≤ 6 := abs_le.2 ⟨by linarith, by linarith⟩
      rw [orise_of_abs_le hs6, neg_zero, sub_zero] at e2
      refine mem_image_crossBall (u := (s - smoothAbs s) / 2) (v := (-smoothAbs s - s) / 2)
        (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
        (e2.trans (by norm_num)) ?_ (by rw [e1]; ring)
      rw [e0, xi_of_abs_le (hs6.trans (by norm_num))]
      congr 1
      ring

/-- A point of the upper ribbon of the `∞`-smoothing lies in the coordinate ball or on the
crossing. -/
theorem inftyUpper_subset (hq : q ∈ inftyUpper) :
    q ∈ crossBall '' standardBall ∨ q ∈ strandUnder ∪ strandOver := by
  obtain ⟨s, hs, e0, e1, e2⟩ := mem_inftyUpper.1 hq
  rcases le_or_gt s (-(3 / 2)) with hneg | hneg
  · right
    rw [smoothAbs_of_le_neg hneg] at e1
    refine Or.inl (mem_strandUnder.2 ⟨s, hs, e0, e1, ?_⟩)
    rw [hill_of_le_neg hneg, neg_zero, zero_sub, ← orise_eq_neg_rise (by linarith)]
    exact e2
  · rcases le_or_gt (3 / 2) s with hpos | hpos
    · right
      rw [smoothAbs_of_ge hpos] at e1
      refine Or.inr (mem_strandOver.2 ⟨s, hs, e0, e1, ?_⟩)
      rw [hill_of_ge hpos, zero_add, ← orise_eq_rise (by linarith)]
      exact e2
    · left
      obtain ⟨ha1, ha2⟩ := smoothAbs_mem_of_abs_lt hneg hpos
      have hs6 : |s| ≤ 6 := abs_le.2 ⟨by linarith, by linarith⟩
      rw [orise_of_abs_le hs6, sub_zero] at e2
      refine mem_image_crossBall (u := (s + smoothAbs s) / 2) (v := (smoothAbs s - s) / 2)
        (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
        (e2.trans (by norm_num)) ?_ (by rw [e1]; ring)
      rw [e0, xi_of_abs_le (hs6.trans (by norm_num))]
      congr 1
      ring

end Outside

/-! ### The three tangles -/

section Tangles

variable {L : Type*}

/-- The labels of the `0`-smoothing: its left ribbon runs from the left end of the upper ribbon
of the crossing to the left end of the lower ribbon, its right ribbon from the right end of the
lower ribbon to the right end of the upper ribbon. -/
def zeroLabels (σ : Fin 2 → Bool → L) : Fin 2 → Bool → L :=
  ![fun b => bif b then σ 0 false else σ 1 false, fun b => bif b then σ 1 true else σ 0 true]

/-- The labels of the `∞`-smoothing: its lower ribbon runs from the left end of the upper ribbon
of the crossing to the right end of the lower ribbon, its upper ribbon from the left end of the
lower ribbon to the right end of the upper ribbon. -/
def inftyLabels (σ : Fin 2 → Bool → L) : Fin 2 → Bool → L :=
  ![fun b => bif b then σ 0 true else σ 1 false, fun b => bif b then σ 1 true else σ 0 false]

variable (σ : Fin 2 → Bool → L)

/-- The crossing: the stated tangle of the two ribbons `strandUnder` and `strandOver`.  The lower
ribbon runs from the point `(0, 8)` of the left edge, with the label `σ 0 false`, to the point
`(1, -8)` of the right edge, with the label `σ 0 true`, and its ends are at the height `-1`; the
upper ribbon runs from `(0, -8)`, with the label `σ 1 false`, to `(1, 8)`, with the label
`σ 1 true`, and its ends are at the height `1`. -/
def crossTangle : StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
    (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) L :=
  ribbonTangle _ _ _ isRibbonFamily_cross σ

/-- The `0`-smoothing of the crossing: the stated tangle of the two ribbons `zeroLeft` and
`zeroRight`, with the same ends and labels as the crossing. -/
def zeroTangle : StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
    (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) L :=
  ribbonTangle _ _ _ isRibbonFamily_zero (zeroLabels σ)

/-- The `∞`-smoothing of the crossing: the stated tangle of the two ribbons `inftyLower` and
`inftyUpper`, with the same ends and labels as the crossing. -/
def inftyTangle : StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
    (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) L :=
  ribbonTangle _ _ _ isRibbonFamily_infty (inftyLabels σ)

/-- The set of points of the crossing is the union of its two ribbons. -/
theorem crossTangle_fst : (crossTangle σ).1.1 = strandUnder ∪ strandOver := by
  ext q
  rw [crossTangle, mem_ribbonTangle_xi, Fin.exists_fin_two]
  rfl

/-- The set of points of the `0`-smoothing is the union of its two ribbons. -/
theorem zeroTangle_fst : (zeroTangle σ).1.1 = zeroLeft ∪ zeroRight := by
  ext q
  rw [zeroTangle, mem_ribbonTangle_xi, Fin.exists_fin_two]
  rfl

/-- The set of points of the `∞`-smoothing is the union of its two ribbons. -/
theorem inftyTangle_fst : (inftyTangle σ).1.1 = inftyLower ∪ inftyUpper := by
  ext q
  rw [inftyTangle, mem_ribbonTangle_xi, Fin.exists_fin_two]
  rfl

/-- The ends with the label `l` of the crossing and of its two smoothings: the end segments
over the points `(0, 8)`, `(1, -8)` at the height `-1`, with the labels `σ 0 false`, `σ 0 true`,
and over the points `(0, -8)`, `(1, 8)` at the height `1`, with the labels `σ 1 false`,
`σ 1 true`. -/
def tripleEnds (σ : Fin 2 → Bool → L) (l : L) : Set ((Icc (0 : ℝ) 1 × ℝ) × ℝ) :=
  {q | (σ 0 false = l ∧ q ∈ endSeg 0 8 (-1)) ∨ (σ 0 true = l ∧ q ∈ endSeg 1 (-8) (-1)) ∨
    (σ 1 false = l ∧ q ∈ endSeg 0 (-8) 1) ∨ (σ 1 true = l ∧ q ∈ endSeg 1 8 1)}

/-- The ends of the crossing. -/
theorem crossTangle_snd : (crossTangle σ).1.2 = tripleEnds σ := by
  funext l
  ext q
  rw [crossTangle, mem_ribbonTangle_xi_ends, Fin.exists_fin_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [xi_neg_eight, xi_eight, hill_of_one_le (x := -8) (by norm_num),
    hill_of_one_le (x := 8) (by norm_num), rise_neg_eight, rise_eight]
  simp only [neg_neg, neg_zero, zero_sub, zero_add]
  change _ ↔ (σ 0 false = l ∧ q ∈ endSeg 0 8 (-1)) ∨ (σ 0 true = l ∧ q ∈ endSeg 1 (-8) (-1)) ∨
    (σ 1 false = l ∧ q ∈ endSeg 0 (-8) 1) ∨ (σ 1 true = l ∧ q ∈ endSeg 1 8 1)
  tauto

/-- The `0`-smoothing has the ends of the crossing, with the same labels. -/
theorem zeroTangle_snd : (zeroTangle σ).1.2 = tripleEnds σ := by
  have hs8 : smoothAbs (-8) = 8 := by
    rw [smoothAbs_of_le_neg (by norm_num)]
    norm_num
  have hs8' : smoothAbs 8 = 8 := smoothAbs_of_ge (by norm_num)
  funext l
  ext q
  rw [zeroTangle, mem_ribbonTangle_xi_ends, Fin.exists_fin_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zeroLabels, cond_false, cond_true]
  rw [hs8, hs8', xi_neg_eight, xi_eight, orise_neg_eight, orise_eight]
  simp only [neg_neg]
  change _ ↔ (σ 0 false = l ∧ q ∈ endSeg 0 8 (-1)) ∨ (σ 0 true = l ∧ q ∈ endSeg 1 (-8) (-1)) ∨
    (σ 1 false = l ∧ q ∈ endSeg 0 (-8) 1) ∨ (σ 1 true = l ∧ q ∈ endSeg 1 8 1)
  tauto

/-- The `∞`-smoothing has the ends of the crossing, with the same labels. -/
theorem inftyTangle_snd : (inftyTangle σ).1.2 = tripleEnds σ := by
  have hs8 : smoothAbs (-8) = 8 := by
    rw [smoothAbs_of_le_neg (by norm_num)]
    norm_num
  have hs8' : smoothAbs 8 = 8 := smoothAbs_of_ge (by norm_num)
  funext l
  ext q
  rw [inftyTangle, mem_ribbonTangle_xi_ends, Fin.exists_fin_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, inftyLabels, cond_false, cond_true]
  rw [hs8, hs8', xi_neg_eight, xi_eight, orise_neg_eight, orise_eight]
  simp only [neg_neg]
  change _ ↔ (σ 0 false = l ∧ q ∈ endSeg 0 8 (-1)) ∨ (σ 0 true = l ∧ q ∈ endSeg 1 (-8) (-1)) ∨
    (σ 1 false = l ∧ q ∈ endSeg 0 (-8) 1) ∨ (σ 1 true = l ∧ q ∈ endSeg 1 8 1)
  tauto

/-- **A skein triple of stated tangles of the bigon.**  In the thickened strip, the crossing of
the two ribbons over the graphs `x = xi y` and `x = xi (-y)` and its two smoothings form a skein
triple, for the orientation of the bigon and for all labels of the four ends. -/
theorem isSkeinTriple_crossTangle :
    (crossTangle σ).IsSkeinTriple orientation (zeroTangle σ) (inftyTangle σ) := by
  refine ⟨crossBall, isOrientedBall_crossBall,
    ⟨0, 2, _, _, isRibbonFamily_cross.isTangleParam _, rfl, Or.inr ?_, Or.inr ?_⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨1, 1 / 2, 1 / 16, 1, by norm_num, by norm_num, fun t ht s hs =>
      ⟨by linarith [ht.1], by linarith [ht.2], ?_⟩⟩
    have hpar : param (-8) 8 (1 / 2 + 1 / 16 * t) = t := by
      unfold param
      ring
    have ht7 : |t| ≤ 7 := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have ht6 : |t| ≤ 6 := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
    simp only [ribbonBand, verticalBand, stripCurve, crossBall, crossChart, overRibbon,
      Matrix.cons_val_one, Matrix.cons_val_zero, hpar]
    rw [xi_of_abs_le ht7, rise_of_abs_le ht6, sub_zero, add_zero, add_zero]
    simp only [one_mul, Matrix.cons_val, Prod.mk.injEq, true_and]
    ring
  · refine ⟨0, 1 / 2, -(1 / 16), 1, by norm_num, by norm_num, fun t ht s hs =>
      ⟨by linarith [ht.2], by linarith [ht.1], ?_⟩⟩
    have hpar : param (-8) 8 (1 / 2 + -(1 / 16) * t) = -t := by
      unfold param
      ring
    have ht7 : |(-t)| ≤ 7 := abs_le.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have ht6 : |(-t)| ≤ 6 := abs_le.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩
    simp only [ribbonBand, verticalBand, stripCurve, crossBall, crossChart, underRibbon,
      Matrix.cons_val_one, Matrix.cons_val_zero, hpar]
    rw [xi_of_abs_le ht7, rise_of_abs_le ht6, hill_neg, zero_sub, zero_add, neg_neg, sub_zero]
    simp only [one_mul, Matrix.cons_val, Prod.mk.injEq, true_and]
    ring
  · rw [crossTangle_fst]
    refine inter_image_crossBall fun p hp => ?_
    rw [mem_union, crossBall_mem_strandOver hp, crossBall_mem_strandUnder hp, or_comm]
    rfl
  · rw [zeroTangle_fst]
    refine inter_image_crossBall fun p hp => ?_
    rw [mem_union, crossBall_mem_zeroLeft hp, crossBall_mem_zeroRight hp]
    change _ ↔ |p 2| ≤ 1 / 4 ∧ |p 1 - p 0| = smoothAbs (p 0 + p 1)
    rw [abs_eq (smoothAbs_pos _).le]
    tauto
  · rw [inftyTangle_fst]
    refine inter_image_crossBall fun p hp => ?_
    rw [mem_union, crossBall_mem_inftyLower hp, crossBall_mem_inftyUpper hp]
    change _ ↔ |p 2| ≤ 1 / 4 ∧ |p 0 + p 1| = smoothAbs (p 1 - p 0)
    rw [abs_eq (smoothAbs_pos _).le]
    tauto
  · rw [crossTangle_fst, zeroTangle_fst]
    ext x
    constructor
    · rintro ⟨hx | hx, hxB⟩
      · exact ⟨((strandUnder_subset hx).resolve_left hxB).1, hxB⟩
      · exact ⟨((strandOver_subset hx).resolve_left hxB).1, hxB⟩
    · rintro ⟨hx | hx, hxB⟩
      · exact ⟨(zeroLeft_subset hx).resolve_left hxB, hxB⟩
      · exact ⟨(zeroRight_subset hx).resolve_left hxB, hxB⟩
  · rw [crossTangle_fst, inftyTangle_fst]
    ext x
    constructor
    · rintro ⟨hx | hx, hxB⟩
      · exact ⟨((strandUnder_subset hx).resolve_left hxB).2, hxB⟩
      · exact ⟨((strandOver_subset hx).resolve_left hxB).2, hxB⟩
    · rintro ⟨hx | hx, hxB⟩
      · exact ⟨(inftyLower_subset hx).resolve_left hxB, hxB⟩
      · exact ⟨(inftyUpper_subset hx).resolve_left hxB, hxB⟩
  · rw [crossTangle_snd, zeroTangle_snd]
  · rw [crossTangle_snd, inftyTangle_snd]

end Tangles

/-! ### Two parallel arcs -/

/-- The levels `0` and `1` are different. -/
theorem injective_levels₂ : Function.Injective (![0, 1] : Fin 2 → ℝ) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all

/-- The heights `0` and `1` are at distance `1`. -/
theorem separated_flat₂ : ∀ i j : Fin 2, i ≠ j →
    1 ≤ |(![0, 1] : Fin 2 → ℝ) i - (![0, 1] : Fin 2 → ℝ) j| := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all

/-- The heights `1` and `0` are at distance `1`. -/
theorem separated_twist₂ : ∀ i j : Fin 2, i ≠ j →
    1 ≤ |(![1, 0] : Fin 2 → ℝ) i - (![1, 0] : Fin 2 → ℝ) j| := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all

end Bigon

end Skein
