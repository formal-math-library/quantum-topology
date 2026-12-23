/-
Strings of a string link prolonged by vertical rays, and axes along them.
-/
import Canon.Lemmas.Tangle.Tube.Ring
import Canon.Lemmas.Topology.ContinuousZero
import Canon.Tangle.SingularStringLink
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Prolonged strings

A string of a string link, or of a singular string link, may be tangent to the face on which it
ends.  To treat all of them alike we prolong every string by the vertical rays above its upper
and below its lower end and push space onto the box by the nearest point map: a point off all
prolonged strings goes off all strings.  Along a prolonged string there is a continuous axis,
downward vertical far out on the rays, such that the string crosses the planes perpendicular to
the axis at the time `t` strictly positively at all times within `η` of `t`.

## Main definitions

* `TangleB.Tube.unitClamp`: the nearest point of `[0, 1]`.
* `TangleB.Tube.clampBox`: the nearest point of the box of a string link.
* `TangleB.Tube.IsStrands`: curves that run down through the box like the strings of a string
  link, singular or not.
* `TangleB.Tube.extString`: a prolonged string.
* `TangleB.Tube.extAxis`: the axis.

## Main statements

* `TangleB.Tube.clampBox_notMem_image`: points off the prolonged strings go off the strings.
* `TangleB.Tube.exists_extAxis`: the constants of the axis.
* `TangleB.Tube.exists_extString_separation`: points of the prolonged strings that are not near
  a given point along its string keep a distance from it.
-/

open Set Filter Topology

open scoped ContDiff

noncomputable section

namespace TangleB

namespace Tube

/-- The nearest point of the interval `[0, 1]`. -/
def unitClamp (t : ℝ) : ℝ :=
  max 0 (min 1 t)

/-- The nearest point of `[0, 1]` lies in `[0, 1]`. -/
theorem unitClamp_mem (t : ℝ) : unitClamp t ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- A point of `[0, 1]` is its own nearest point. -/
theorem unitClamp_of_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : unitClamp t = t := by
  rw [unitClamp, min_eq_right ht.2, max_eq_right ht.1]

/-- Below the interval the nearest point is `0`. -/
theorem unitClamp_of_le {t : ℝ} (ht : t ≤ 0) : unitClamp t = 0 := by
  rw [unitClamp, min_eq_right (ht.trans zero_le_one), max_eq_left ht]

/-- Above the interval the nearest point is `1`. -/
theorem unitClamp_of_ge {t : ℝ} (ht : 1 ≤ t) : unitClamp t = 1 := by
  rw [unitClamp, min_eq_left ht, max_eq_right zero_le_one]

/-- The nearest point is a continuous function of the time. -/
theorem continuous_unitClamp : Continuous unitClamp := by
  unfold unitClamp
  fun_prop

/-- The nearest point map is monotone and so is its deviation from the identity. -/
theorem unitClamp_mono {a b : ℝ} (h : a ≤ b) :
    unitClamp a ≤ unitClamp b ∧ a - unitClamp a ≤ b - unitClamp b := by
  refine ⟨max_le_max le_rfl (min_le_min le_rfl h), ?_⟩
  unfold unitClamp
  simp only [max_def, min_def]
  split_ifs <;> linarith

/-- The nearest point of the box `[0, 1] × [-1, 1] × [0, h]`. -/
def clampBox (h : ℝ) (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (max 0 (min 1 q.1), max (-1) (min 1 q.2.1), max 0 (min h q.2.2))

/-- The nearest point of the box is a continuous function of the point. -/
theorem continuous_clampBox (h : ℝ) : Continuous (clampBox h) := by
  unfold clampBox
  fun_prop

/-- A point of the box is its own nearest point, also after it has been moved straight up from the
top face or straight down from the bottom face. -/
theorem clampBox_add_vertical {h : ℝ} {q : ℝ × ℝ × ℝ}
    (hq : q ∈ Icc (0 : ℝ) 1 ×ˢ (Icc (-1 : ℝ) 1 ×ˢ Icc 0 h)) {t : ℝ}
    (h0 : t < 0 → q.2.2 = h) (h1 : 1 < t → q.2.2 = 0) :
    clampBox h (q + (0, 0, unitClamp t - t)) = q := by
  obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩, c0, c1⟩ := hq
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [clampBox, a0, a1]
  · simp [clampBox, b0, b1]
  · rcases lt_or_ge t 0 with ht | ht
    · rw [unitClamp_of_le ht.le]
      simp [clampBox, h0 ht, show min h (h + -t) = h from min_eq_left (by linarith), c0.trans c1]
    · rcases le_or_gt t 1 with ht' | ht'
      · simp [clampBox, unitClamp_of_mem ⟨ht, ht'⟩, c0, c1]
      · rw [unitClamp_of_ge ht'.le]
        simp [clampBox, h1 ht', show 1 - t ≤ 0 by linarith]

variable {n : ℕ}

/-- The curves `γ i`, restricted to `[0, 1]`, are regular smooth curves from `(p i, 0, h)` down to
`(p i, 0, 0)` that are otherwise in the open box of width `1` and height `h`, like the strings of
a string link, singular or not. -/
structure IsStrands (p : Fin n → ℝ) (h : ℝ) (γ : Fin n → ℝ → ℝ × ℝ × ℝ) : Prop where
  /-- The height of the box is positive. -/
  height_pos : 0 < h
  /-- The end points lie over the open unit interval. -/
  point_mem : ∀ i, p i ∈ Ioo (0 : ℝ) 1
  /-- The upper ends. -/
  zero : ∀ i, γ i 0 = (p i, 0, h)
  /-- The lower ends. -/
  one : ∀ i, γ i 1 = (p i, 0, 0)
  /-- The curves are smooth. -/
  contDiff : ∀ i, ContDiff ℝ ∞ (γ i)
  /-- The curves are regular on `[0, 1]`. -/
  deriv_ne_zero : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, deriv (γ i) t ≠ 0
  /-- The curves are inside the box between their ends. -/
  mem_openBox : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, γ i t ∈ openBox 1 h

/-- The strings of a string link are strands in its box. -/
theorem IsStrands.of_isStringLink {p : Fin n → ℝ} {L : TangleB n 0} (hL : L.IsStringLink p) :
    IsStrands p L.height L.arc where
  height_pos := L.height_pos
  point_mem i := by
    have h := L.arc_zero_mem i
    rw [(hL.2 i).1, hL.1] at h
    exact ⟨h.1, h.2.1⟩
  zero i := (hL.2 i).1
  one i := (hL.2 i).2
  contDiff := L.arc_contDiff
  deriv_ne_zero := L.arc_deriv_ne_zero
  mem_openBox i t ht := hL.1 ▸ L.arc_mem_openBox i t ht

/-- The strings of a singular string link are strands in its box. -/
theorem IsStrands.of_singularStringLink {p : Fin n → ℝ} {k : ℕ} (K : SingularStringLink p k) :
    IsStrands p K.height K.strand where
  height_pos := K.height_pos
  point_mem := K.point_mem
  zero := K.strand_zero
  one := K.strand_one
  contDiff := K.strand_contDiff
  deriv_ne_zero := K.strand_deriv_ne_zero
  mem_openBox := K.strand_mem_openBox

variable {p : Fin n → ℝ} {h : ℝ} (γ : Fin n → ℝ → ℝ × ℝ × ℝ)

/-- The `j`-th curve prolonged by the vertical rays at its two ends. -/
def extString (j : Fin n) (τ : ℝ) : ℝ × ℝ × ℝ :=
  γ j (unitClamp τ) + (0, 0, unitClamp τ - τ)

variable {γ}

/-- A prolonged string is continuous. -/
theorem continuous_extString (hγ : IsStrands p h γ) (j : Fin n) :
    Continuous (extString γ j) := by
  have := (hγ.contDiff j).continuous
  have := continuous_unitClamp
  unfold extString
  fun_prop

/-- On `[0, 1]` the prolonged string is the string. -/
theorem extString_of_mem (j : Fin n) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    extString γ j τ = γ j τ := by
  simp [extString, unitClamp_of_mem hτ]

/-- The strands lie in the closed box, with `x` and `y` off its sides. -/
theorem IsStrands.mem_box (hγ : IsStrands p h γ) (j : Fin n) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (γ j t).1 ∈ Ioo (0 : ℝ) 1 ∧ (γ j t).2.1 ∈ Ioo (-1 : ℝ) 1 ∧ (γ j t).2.2 ∈ Icc 0 h := by
  rcases ht.1.eq_or_lt with h0 | h0
  · subst h0
    rw [hγ.zero j]
    exact ⟨hγ.point_mem j, by norm_num, hγ.height_pos.le, le_rfl⟩
  rcases ht.2.eq_or_lt with h1 | h1
  · subst h1
    rw [hγ.one j]
    exact ⟨hγ.point_mem j, by norm_num, le_rfl, hγ.height_pos.le⟩
  obtain ⟨a, b, c, d, e, f⟩ := hγ.mem_openBox j t ⟨h0, h1⟩
  exact ⟨⟨a, b⟩, ⟨c, d⟩, e.le, f.le⟩

/-- The nearest point of the box to a point of a prolonged string is the point of the string. -/
theorem clampBox_extString (hγ : IsStrands p h γ) (j : Fin n) (τ : ℝ) :
    clampBox h (extString γ j τ) = γ j (unitClamp τ) :=
  clampBox_add_vertical
    ⟨Ioo_subset_Icc_self (hγ.mem_box j (unitClamp_mem τ)).1,
      Ioo_subset_Icc_self (hγ.mem_box j (unitClamp_mem τ)).2.1,
      (hγ.mem_box j (unitClamp_mem τ)).2.2⟩
    (fun h => by rw [unitClamp_of_le h.le, hγ.zero j])
    (fun h => by rw [unitClamp_of_ge h.le, hγ.one j])

/-- Two prolonged strings meet only over common points of the strings. -/
theorem eq_of_extString_eq (hγ : IsStrands p h γ) {i j : Fin n} {τ σ : ℝ}
    (hij : γ i (unitClamp τ) = γ j (unitClamp σ) → i = j ∧ unitClamp τ = unitClamp σ)
    (heq : extString γ i τ = extString γ j σ) : i = j ∧ τ = σ := by
  have h1 := congrArg (clampBox h) heq
  rw [clampBox_extString hγ, clampBox_extString hγ] at h1
  obtain ⟨rfl, h2⟩ := hij h1
  refine ⟨rfl, ?_⟩
  have h3 := congrArg (fun x : ℝ × ℝ × ℝ => x.2.2) heq
  simp only [extString, Prod.snd_add, h2] at h3
  linarith

/-- The nearest point map takes a point off all prolonged strings to a point of the box off all
strings. -/
theorem clampBox_notMem_image (hγ : IsStrands p h γ) {q : ℝ × ℝ × ℝ}
    (hq : ∀ i τ, extString γ i τ ≠ q) :
    clampBox h q ∈ Icc (0 : ℝ) 1 ×ˢ (Icc (-1 : ℝ) 1 ×ˢ Icc 0 h) ∧
      ∀ i, clampBox h q ∉ γ i '' Icc (0 : ℝ) 1 := by
  have hh := hγ.height_pos.le
  refine ⟨⟨⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩,
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩,
    le_max_left _ _, max_le hh (min_le_left _ _)⟩, fun i hi => ?_⟩
  obtain ⟨t, ht, htq⟩ := hi
  have e1 : (γ i t).1 = max 0 (min 1 q.1) := congrArg Prod.fst htq
  have e2 : (γ i t).2.1 = max (-1) (min 1 q.2.1) := congrArg (fun x => x.2.1) htq
  have e3 : (γ i t).2.2 = max 0 (min h q.2.2) := congrArg (fun x => x.2.2) htq
  obtain ⟨⟨x0, x1⟩, ⟨y0, y1⟩, -⟩ := hγ.mem_box i ht
  have f1 : (γ i t).1 = q.1 := by
    simp only [max_def, min_def] at e1
    split_ifs at e1 <;> linarith
  have f2 : (γ i t).2.1 = q.2.1 := by
    simp only [max_def, min_def] at e2
    split_ifs at e2 <;> linarith
  rcases max_cases (0 : ℝ) (min h q.2.2) with ⟨a, a'⟩ | ⟨a, a'⟩ <;> rw [a] at e3
  · have ht1 : t = 1 := by
      by_contra hne
      rcases ht.1.eq_or_lt with h0 | h0
      · subst h0; rw [hγ.zero i] at e3; exact hγ.height_pos.ne' e3
      · exact (hγ.mem_openBox i t ⟨h0, lt_of_le_of_ne ht.2 hne⟩).2.2.2.2.1.ne' e3
    subst ht1
    have hz : q.2.2 ≤ 0 := by
      rcases min_cases h q.2.2 with ⟨b, -⟩ | ⟨b, -⟩ <;> rw [b] at a' <;> linarith [hγ.height_pos]
    refine hq i (1 - q.2.2) (Prod.ext ?_ (Prod.ext ?_ ?_))
    all_goals simp [extString, unitClamp_of_ge (show 1 ≤ 1 - q.2.2 by linarith), f1, f2, e3]
  rcases min_cases h q.2.2 with ⟨b, b'⟩ | ⟨b, b'⟩ <;> rw [b] at e3
  · have ht0 : t = 0 := by
      by_contra hne
      rcases ht.2.eq_or_lt with h1 | h1
      · subst h1; rw [hγ.one i] at e3; exact hγ.height_pos.ne e3
      · exact (hγ.mem_openBox i t ⟨lt_of_le_of_ne ht.1 (Ne.symm hne), h1⟩).2.2.2.2.2.ne e3
    subst ht0
    refine hq i (h - q.2.2) (Prod.ext ?_ (Prod.ext ?_ ?_))
    all_goals simp [extString, unitClamp_of_le (show h - q.2.2 ≤ 0 by linarith), f1, f2, e3]
  · exact hq i t (by rw [extString_of_mem i ht]; exact Prod.ext f1 (Prod.ext f2 e3))

/-- The weight of the vertical in the axis: `0` within `η` of `[0, 1]`, `1` at distance at least
`2 η` from it. -/
def endBlend (η t : ℝ) : ℝ :=
  max 0 (min 1 (max ((-t - η) / η) ((t - 1 - η) / η)))

variable (γ) in
/-- The axis at the time `t` of the prolonged `j`-th string: the velocity of the string tilted
downwards by `c`, turned into the downward vertical on the rays. -/
def extAxis (j : Fin n) (c η t : ℝ) : ℝ × ℝ × ℝ :=
  (1 - endBlend η t) • (deriv (γ j) (unitClamp t) + (0, 0, -c)) +
    endBlend η t • ((0, 0, -1) : ℝ × ℝ × ℝ)

/-- The axis is continuous. -/
theorem continuous_extAxis (hγ : IsStrands p h γ) (j : Fin n) (c η : ℝ) :
    Continuous (extAxis γ j c η) := by
  have := (hγ.contDiff j).continuous_deriv (by simp)
  have := continuous_unitClamp
  unfold extAxis endBlend
  fun_prop

/-- At distance `2 η` from `[0, 1]` and beyond the axis is the downward vertical. -/
theorem extAxis_eq_down {η : ℝ} (hη : 0 < η) (j : Fin n) (c : ℝ) {t : ℝ}
    (ht : t ≤ -(2 * η) ∨ 1 + 2 * η ≤ t) : extAxis γ j c η t = (0, 0, -1) := by
  have : endBlend η t = 1 := by
    rw [endBlend, min_eq_left, max_eq_right zero_le_one]
    rcases ht with ht | ht
    · exact le_max_of_le_left ((one_le_div hη).2 (by linarith))
    · exact le_max_of_le_right ((one_le_div hη).2 (by linarith))
  simp [extAxis, this]

/-- At the top end the height does not increase, at the bottom end neither. -/
theorem deriv_zero_nonpos (hγ : IsStrands p h γ) (j : Fin n) :
    (deriv (γ j) 0).2.2 ≤ 0 ∧ (deriv (γ j) 1).2.2 ≤ 0 := by
  have hd : ∀ t, HasDerivAt (fun s => (γ j s).2.2) (deriv (γ j) t).2.2 t := fun t =>
    (((hγ.contDiff j).differentiable (by simp)) t).hasDerivAt.snd.snd
  constructor
  · by_contra hcon
    have hev := ((hd 0).tendsto_slope.mono_left
      (nhdsGT_le_nhdsNE 0)).eventually_const_lt (not_le.1 hcon)
    obtain ⟨t, ht, ht0, ht1⟩ :=
      (hev.and (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 from zero_lt_one))).exists
    have := (hγ.mem_box j ⟨ht0.le, ht1.le⟩).2.2.2
    rw [slope_def_field, hγ.zero j, sub_zero, div_pos_iff] at ht
    rcases ht with ⟨a, -⟩ | ⟨-, a⟩ <;> linarith
  · by_contra hcon
    have hev := ((hd 1).tendsto_slope.mono_left
      (nhdsLT_le_nhdsNE 1)).eventually_const_lt (not_le.1 hcon)
    obtain ⟨t, ht, ht0, ht1⟩ :=
      (hev.and (Ioo_mem_nhdsLT (show (0 : ℝ) < 1 from zero_lt_one))).exists
    have := (hγ.mem_box j ⟨ht0.le, ht1.le⟩).2.2.1
    rw [slope_def_field, hγ.one j, sub_zero, div_pos_iff] at ht
    rcases ht with ⟨-, a⟩ | ⟨a, -⟩ <;> linarith

/-- The prolonged string crosses the planes perpendicular to the axis at the time `t` positively
at all times within `η` of `t`, for small enough constants `c` and `η`. -/
theorem exists_extAxis (hγ : IsStrands p h γ) (j : Fin n) :
    ∃ c η : ℝ, 0 < c ∧ 0 < η ∧ ∀ t,
      StrictMonoOn (fun τ => dot (extString γ j τ) (extAxis γ j c η t)) (Icc (t - η) (t + η)) := by
  have hdc : Continuous (deriv (γ j)) := (hγ.contDiff j).continuous_deriv (by simp)
  -- nearby velocities make an acute angle
  obtain ⟨m, hm, hmle⟩ := exists_pos_forall_le_of_isCompact (isCompact_Icc (a := (0 : ℝ)) (b := 1))
    (f := fun t => dot (deriv (γ j) t) (deriv (γ j) t)) (continuous_dot hdc hdc).continuousOn
    fun t ht => dot_self_pos (hγ.deriv_ne_zero j t ht)
  obtain ⟨η₁, hη₁, hη₁d⟩ : ∃ η₁ > 0, ∀ t ∈ Icc (0 : ℝ) 1, ∀ τ ∈ Icc (0 : ℝ) 1, |τ - t| ≤ η₁ →
      m / 2 ≤ dot (deriv (γ j) τ) (deriv (γ j) t) := by
    have hg : Continuous fun x : ℝ × ℝ => dot (deriv (γ j) x.2) (deriv (γ j) x.1) :=
      continuous_dot (hdc.comp continuous_snd) (hdc.comp continuous_fst)
    obtain ⟨δ, hδ, hδd⟩ := Metric.uniformContinuousOn_iff.1
      ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hg.continuousOn)
      (m / 2) (by linarith)
    refine ⟨δ / 2, by linarith, fun t ht τ hτ hle => ?_⟩
    have := hδd (t, τ) ⟨ht, hτ⟩ (t, t) ⟨ht, ht⟩ (by
      rw [Prod.dist_eq, dist_self, Real.dist_eq]
      exact max_lt hδ (by linarith))
    rw [Real.dist_eq, abs_lt] at this
    linarith [hmle t ht, this.1]
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hdc.snd.snd).continuousOn (s := Icc (0 : ℝ) 1))
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 ⟨le_rfl, zero_le_one⟩)
  obtain ⟨c, hc, hcB⟩ : ∃ c : ℝ, 0 < c ∧ c * B < m / 2 :=
    ⟨m / (2 * (B + 1)), by positivity, by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith⟩
  -- near the ends the height increases slower than `c`
  obtain ⟨η₂, hη₂, hη₂0, hη₂1⟩ : ∃ η₂ > 0,
      (∀ t, |t - 0| ≤ η₂ → (deriv (γ j) t).2.2 < c) ∧
      ∀ t, |t - 1| ≤ η₂ → (deriv (γ j) t).2.2 < c := by
    have h0 := deriv_zero_nonpos hγ j
    have hev : ∀ x, (deriv (γ j) x).2.2 < c →
        ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ t, |t - x| ≤ η → (deriv (γ j) t).2.2 < c := by
      intro x hx
      obtain ⟨δ, hδ, hδd⟩ := Metric.eventually_nhds_iff.1
        ((hdc.snd.snd.tendsto x).eventually_lt_const hx)
      filter_upwards [Ioo_mem_nhdsGT hδ] with η hη t ht using hδd (by
        rw [Real.dist_eq]; linarith [hη.2])
    obtain ⟨η₂, h, h'⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and
      ((hev 0 (by linarith)).and (hev 1 (by linarith)))).exists
    exact ⟨η₂, h, h'⟩
  obtain ⟨η, hη, hηη₁, hηη₂⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ η₁ ∧ η ≤ η₂ :=
    ⟨min η₁ η₂, lt_min hη₁ hη₂, min_le_left _ _, min_le_right _ _⟩
  refine ⟨c, η, hc, hη, fun t a ha b hb hab => ?_⟩
  obtain ⟨ha0, ha1⟩ := ha
  obtain ⟨hb0, hb1⟩ := hb
  obtain ⟨hmono, hmono'⟩ := unitClamp_mono hab.le
  set A := extAxis γ j c η t with hA
  -- a window that meets the strings has no blend
  have hr0 : 0 ≤ endBlend η t := le_max_left _ _
  have hr1 : endBlend η t ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have hnoblend : ∀ τ ∈ Icc (0 : ℝ) 1, |τ - t| ≤ η → endBlend η t = 0 := by
    intro τ hτ hle
    obtain ⟨l1, l2⟩ := abs_le.1 hle
    refine max_eq_left ((min_le_right _ _).trans (max_le ?_ ?_)) <;>
      exact div_nonpos_of_nonpos_of_nonneg (by linarith [hτ.1, hτ.2]) hη.le
  -- on the part of the window in the string
  have hg : StrictMonoOn (fun s => dot (γ j s) A) (Icc (unitClamp a) (unitClamp b)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) ?_ fun s hs => ?_
    · exact (continuous_dot (hγ.contDiff j).continuous continuous_const).continuousOn
    rw [interior_Icc] at hs
    have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨(unitClamp_mem a).1.trans hs.1.le,
      hs.2.le.trans (unitClamp_mem b).2⟩
    have hsa : a < s := by
      by_contra hcon
      have h2 := (unitClamp_mono (not_lt.1 hcon)).1
      rw [unitClamp_of_mem hs01] at h2
      linarith [hs.1]
    have hsb : s < b := by
      by_contra hcon
      have h2 := (unitClamp_mono (not_lt.1 hcon)).1
      rw [unitClamp_of_mem hs01] at h2
      linarith [hs.2]
    have hst : |s - t| ≤ η := abs_le.2 ⟨by linarith, by linarith⟩
    rw [(hasDerivAt_dot (((hγ.contDiff j).differentiable (by simp)) s).hasDerivAt A).deriv,
      hA, extAxis, dot_add_smul_right, hnoblend s hs01 hst]
    have hclamp : |s - unitClamp t| ≤ η₁ := by
      refine le_trans ?_ (hst.trans hηη₁)
      rcases le_total t s with h | h
      · have h2 := unitClamp_mono h
        rw [unitClamp_of_mem hs01] at h2
        rw [abs_of_nonneg (by linarith [h2.1]), abs_of_nonneg (by linarith)]
        linarith [h2.2]
      · have h2 := unitClamp_mono h
        rw [unitClamp_of_mem hs01] at h2
        rw [abs_of_nonpos (by linarith [h2.1]), abs_of_nonpos (by linarith)]
        linarith [h2.2]
    have h1 := hη₁d _ (unitClamp_mem t) s hs01 hclamp
    have h2 : |(deriv (γ j) s).2.2| ≤ B := hB s hs01
    have h3 := mul_le_mul_of_nonneg_left (abs_le.1 h2).2 hc.le
    simp only [dot, Prod.fst_add, Prod.snd_add] at h1 ⊢
    nlinarith [h1, h3, hcB]
  -- on the rays
  have hκ : a < 0 ∨ 1 < b → A.2.2 < 0 := by
    intro hray
    have hz : (deriv (γ j) (unitClamp t)).2.2 < c := by
      rcases hray with h | h
      · refine hη₂0 _ ?_
        rw [sub_zero, abs_of_nonneg (unitClamp_mem t).1]
        rcases le_or_gt t 0 with h' | h'
        · rw [unitClamp_of_le h']; exact hη₂.le
        · rw [unitClamp]
          exact max_le hη₂.le ((min_le_right _ _).trans (by linarith))
      · refine hη₂1 _ ?_
        rw [abs_of_nonpos (by linarith [(unitClamp_mem t).2]), unitClamp]
        rcases le_or_gt 1 t with h' | h'
        · rw [min_eq_left h', max_eq_right zero_le_one]; linarith
        · rw [min_eq_right h'.le]; linarith [le_max_right (0 : ℝ) t]
    have hz' : A.2.2 = (1 - endBlend η t) * ((deriv (γ j) (unitClamp t)).2.2 + -c) +
        endBlend η t * -1 := by
      simp [hA, extAxis]
      ring
    rw [hz']
    rcases hr1.eq_or_lt with h | h
    · rw [h]; norm_num
    · nlinarith
  -- adding the two parts
  have hval : ∀ τ, dot (extString γ j τ) A =
      dot (γ j (unitClamp τ)) A + (τ - unitClamp τ) * -A.2.2 := fun τ => by
    simp only [extString, dot, Prod.fst_add, Prod.snd_add]
    ring
  show dot (extString γ j a) A < dot (extString γ j b) A
  rw [hval, hval]
  rcases hmono.eq_or_lt with heq | hlt
  · have hray : a < 0 ∨ 1 < b := by
      by_contra hcon
      push Not at hcon
      rw [unitClamp_of_mem ⟨hcon.1, hab.le.trans hcon.2⟩,
        unitClamp_of_mem ⟨hcon.1.trans hab.le, hcon.2⟩] at heq
      exact hab.ne heq
    rw [heq]
    have := hκ hray
    nlinarith
  · have h1 := hg (left_mem_Icc.2 hmono) (right_mem_Icc.2 hmono) hlt
    simp only at h1
    rcases hmono'.eq_or_lt with heq | hlt'
    · rw [heq]; linarith
    · have hray : a < 0 ∨ 1 < b := by
        by_contra hcon
        push Not at hcon
        rw [unitClamp_of_mem ⟨hcon.1, hab.le.trans hcon.2⟩,
          unitClamp_of_mem ⟨hcon.1.trans hab.le, hcon.2⟩] at hlt'
        linarith
      have := mul_lt_mul_of_pos_right hlt' (neg_pos.2 (hκ hray))
      linarith

/-- Points of the prolonged strings that are not within `η` of the time `t` along the `j`-th one
keep a distance from its point at the time `t`, uniformly for `t` in a bounded interval. -/
theorem exists_extString_separation (hγ : IsStrands p h γ) (j : Fin n) {η : ℝ} (hη : 0 < η)
    {a b : ℝ} (hinj : ∀ i, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc a b,
      γ i τ = γ j (unitClamp t) → i = j ∧ τ = unitClamp t) :
    ∃ ε, 0 < ε ∧ ∀ i, ∀ t ∈ Icc a b, ∀ τ, i ≠ j ∨ η ≤ |τ - t| →
      ε ≤ ‖extString γ i τ - extString γ j t‖ := by
  set a' := min a 0 - 1 with ha'
  set b' := max b 1 + 1 with hb'
  have key : ∀ i, ∃ m, 0 < m ∧ ∀ x ∈ {x ∈ Icc a b ×ˢ Icc a' b' | i ≠ j ∨ η ≤ |x.2 - x.1|},
      m ≤ ‖extString γ i x.2 - extString γ j x.1‖ := by
    intro i
    have hcl' : IsClosed {x : ℝ × ℝ | i ≠ j ∨ η ≤ |x.2 - x.1|} := by
      by_cases hij : i = j
      · simpa [hij] using isClosed_le continuous_const (by fun_prop :
          Continuous fun x : ℝ × ℝ => |x.2 - x.1|)
      · simp [hij]
    have hC := (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
      ((isClosed_Icc.prod isClosed_Icc).inter hcl' :
        IsClosed {x ∈ Icc a b ×ˢ Icc a' b' | i ≠ j ∨ η ≤ |x.2 - x.1|}) fun x hx => hx.1
    refine exists_pos_forall_le_of_isCompact hC
      (((continuous_extString hγ i).comp continuous_snd).sub
        ((continuous_extString hγ j).comp continuous_fst)).norm.continuousOn ?_
    rintro ⟨t, τ⟩ ⟨⟨ht, -⟩, hor⟩
    refine norm_pos_iff.2 fun h => ?_
    obtain ⟨h1, h2⟩ := eq_of_extString_eq hγ
      (hinj i _ (unitClamp_mem τ) t ht) (sub_eq_zero.1 h)
    rcases hor with hor | hor
    · exact hor h1
    · rw [h2, sub_self, abs_zero] at hor
      linarith
  choose m hm hmle using key
  obtain ⟨ε, hε, hεle⟩ : ∃ ε, 0 < ε ∧ ∀ i, ε ≤ m i := by
    rcases isEmpty_or_nonempty (Fin n) with h | h
    · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
    · obtain ⟨i₀, -, hi₀⟩ := Finset.exists_min_image Finset.univ m Finset.univ_nonempty
      exact ⟨m i₀, hm i₀, fun i => hi₀ i (Finset.mem_univ _)⟩
  refine ⟨min 1 ε, lt_min one_pos hε, fun i t ht τ hor => ?_⟩
  by_cases hτ : τ ∈ Icc a' b'
  · exact (min_le_right _ _).trans ((hεle i).trans (hmle i (t, τ) ⟨⟨ht, hτ⟩, hor⟩))
  refine (min_le_left _ _).trans ?_
  refine le_trans ?_ (le_trans (norm_snd_le (extString γ i τ - extString γ j t).2)
    (norm_snd_le _))
  rw [Real.norm_eq_abs]
  simp only [Prod.snd_sub, extString, Prod.snd_add]
  have hi := (hγ.mem_box i (unitClamp_mem τ)).2.2
  have hj := (hγ.mem_box j (unitClamp_mem t)).2.2
  have hab := ht.1
  have hab' := ht.2
  rcases not_and_or.1 hτ with h | h <;> rw [not_le] at h
  · have hτ0 : τ ≤ 0 := by have := min_le_right a (0 : ℝ); linarith
    rw [unitClamp_of_le hτ0, hγ.zero i]
    refine le_trans ?_ (le_abs_self _)
    simp only
    have : unitClamp t - t ≤ -min a 0 := by
      rcases le_or_gt t 0 with h' | h'
      · rw [unitClamp_of_le h']; linarith [min_le_left a (0 : ℝ)]
      · have : unitClamp t ≤ t := max_le h'.le (min_le_right _ _)
        linarith [min_le_right a (0 : ℝ)]
    linarith [hj.2]
  · have hτ1 : 1 ≤ τ := by have := le_max_right b (1 : ℝ); linarith
    rw [unitClamp_of_ge hτ1, hγ.one i]
    refine le_trans ?_ (neg_le_abs _)
    simp only
    have : 1 - max b 1 ≤ unitClamp t - t := by
      rcases le_or_gt 1 t with h' | h'
      · rw [unitClamp_of_ge h']; linarith [le_max_left b (1 : ℝ)]
      · have : t ≤ unitClamp t := by rw [unitClamp, min_eq_right h'.le]; exact le_max_right _ _
        linarith [le_max_right b (1 : ℝ)]
    linarith [hj.1]

end Tube

end TangleB

end
