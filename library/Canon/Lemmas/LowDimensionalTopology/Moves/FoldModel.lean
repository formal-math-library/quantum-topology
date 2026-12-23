/-
The local model of a fold of a rounded polygon.
-/
import Canon.Diagram.Plane
import Canon.Lemmas.Analysis.Staircase
import Canon.Lemmas.LowDimensionalTopology.Moves.CornerArc
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The fold model

At a fold two consecutive edges run back along one line.  In coordinates along and across this
line the first coordinate `X` of the rounded polygon rises to one maximum and returns, and the
second is `S₀ + (τ - η X) H`: here `S₀` bends away after the next vertex and `H` is the rounded hat
of the moved vertex.  Such a curve has one critical point, which is a proper cusp, and this only
for one value of `τ`; its double points have one branch on either side of that point, meet
transversally, and lie at `X = τ / η` before the next vertex.

## Main results

* `LowDimensionalTopology.cornerSlope`: the derivative of the ramp.
* `LowDimensionalTopology.IsFoldData`: the model, with the smallness needed of its constants.
* `LowDimensionalTopology.exists_fold_model`: the analysis of the model.
-/

open Set Filter HandleCalculus Diagram
open scoped ContDiff Topology

noncomputable section

namespace LowDimensionalTopology

/-- The slope of the ramp. -/
def cornerSlope (ε x : ℝ) : ℝ := Real.smoothTransition ((x + ε) / (2 * ε))

variable {ε x y xs : ℝ}

/-- The slope is the derivative of the ramp. -/
theorem hasDerivAt_cornerRamp_slope (hε : 0 < ε) (x : ℝ) :
    HasDerivAt (cornerRamp ε) (cornerSlope ε x) x := by
  refine (hasDerivAt_cornerRamp ε x).congr_deriv ?_
  have hpos := fun u => (Real.smoothTransition.pos_denom u).ne'
  have hflip : ∀ u, Real.smoothTransition (1 - u) = 1 - Real.smoothTransition u := fun u => by
    have h := hpos u
    simp only [Real.smoothTransition, sub_sub_cancel]
    rw [add_comm (expNegInvGlue (1 - u))]
    field_simp
    ring
  rw [softSign, show (-x + ε) / (2 * ε) = 1 - (x + ε) / (2 * ε) by field_simp; ring, hflip,
    cornerSlope]
  ring

/-- The slope is smooth. -/
theorem contDiff_cornerSlope (ε : ℝ) : ContDiff ℝ ∞ (cornerSlope ε) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const _)

/-- The slope is zero before the rounding, one after it and less than one within it. -/
theorem cornerSlope_spec (hε : 0 < ε) : (∀ x ≤ -ε, cornerSlope ε x = 0) ∧
    (∀ x, ε ≤ x → cornerSlope ε x = 1) ∧ (∀ x < ε, cornerSlope ε x < 1) ∧
    (∀ x, cornerSlope ε x ∈ Icc (0 : ℝ) 1) ∧ Monotone (cornerSlope ε) := by
  refine ⟨fun x hx => Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)),
    fun x hx => Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith)),
    fun x hx => ?_, fun x => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
    fun x y h => Real.smoothTransition.monotone (by gcongr)⟩
  exact Real.smoothTransition.lt_one_of_lt_one ((div_lt_one (by linarith)).2 (by linarith))

/-- The slope increases strictly through the rounding. -/
theorem strictMonoOn_cornerSlope (hε : 0 < ε) :
    StrictMonoOn (cornerSlope ε) (Icc (-ε) ε) ∧
      ∀ x ∈ Ioo (-ε) ε, 0 < deriv (cornerSlope ε) x := by
  have hd : ∀ x, HasDerivAt (cornerSlope ε)
      (deriv Real.smoothTransition ((x + ε) / (2 * ε)) * (1 / (2 * ε))) x := fun x =>
    ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt.comp x
      (((hasDerivAt_id x).add_const ε).div_const (2 * ε))
  have pos : ∀ x ∈ Ioo (-ε) ε, 0 < deriv (cornerSlope ε) x := fun x hx => by
    rw [(hd x).deriv]
    exact mul_pos (Real.deriv_smoothTransition_pos (div_pos (by linarith [hx.1]) (by linarith))
      ((div_lt_one (by linarith)).2 (by linarith [hx.2]))) (by positivity)
  refine ⟨strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (contDiff_cornerSlope ε).continuous.continuousOn
    fun x hx => pos x (by rwa [interior_Icc] at hx), pos⟩

/-- The ramp is nonnegative and increases, strictly within and after the rounding. -/
theorem cornerRamp_spec (hε : 0 < ε) : (∀ x, 0 ≤ cornerRamp ε x) ∧ Monotone (cornerRamp ε) ∧
    ∀ x y, -ε < y → x < y → cornerRamp ε x < cornerRamp ε y := by
  obtain ⟨s0, s1, -, sI, smono⟩ := cornerSlope_spec hε
  obtain ⟨sstrict, -⟩ := strictMonoOn_cornerSlope hε
  have mono : Monotone (cornerRamp ε) := monotone_of_deriv_nonneg
    (fun u => (hasDerivAt_cornerRamp_slope hε u).differentiableAt)
    fun u => (hasDerivAt_cornerRamp_slope hε u).deriv.symm ▸ (sI u).1
  refine ⟨fun x => ?_, mono, fun x y hy hxy => ?_⟩
  · rcases le_or_gt x (-ε) with g | g
    · rw [cornerRamp_of_le hε g]
    · exact (cornerRamp_of_le hε le_rfl).ge.trans (mono g.le)
  · refine (mono (le_max_left x (-ε))).trans_lt ?_
    refine strictMonoOn_of_deriv_pos (convex_Icc (max x (-ε)) y)
      (contDiff_cornerRamp ε).continuous.continuousOn (fun u hu => ?_)
      (left_mem_Icc.2 (max_lt hxy hy).le) (right_mem_Icc.2 (max_lt hxy hy).le) (max_lt hxy hy)
    rw [interior_Icc] at hu
    rw [(hasDerivAt_cornerRamp_slope hε u).deriv]
    have hu' : -ε < u := (le_max_right x (-ε)).trans_lt hu.1
    rcases le_or_gt u ε with g | g
    · rw [← s0 (-ε) le_rfl]
      exact sstrict ⟨le_rfl, by linarith⟩ ⟨hu'.le, g⟩ hu'
    · rw [s1 u g.le]; exact one_pos

/-- The ramp is below its slope times the distance run. -/
theorem cornerRamp_le_slope_mul (hε : 0 < ε) (hx : -ε ≤ x) :
    cornerRamp ε x ≤ cornerSlope ε x * (x + ε) := by
  rcases hx.eq_or_lt with rfl | hx
  · simp [cornerRamp_of_le hε le_rfl]
  obtain ⟨z, hz, he⟩ := exists_hasDerivAt_eq_slope (cornerRamp ε) (cornerSlope ε) hx
    (contDiff_cornerRamp ε).continuous.continuousOn fun z _ => hasDerivAt_cornerRamp_slope hε z
  rw [cornerRamp_of_le hε le_rfl, sub_zero, sub_neg_eq_add, eq_div_iff (by linarith)] at he
  rw [← he]
  exact mul_le_mul_of_nonneg_right ((cornerSlope_spec hε).2.2.2.2 hz.2.le) (by linarith)

/-- A curve of the plane is differentiated coordinate by coordinate. -/
private theorem hasDerivAt_pair {f g : ℝ → ℝ} {a b x : ℝ} (hf : HasDerivAt f a x)
    (hg : HasDerivAt g b x) :
    HasDerivAt (fun u => (!₂[f u, g u] : EuclideanSpace ℝ (Fin 2))) !₂[a, b] x := by
  have h : HasDerivAt (fun u => (![f u, g u] : Fin 2 → ℝ)) ![a, b] x :=
    hasDerivAt_pi.2 fun i => by fin_cases i <;> assumption
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.hasFDerivAt.comp_hasDerivAt x h

/-- The fold model with constants `p`, `q`, `b`, rounding `ε`, shift `τ` and slope `η`, the last
three below `δ`. -/
structure IsFoldData (δ p q b ε τ η : ℝ) (X S₀ H : ℝ → ℝ) (P : ℝ → EuclideanSpace ℝ (Fin 2)) :
    Prop where
  q_pos : 0 < q
  q_lt : q < p
  b_pos : 0 < b
  delta_le : δ ≤ 1 / 16
  delta_mul_le : p * δ ≤ q / 2
  delta_shift_le : δ * (2 + 4 * q) ≤ b
  eps_pos : 0 < ε
  eps_lt : ε < δ
  shift_lt : |τ| < δ
  slope_pos : 0 < η
  slope_lt : η < δ
  first : ∀ x ∈ Icc (-1 + ε) (1 - ε), X x = cornerArc ε 0 p (-q) x ∧ S₀ x = 0 ∧
    H x = cornerRamp ε x
  second : ∀ x ∈ Icc ε (2 - ε), X x = cornerArc ε (-q) (-q) 0 (x - 1) ∧
    S₀ x = b * cornerRamp ε (x - 1) ∧ H x = cornerArc ε (1 : ℝ) 1 (-1) (x - 1)
  eq_model : P = fun x => !₂[X x, S₀ x + (τ - η * X x) * H x]

variable {δ p q b τ η : ℝ} {X S₀ H : ℝ → ℝ} {P : ℝ → EuclideanSpace ℝ (Fin 2)}

namespace IsFoldData

/-- The velocity of the model at the first corner. -/
theorem hasDerivAt_first (h : IsFoldData δ p q b ε τ η X S₀ H P)
    (hx : x ∈ Ioo (-1 + ε) (1 - ε)) : HasDerivAt X (p - (p + q) * cornerSlope ε x) x ∧
      HasDerivAt H (cornerSlope ε x) x ∧
      HasDerivAt P !₂[p - (p + q) * cornerSlope ε x,
        -(η * (p - (p + q) * cornerSlope ε x)) * cornerRamp ε x +
          (τ - η * X x) * cornerSlope ε x] x := by
  have hr := hasDerivAt_cornerRamp_slope h.eps_pos x
  have near : ∀ᶠ u in 𝓝 x, u ∈ Icc (-1 + ε) (1 - ε) :=
    mem_of_superset (Icc_mem_nhds hx.1 hx.2) fun u hu => hu
  have hX : HasDerivAt X (p - (p + q) * cornerSlope ε x) x := by
    refine (((hasDerivAt_id x).mul_const p).add (hr.mul_const (-q - p))).congr_of_eventuallyEq
      (near.mono fun u hu => ?_) |>.congr_deriv (by ring)
    rw [(h.first u hu).1]
    simp [cornerArc]
  have hH : HasDerivAt H (cornerSlope ε x) x :=
    hr.congr_of_eventuallyEq (near.mono fun u hu => (h.first u hu).2.2)
  have hS : HasDerivAt S₀ 0 x :=
    (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq (near.mono fun u hu => (h.first u hu).2.1)
  refine ⟨hX, hH, ?_⟩
  rw [h.eq_model]
  refine (hasDerivAt_pair hX (hS.add (((hX.const_mul η).const_sub τ).mul hH))).congr_deriv ?_
  rw [(h.first x (Ioo_subset_Icc_self hx)).2.2, zero_add]

/-- The velocity of the model at the second corner. -/
theorem hasDerivAt_second (h : IsFoldData δ p q b ε τ η X S₀ H P) (hx : x ∈ Ioo ε (2 - ε)) :
    HasDerivAt X (-q * (1 - cornerSlope ε (x - 1))) x ∧
      HasDerivAt P !₂[-q * (1 - cornerSlope ε (x - 1)),
        b * cornerSlope ε (x - 1) +
          (-(η * (-q * (1 - cornerSlope ε (x - 1)))) * H x +
            (τ - η * X x) * (1 - 2 * cornerSlope ε (x - 1)))] x := by
  have hr : HasDerivAt (fun u => cornerRamp ε (u - 1)) (cornerSlope ε (x - 1)) x :=
    (hasDerivAt_cornerRamp_slope h.eps_pos (x - 1)).comp_sub_const x 1
  have near : ∀ᶠ u in 𝓝 x, u ∈ Icc ε (2 - ε) :=
    mem_of_superset (Icc_mem_nhds hx.1 hx.2) fun u hu => hu
  have hX : HasDerivAt X (-q * (1 - cornerSlope ε (x - 1))) x := by
    refine (((hasDerivAt_id x).mul_const (-q)).add (hr.mul_const q)).congr_of_eventuallyEq
      (near.mono fun u hu => ?_) |>.congr_deriv (by ring)
    rw [(h.second u hu).1]
    simp [cornerArc]
    ring
  have hH : HasDerivAt H (1 - 2 * cornerSlope ε (x - 1)) x := by
    refine ((hasDerivAt_id x).sub (hr.const_mul 2)).congr_of_eventuallyEq
      (near.mono fun u hu => ?_)
    rw [(h.second u hu).2.2]
    simp [cornerArc]
    ring
  have hS : HasDerivAt S₀ (b * cornerSlope ε (x - 1)) x :=
    (hr.const_mul b).congr_of_eventuallyEq (near.mono fun u hu => (h.second u hu).2.1)
  refine ⟨hX, ?_⟩
  rw [h.eq_model]
  exact hasDerivAt_pair hX (hS.add (((hX.const_mul η).const_sub τ).mul hH))

/-- Points before the second corner are at the first. -/
theorem mem_first (h : IsFoldData δ p q b ε τ η X S₀ H P) (hx : -1 + 2 * ε ≤ x)
    (hx' : x < 1 - ε) : x ∈ Ioo (-1 + ε) (1 - ε) :=
  ⟨by linarith [h.eps_pos], hx'⟩

/-- Later points are at the second corner. -/
theorem mem_second (h : IsFoldData δ p q b ε τ η X S₀ H P) (hx : 1 - ε ≤ x) (hx' : x ≤ 1 + δ) :
    x ∈ Ioo ε (2 - ε) := by
  have := h.eps_lt; have := h.delta_le
  exact ⟨by linarith, by linarith⟩

/-- The values at the second corner. -/
theorem value_second (h : IsFoldData δ p q b ε τ η X S₀ H P) (hx : 1 - ε ≤ x) (hx' : x ≤ 1 + δ) :
    X x = -q * x + q * cornerRamp ε (x - 1) ∧ S₀ x = b * cornerRamp ε (x - 1) ∧
      H x = x - 2 * cornerRamp ε (x - 1) ∧
      cornerRamp ε (x - 1) ≤ 2 * δ * cornerSlope ε (x - 1) ∧ |τ - η * X x| < b ∧
      X x ≤ -q * (1 - ε) := by
  obtain ⟨e₁, e₂, e₃⟩ := h.second x (Ioo_subset_Icc_self (h.mem_second hx hx'))
  have hε := h.eps_pos; have hεδ := h.eps_lt; have hq := h.q_pos; have hδ := h.delta_le
  have hle := cornerRamp_le_slope_mul hε (show -ε ≤ x - 1 by linarith)
  have r0 := (cornerRamp_spec hε).1 (x - 1)
  obtain ⟨s0, s1⟩ := (cornerSlope_spec hε).2.2.2.1 (x - 1)
  have eX : X x = -q * x + q * cornerRamp ε (x - 1) := by rw [e₁]; simp [cornerArc]; ring
  have r1 : cornerRamp ε (x - 1) ≤ x - 1 + ε :=
    hle.trans (mul_le_of_le_one_left (by linarith) s1)
  have r2 : cornerRamp ε (x - 1) ≤ 2 * δ * cornerSlope ε (x - 1) := by
    refine hle.trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith) s0
  have u1 := mul_le_mul_of_nonneg_left r1 hq.le
  have u2 := mul_nonneg hq.le r0
  have hqx : q * x ≤ q * (1 + δ) := mul_le_mul_of_nonneg_left hx' hq.le
  have hqd : q * δ ≤ q * (1 / 16) := mul_le_mul_of_nonneg_left hδ hq.le
  have upX : X x ≤ -q * (1 - ε) := by rw [eX]; linarith
  refine ⟨eX, e₂, by rw [e₃]; simp [cornerArc]; ring, r2, ?_, upX⟩
  obtain ⟨t1, t2⟩ := abs_lt.1 h.shift_lt
  have lo : -(2 * q) ≤ X x := by rw [eX]; linarith
  have hqε : q * ε ≤ q * 1 := mul_le_mul_of_nonneg_left (by linarith) hq.le
  have hi : X x ≤ 0 := by linarith
  have m1 : η * X x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h.slope_pos.le hi
  have m2 := mul_le_mul_of_nonneg_left lo h.slope_pos.le
  have m3 := mul_le_mul_of_nonneg_right h.slope_lt.le hq.le
  have m4 := mul_pos (hε.trans hεδ) hq
  have := h.delta_shift_le
  rw [abs_lt]
  constructor <;> linarith

/-- The turning point of the first coordinate. -/
theorem exists_turn (h : IsFoldData δ p q b ε τ η X S₀ H P) :
    ∃ xs ∈ Ioo (-ε) ε, p - (p + q) * cornerSlope ε xs = 0 ∧
      (∀ x, x < xs → 0 < p - (p + q) * cornerSlope ε x) ∧
      ∀ x, xs < x → p - (p + q) * cornerSlope ε x < 0 := by
  obtain ⟨s0, s1, slt, -, -⟩ := cornerSlope_spec h.eps_pos
  obtain ⟨sstrict, -⟩ := strictMonoOn_cornerSlope h.eps_pos
  have hp : 0 < p := h.q_pos.trans h.q_lt
  have hpq : 0 < p + q := by linarith [h.q_pos]
  obtain ⟨xs, hxs, hs⟩ : ∃ xs ∈ Ioo (-ε) ε, cornerSlope ε xs = p / (p + q) := by
    have hI := intermediate_value_Ioo (by linarith [h.eps_pos] : -ε ≤ ε)
      (contDiff_cornerSlope ε).continuous.continuousOn
    rw [s0 _ le_rfl, s1 _ le_rfl] at hI
    exact hI ⟨by positivity, (div_lt_one hpq).2 (by linarith [h.q_pos])⟩
  have hs' : p - (p + q) * cornerSlope ε xs = 0 := by rw [hs]; field_simp; ring
  refine ⟨xs, hxs, hs', fun x hx => ?_, fun x hx => ?_⟩
  · have : cornerSlope ε x < cornerSlope ε xs := by
      rcases le_or_gt (-ε) x with g | g
      · exact sstrict ⟨g, by linarith [hxs.2]⟩ ⟨hxs.1.le, hxs.2.le⟩ hx
      · rw [s0 x g.le, hs]; positivity
    have := mul_lt_mul_of_pos_left this hpq
    linarith
  · have : cornerSlope ε xs < cornerSlope ε x := by
      rcases le_or_gt x ε with g | g
      · exact sstrict ⟨hxs.1.le, hxs.2.le⟩ ⟨by linarith [hxs.1], g⟩ hx
      · rw [s1 x g.le]; exact slt xs hxs.2
    have := mul_lt_mul_of_pos_left this hpq
    linarith

/-- The first coordinate rises up to the turning point, then falls up to the end of the second
corner. -/
theorem exists_deriv_sign (h : IsFoldData δ p q b ε τ η X S₀ H P) (hxs : xs ∈ Ioo (-ε) ε)
    (up : ∀ x, x < xs → 0 < p - (p + q) * cornerSlope ε x)
    (down : ∀ x, xs < x → p - (p + q) * cornerSlope ε x < 0)
    (hx : x ∈ Icc (-1 + 2 * ε) (1 + δ)) : ∃ d, HasDerivAt X d x ∧ (x < xs → 0 < d) ∧
      (xs < x → d ≤ 0 ∧ (x < 1 + ε → d < 0)) := by
  rcases lt_or_ge x (1 - ε) with g | g
  · exact ⟨_, (h.hasDerivAt_first (h.mem_first hx.1 g)).1, up x,
      fun hd => ⟨(down x hd).le, fun _ => down x hd⟩⟩
  · have := h.eps_lt; have := h.delta_le; have := h.eps_pos
    obtain ⟨-, -, slt, sI, -⟩ := cornerSlope_spec h.eps_pos
    refine ⟨_, (h.hasDerivAt_second (h.mem_second g hx.2)).1,
      fun hd => absurd hd (by linarith [hxs.2]), fun _ => ⟨?_, fun g' => ?_⟩⟩
    · exact mul_nonpos_of_nonpos_of_nonneg (by linarith [h.q_pos]) (by linarith [(sI (x - 1)).2])
    · exact mul_neg_of_neg_of_pos (by linarith [h.q_pos]) (by linarith [slt (x - 1) (by linarith)])

/-- **Critical points.** -/
theorem deriv_eq_zero_iff (h : IsFoldData δ p q b ε τ η X S₀ H P) (hxs : xs ∈ Ioo (-ε) ε)
    (hs' : p - (p + q) * cornerSlope ε xs = 0)
    (up : ∀ x, x < xs → 0 < p - (p + q) * cornerSlope ε x)
    (down : ∀ x, xs < x → p - (p + q) * cornerSlope ε x < 0)
    (hx : x ∈ Icc (-1 + 2 * ε) (1 + δ)) : deriv P x = 0 ↔ x = xs ∧ τ = η * X xs := by
  have hp : 0 < p := h.q_pos.trans h.q_lt
  constructor
  · intro h0
    rcases lt_or_ge x (1 - ε) with g | g
    · rw [(h.hasDerivAt_first (h.mem_first hx.1 g)).2.2.deriv] at h0
      have c0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h0
      have c1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h0
      simp at c0 c1
      have hx' : x = xs := by
        rcases lt_trichotomy x xs with e | e | e
        · linarith [up x e]
        · exact e
        · linarith [down x e]
      subst hx'
      rw [c0, mul_zero, zero_mul, neg_zero, zero_add, mul_eq_zero] at c1
      have hne : cornerSlope ε x ≠ 0 := fun e => by rw [e, mul_zero] at c0; linarith
      exact ⟨rfl, sub_eq_zero.1 (c1.resolve_right hne)⟩
    · exfalso
      obtain ⟨-, -, -, -, hT, -⟩ := h.value_second g hx.2
      rw [(h.hasDerivAt_second (h.mem_second g hx.2)).2.deriv] at h0
      have c0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h0
      have c1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h0
      simp at c0 c1
      have hs₁ : cornerSlope ε (x - 1) = 1 := by
        rcases c0 with e | e <;> linarith [h.q_pos]
      rw [hs₁] at c1
      linarith [(abs_lt.1 hT).1, (abs_lt.1 hT).2]
  · rintro ⟨rfl, hτs⟩; have := h.eps_lt; have := h.delta_le
    rw [(h.hasDerivAt_first (h.mem_first hx.1 (by linarith [hxs.2]))).2.2.deriv, hs', hτs]
    ext i
    fin_cases i <;> simp

/-- Double points separate the turning point. -/
theorem separate (h : IsFoldData δ p q b ε τ η X S₀ H P) (hxs : xs ∈ Ioo (-ε) ε)
    (up : ∀ x, x < xs → 0 < p - (p + q) * cornerSlope ε x)
    (down : ∀ x, xs < x → p - (p + q) * cornerSlope ε x < 0)
    (hx : x ∈ Icc (-1 + 2 * ε) (1 + δ)) (hy : y ∈ Icc (-1 + 2 * ε) (1 + δ)) (hxy : x < y)
    (eX : X x = X y) (eS : S₀ x + (τ - η * X x) * H x = S₀ y + (τ - η * X y) * H y) :
    x < xs ∧ xs < y := by
  have cont : ContinuousOn X (Icc (-1 + 2 * ε) (1 + δ)) := fun z hz => by
    obtain ⟨d, hd, -⟩ := h.exists_deriv_sign hxs up down hz
    exact hd.continuousAt.continuousWithinAt
  constructor
  · by_contra hge
    rw [not_lt] at hge
    rcases lt_or_ge x (1 + ε) with g | g
    · -- a strict fall from `x`
      have hmid : x < min y (1 + ε) := lt_min hxy g
      have lt1 : X (min y (1 + ε)) < X x := by
        refine strictAntiOn_of_deriv_neg (convex_Icc x (min y (1 + ε)))
          (cont.mono (Icc_subset_Icc hx.1 ((min_le_left _ _).trans hy.2))) (fun z hz => ?_)
          (left_mem_Icc.2 hmid.le) (right_mem_Icc.2 hmid.le) hmid
        rw [interior_Icc] at hz
        obtain ⟨d, hd, -, hneg⟩ := h.exists_deriv_sign hxs up down (x := z)
          ⟨by linarith [hx.1, hz.1], by linarith [hz.2, min_le_left y (1 + ε), hy.2]⟩
        rw [hd.deriv]
        exact (hneg (hge.trans_lt hz.1)).2 (hz.2.trans_le (min_le_right _ _))
      have le2 : X y ≤ X (min y (1 + ε)) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc x y)
          (cont.mono (Icc_subset_Icc hx.1 hy.2)) (fun z hz => ?_) (fun z hz => ?_)
          ⟨hmid.le, min_le_left _ _⟩ (right_mem_Icc.2 hxy.le) (min_le_left _ _)
        · rw [interior_Icc] at hz
          obtain ⟨d, hd, -⟩ := h.exists_deriv_sign hxs up down (x := z)
            ⟨by linarith [hx.1, hz.1], by linarith [hz.2, hy.2]⟩
          exact hd.differentiableAt.differentiableWithinAt
        · rw [interior_Icc] at hz
          obtain ⟨d, hd, -, hneg⟩ := h.exists_deriv_sign hxs up down (x := z)
            ⟨by linarith [hx.1, hz.1], by linarith [hz.2, hy.2]⟩
          rw [hd.deriv]
          exact (hneg (hge.trans_lt hz.1)).1
      linarith
    · -- beyond the second corner the second coordinate is strictly monotone
      have hε := h.eps_pos
      obtain ⟨-, e₂, e₃, -, -, -⟩ := h.value_second (by linarith) hx.2
      obtain ⟨-, f₂, f₃, -, hT, -⟩ := h.value_second (x := y) (by linarith) hy.2
      rw [cornerRamp_of_ge hε (by linarith : ε ≤ x - 1)] at e₂ e₃
      rw [cornerRamp_of_ge hε (by linarith : ε ≤ y - 1)] at f₂ f₃
      rw [eX, e₂, e₃, f₂, f₃] at eS
      have : (y - x) * (b - (τ - η * X y)) = 0 := by linear_combination -eS
      rcases mul_eq_zero.1 this with e | e <;> linarith [(abs_lt.1 hT).2]
  · by_contra hle
    rw [not_lt] at hle
    have : X x < X y := by
      refine strictMonoOn_of_deriv_pos (convex_Icc x y)
        (cont.mono (Icc_subset_Icc hx.1 hy.2)) (fun z hz => ?_)
        (left_mem_Icc.2 hxy.le) (right_mem_Icc.2 hxy.le) hxy
      rw [interior_Icc] at hz
      obtain ⟨d, hd, hpos, -⟩ := h.exists_deriv_sign hxs up down (x := z)
        ⟨by linarith [hx.1, hz.1], by linarith [hz.2, hy.2]⟩
      rw [hd.deriv]
      exact hpos (hz.2.trans_le hle)
    linarith

/-- If the second branch is at the second corner the first is before its corner. -/
theorem lt_neg_eps (h : IsFoldData δ p q b ε τ η X S₀ H P) (hxs : xs ∈ Ioo (-ε) ε)
    (up : ∀ x, x < xs → 0 < p - (p + q) * cornerSlope ε x)
    (down : ∀ x, xs < x → p - (p + q) * cornerSlope ε x < 0)
    (hxlt : x < xs) (eX : X x = X y) (hy : 1 - ε ≤ y) (hy' : y ≤ 1 + δ) : x < -ε := by
  obtain ⟨-, -, -, -, -, upY⟩ := h.value_second hy hy'
  have hε := h.eps_pos; have := h.eps_lt; have := h.delta_le
  by_contra hx
  rw [not_lt] at hx
  have cont : ContinuousOn X (Icc (-ε) x) := fun z hz => by
    obtain ⟨d, hd, -⟩ := h.exists_deriv_sign hxs up down (x := z)
      ⟨by linarith [hz.1], by linarith [hz.2, hxs.2]⟩
    exact hd.continuousAt.continuousWithinAt
  have hmono : X (-ε) ≤ X x := by
    rcases hx.eq_or_lt with e | e
    · rw [e]
    refine (strictMonoOn_of_deriv_pos (convex_Icc (-ε) x) cont (fun z hz => ?_)
      (left_mem_Icc.2 hx) (right_mem_Icc.2 hx) e).le
    rw [interior_Icc] at hz
    obtain ⟨d, hd, hpos, -⟩ := h.exists_deriv_sign hxs up down (x := z)
      ⟨by linarith [hz.1], by linarith [hz.2, hxs.2]⟩
    rw [hd.deriv]
    exact hpos (hz.2.trans hxlt)
  rw [(h.first (-ε) ⟨by linarith, by linarith⟩).1, cornerArc_of_le hε le_rfl, zero_add,
    smul_eq_mul] at hmono
  have hp : 0 < p := h.q_pos.trans h.q_lt
  have := mul_lt_mul_of_pos_left h.eps_lt hp
  have := mul_le_mul_of_nonneg_left (show ε ≤ 1 / 16 by linarith) h.q_pos.le
  have := h.delta_mul_le
  linarith [h.q_pos]

/-- **Double points are transversal**, and before the second corner lie at the shift. -/
theorem transversal (h : IsFoldData δ p q b ε τ η X S₀ H P) (hxs : xs ∈ Ioo (-ε) ε)
    (up : ∀ x, x < xs → 0 < p - (p + q) * cornerSlope ε x)
    (down : ∀ x, xs < x → p - (p + q) * cornerSlope ε x < 0)
    (hx : x ∈ Icc (-1 + 2 * ε) (1 + δ)) (hy : y ∈ Icc (-1 + 2 * ε) (1 + δ)) (hxy : x < y)
    (hPxy : P x = P y) : planeDet (deriv P x) (deriv P y) ≠ 0 ∧ x < xs ∧ xs < y ∧
      (y ≤ 1 - ε → τ = η * X y) := by
  have eX : X x = X y := by
    simpa [h.eq_model] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hPxy
  have eS : S₀ x + (τ - η * X x) * H x = S₀ y + (τ - η * X y) * H y := by
    simpa [h.eq_model] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hPxy
  obtain ⟨hxlt, hygt⟩ := h.separate hxs up down hx hy hxy eX eS
  have hε := h.eps_pos; have := h.eps_lt; have := h.delta_le
  have xA := h.mem_first hx.1 (by linarith [hxs.2])
  obtain ⟨-, vS, vH⟩ := h.first x (Ioo_subset_Icc_self xA)
  rw [vS, vH] at eS
  have hry : cornerRamp ε x < cornerRamp ε y :=
    (cornerRamp_spec hε).2.2 x y (by linarith [hxs.1]) hxy
  have early : y ≤ 1 - ε → τ - η * X y = 0 := fun g => by
    obtain ⟨-, wS, wH⟩ := h.first y ⟨by linarith [hy.1], g⟩
    rw [wS, wH, eX] at eS
    have : (τ - η * X y) * (cornerRamp ε y - cornerRamp ε x) = 0 := by linear_combination -eS
    exact (mul_eq_zero.1 this).resolve_right (by linarith)
  refine ⟨?_, hxlt, hygt, fun g => by linarith [early g]⟩
  rw [(h.hasDerivAt_first xA).2.2.deriv]
  rcases lt_or_ge y (1 - ε) with g | g
  · rw [(h.hasDerivAt_first (h.mem_first hy.1 g)).2.2.deriv, eX, early g.le]
    intro e
    simp [planeDet] at e
    have : η * (p - (p + q) * cornerSlope ε x) * (p - (p + q) * cornerSlope ε y) *
        (cornerRamp ε y - cornerRamp ε x) = 0 := by linear_combination -e
    simp [h.slope_pos.ne', (up x hxlt).ne', (down y hygt).ne, sub_eq_zero, hry.ne'] at this
  · obtain ⟨-, f₂, f₃, r1, -, -⟩ := h.value_second g hy.2
    have hxε := h.lt_neg_eps hxs up down hxlt eX g hy.2
    rw [cornerRamp_of_le hε hxε.le, eX, mul_zero, add_zero, f₂] at eS
    rw [(h.hasDerivAt_second (h.mem_second g hy.2)).2.deriv, cornerRamp_of_le hε hxε.le,
      (cornerSlope_spec hε).1 x hxε.le]
    have hp : p ≠ 0 := (h.q_pos.trans h.q_lt).ne'
    intro e
    simp [planeDet, hp] at e
    have r0 := (cornerRamp_spec hε).1 (y - 1)
    obtain ⟨s0, s1⟩ := (cornerSlope_spec hε).2.2.2.1 (y - 1)
    set T := τ - η * X y
    set s := cornerSlope ε (y - 1)
    set r := cornerRamp ε (y - 1)
    have key : b * s + T * (1 - 2 * s) + η * q * (1 - s) * H y = 0 := by linear_combination e
    have hH : 1 / 2 ≤ H y := by
      have := mul_le_mul_of_nonneg_left s1 (show (0 : ℝ) ≤ δ by linarith)
      linarith
    -- multiplied by `H y` every term but a small one is nonnegative
    have k2 : b * s * H y - b * r * (1 - 2 * s) + η * q * (1 - s) * H y ^ 2 = 0 := by
      linear_combination H y * key + (1 - 2 * s) * eS
    have hbs : 0 ≤ b * s := mul_nonneg h.b_pos.le s0
    have t1 : 0 ≤ b * r * s := mul_nonneg (mul_nonneg h.b_pos.le r0) s0
    have t2 := mul_le_mul_of_nonneg_left hH hbs
    have t3 := mul_le_mul_of_nonneg_left r1 h.b_pos.le
    have t3' := mul_le_mul_of_nonneg_left (show 2 * δ ≤ 1 / 4 by linarith) hbs
    have t4 : 0 ≤ η * q * (1 - s) * H y ^ 2 :=
      mul_nonneg (mul_nonneg (mul_nonneg h.slope_pos.le h.q_pos.le) (by linarith)) (sq_nonneg _)
    have hs0 : b * s = 0 := le_antisymm (by linarith) hbs
    have hsz : s = 0 := (mul_eq_zero.1 hs0).resolve_left h.b_pos.ne'
    have hr0 : r = 0 := by rw [hsz, mul_zero] at r1; linarith
    rw [hsz, hr0] at k2
    have := mul_pos (mul_pos h.slope_pos h.q_pos) (pow_pos (by linarith : (0 : ℝ) < H y) 2)
    linarith

/-- **The cusp.** -/
theorem cusp (h : IsFoldData δ p q b ε τ η X S₀ H P) (hxs : xs ∈ Ioo (-ε) ε)
    (hs' : p - (p + q) * cornerSlope ε xs = 0) (hτs : τ = η * X xs) :
    planeDet !₂[0, deriv H xs] (iteratedDeriv 2 P xs) ≠ 0 ∧
      planeDet (iteratedDeriv 2 P xs) (iteratedDeriv 3 P xs) ≠ 0 := by
  have hε := h.eps_pos; have := h.eps_lt; have := h.delta_le
  have hsd : ∀ u, HasDerivAt (cornerSlope ε) (deriv (cornerSlope ε) u) u := fun u =>
    ((contDiff_cornerSlope ε).differentiable (by simp) u).hasDerivAt
  have hsdd : ∀ u, HasDerivAt (deriv (cornerSlope ε)) (deriv (deriv (cornerSlope ε)) u) u :=
    fun u => (((contDiff_infty_iff_deriv.1 (contDiff_cornerSlope ε)).2).differentiable
      (by simp) u).hasDerivAt
  have hspos : 0 < deriv (cornerSlope ε) xs := (strictMonoOn_cornerSlope hε).2 xs hxs
  set s := cornerSlope ε with hsdef
  have near : Ioo (-1 + ε) (1 - ε) ∈ 𝓝 xs :=
    Ioo_mem_nhds (by linarith [hxs.1]) (by linarith [hxs.2])
  let F₁ : ℝ → EuclideanSpace ℝ (Fin 2) := fun u => !₂[p - (p + q) * s u,
    -(η * (p - (p + q) * s u)) * cornerRamp ε u + (τ - η * X u) * s u]
  let F₂ : ℝ → EuclideanSpace ℝ (Fin 2) := fun u => !₂[-((p + q) * deriv s u),
    η * (p + q) * deriv s u * cornerRamp ε u + -(2 * η) * (p - (p + q) * s u) * s u +
      (τ - η * X u) * deriv s u]
  have d₁ : ∀ u ∈ Ioo (-1 + ε) (1 - ε), HasDerivAt F₁ (F₂ u) u := fun u hu => by
    have a := ((hsd u).const_mul (p + q)).const_sub p
    refine (hasDerivAt_pair a (((a.const_mul η).neg.mul (hasDerivAt_cornerRamp_slope hε u)).add
      ((((h.hasDerivAt_first hu).1.const_mul η).const_sub τ).mul (hsd u)))).congr_deriv ?_
    ext i
    fin_cases i <;> simp [F₂]
    ring
  have e₁ : deriv P =ᶠ[𝓝 xs] F₁ :=
    mem_of_superset near fun u hu => (h.hasDerivAt_first hu).2.2.deriv
  have e₂ : deriv (deriv P) =ᶠ[𝓝 xs] F₂ := by
    filter_upwards [e₁.eventually_nhds, near] with u hu hu'
    rw [Filter.EventuallyEq.deriv_eq hu, (d₁ u hu').deriv]
  have h0 : τ - η * X xs = 0 := sub_eq_zero.2 hτs
  have xsA : xs ∈ Ioo (-1 + ε) (1 - ε) := mem_of_mem_nhds near
  have d₂ : HasDerivAt F₂ !₂[-((p + q) * deriv (deriv s) xs),
      η * (p + q) * deriv (deriv s) xs * cornerRamp ε xs +
        3 * η * (p + q) * deriv s xs * s xs] xs := by
    refine (hasDerivAt_pair ((hsdd xs).const_mul (p + q)).neg
      (((((hsdd xs).const_mul (η * (p + q))).mul (hasDerivAt_cornerRamp_slope hε xs)).add
        (((((hsd xs).const_mul (p + q)).const_sub p).const_mul (-(2 * η))).mul (hsd xs))).add
      ((((h.hasDerivAt_first xsA).1.const_mul η).const_sub τ).mul (hsdd xs)))).congr_deriv ?_
    ext i
    fin_cases i
    · simp
    · simp
      linear_combination (deriv (deriv s) xs) * h0 + (-3 * η * deriv s xs) * hs'
  have P2 : iteratedDeriv 2 P xs = F₂ xs := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact e₂.eq_of_nhds
  have P3 : iteratedDeriv 3 P xs = deriv F₂ xs := by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
    exact e₂.deriv_eq
  rw [P2, P3, d₂.deriv, (h.hasDerivAt_first xsA).2.1.deriv]
  have hpq : 0 < p + q := by linarith [h.q_pos, h.q_lt]
  have hsxs : 0 < s xs := by
    by_contra g
    have := mul_le_mul_of_nonneg_left (not_lt.1 g) hpq.le
    linarith [h.q_pos, h.q_lt]
  simp [F₂, h0, hs', planeDet, ← hsdef]
  refine ⟨⟨hsxs.ne', hpq.ne', hspos.ne'⟩, fun e => ?_⟩
  have : 3 * η * ((p + q) * deriv s xs) ^ 2 * s xs = 0 := by linear_combination -e
  have h' : 0 < 3 * η * ((p + q) * deriv s xs) ^ 2 * s xs :=
    mul_pos (mul_pos (mul_pos three_pos h.slope_pos) (pow_pos (mul_pos hpq hspos) 2)) hsxs
  linarith

end IsFoldData

/-- **The fold model.**  For small roundings, shifts and slopes the model has one critical point,
at one shift only and then a proper cusp; its double points separate this point, are transversal
and, before the second corner, lie where `η X` is the shift. -/
theorem exists_fold_model {p q b : ℝ} (hq : 0 < q) (hqp : q < p) (hb : 0 < b) :
    ∃ δ > 0, δ < 1 / 4 ∧ ∀ ε τ η : ℝ, 0 < ε → ε < δ → |τ| < δ → 0 < η → η < δ →
      ∀ X S₀ H : ℝ → ℝ,
      (∀ x ∈ Icc (-1 + ε) (1 - ε), X x = cornerArc ε 0 p (-q) x ∧ S₀ x = 0 ∧
        H x = cornerRamp ε x) →
      (∀ x ∈ Icc ε (2 - ε), X x = cornerArc ε (-q) (-q) 0 (x - 1) ∧
        S₀ x = b * cornerRamp ε (x - 1) ∧ H x = cornerArc ε (1 : ℝ) 1 (-1) (x - 1)) →
      ∀ P : ℝ → EuclideanSpace ℝ (Fin 2),
      (P = fun x => !₂[X x, S₀ x + (τ - η * X x) * H x]) →
      ∃ xs ∈ Ioo (-ε) ε,
        (∀ x ∈ Icc (-1 + 2 * ε) (1 + δ), deriv P x = 0 ↔ x = xs ∧ τ = η * X xs) ∧
        (∀ x ∈ Icc (-1 + 2 * ε) (1 + δ), ∀ y ∈ Icc (-1 + 2 * ε) (1 + δ), x < y → P x = P y →
          planeDet (deriv P x) (deriv P y) ≠ 0 ∧ x < xs ∧ xs < y ∧
            (y ≤ 1 - ε → τ = η * X y)) ∧
        (τ = η * X xs → planeDet !₂[0, deriv H xs] (iteratedDeriv 2 P xs) ≠ 0 ∧
          planeDet (iteratedDeriv 2 P xs) (iteratedDeriv 3 P xs) ≠ 0) := by
  have hp : 0 < p := hq.trans hqp
  obtain ⟨δ, hδ, hd₁, hd₂, hd₃⟩ : ∃ δ > 0, δ ≤ 1 / 16 ∧ p * δ ≤ q / 2 ∧
      δ * (2 + 4 * q) ≤ b := by
    refine ⟨min (1 / 16) (min (q / (2 * p)) (b / (2 + 4 * q))),
      lt_min (by norm_num) (lt_min (by positivity) (by positivity)), min_le_left _ _, ?_, ?_⟩
    · calc p * _ ≤ p * (q / (2 * p)) :=
            mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) hp.le
        _ = q / 2 := by field_simp
    · calc _ ≤ b / (2 + 4 * q) * (2 + 4 * q) := mul_le_mul_of_nonneg_right
            ((min_le_right _ _).trans (min_le_right _ _)) (by positivity)
        _ = b := by field_simp
  refine ⟨δ, hδ, by linarith, fun ε τ η hε hεδ hτ hη hηδ X S₀ H h₁ h₂ P hP => ?_⟩
  have h : IsFoldData δ p q b ε τ η X S₀ H P :=
    ⟨hq, hqp, hb, hd₁, hd₂, hd₃, hε, hεδ, hτ, hη, hηδ, h₁, h₂, hP⟩
  obtain ⟨xs, hxs, hs', up, down⟩ := h.exists_turn
  exact ⟨xs, hxs, fun x hx => h.deriv_eq_zero_iff hxs hs' up down hx,
    fun x hx y hy hxy e => h.transversal hxs up down hx hy hxy e, h.cusp hxs hs'⟩

end LowDimensionalTopology
