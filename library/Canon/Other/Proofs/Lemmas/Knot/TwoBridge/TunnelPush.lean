import Canon.Other.Proofs.Lemmas.Knot.Isotopy.Flow
import Canon.Other.Proofs.Lemmas.Knot.TwoBridge.PlatModel

/-!
# Pushing the lower half space into the upper one off a tunnel

The tunnel of the two circles is the segment that joins their lowest points, with a ray from its
middle to infinity. A compact set that meets neither the circles nor the tunnel below the plane is
carried above the plane by an ambient isotopy that fixes the circles and everything at heights
`≥ 1/8`: a turn about the axis of the circles away from the tunnel, a push along the axis past the
segment, a shrinking towards the axis and a lift.

## Main results

* `Canon.PlatModel.exists_tunnelPush`
-/

noncomputable section

open scoped ContDiff Topology
open Real Set Filter Function

namespace Canon.PlatModel

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The segment joining the lowest points of the two circles, and the ray below its middle. -/
def tunnel : Set E :=
  {q | q 0 = 0 ∧ (q 2 = -1 ∧ q 1 ^ 2 ≤ 1 ∨ q 1 = 0 ∧ q 2 ≤ -1)}

/-- The squared distance from the `y`-axis. -/
def axisSq (q : E) : ℝ := q 0 ^ 2 + q 2 ^ 2

lemma continuous_axisSq : Continuous axisSq := by unfold axisSq; fun_prop

/-- A function of the squared radius and the height along the axis that vanishes exactly at the
two circles. -/
def circleGauge (q : E) : ℝ :=
  ((axisSq q - 1) ^ 2 + (q 1 - 1) ^ 2) * ((axisSq q - 1) ^ 2 + (q 1 + 1) ^ 2)

/-- A function of the squared radius and the height along the axis that vanishes exactly on the
band between the two circles. -/
def bandGauge (q : E) : ℝ :=
  (axisSq q - 1) ^ 2 + (expNegInvGlue (q 1 - 1) + expNegInvGlue (-1 - q 1))

lemma contDiff_axisSq : ContDiff ℝ ∞ axisSq := by unfold axisSq; fun_prop

lemma contDiff_circleGauge : ContDiff ℝ ∞ circleGauge := by
  have h := contDiff_axisSq
  unfold circleGauge
  fun_prop

lemma contDiff_bandGauge : ContDiff ℝ ∞ bandGauge := by
  have h := contDiff_axisSq
  have he : ContDiff ℝ ∞ expNegInvGlue := expNegInvGlue.contDiff
  unfold bandGauge
  fun_prop

lemma bandGauge_nonneg (q : E) : 0 ≤ bandGauge q :=
  add_nonneg (sq_nonneg _) (add_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _))

lemma circleGauge_pos {q : E} (hq : q ∉ cups) : 0 < circleGauge q := by
  refine lt_of_le_of_ne (by unfold circleGauge; positivity) fun h => hq ?_
  rcases mul_eq_zero.1 h.symm with e | e <;>
  · obtain ⟨e1, e2⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 e
    rw [sq_eq_zero_iff] at e1 e2
    exact ⟨sub_eq_zero.1 e1, sq_eq_one_iff.2 (by first | exact .inl (by linarith) | exact .inr (by linarith))⟩

lemma axisSq_of_mem_cups {q : E} (hq : q ∈ cups) : axisSq q = 1 := hq.1

lemma circleGauge_of_mem_cups {q : E} (hq : q ∈ cups) : circleGauge q = 0 := by
  rcases sq_eq_one_iff.1 hq.2 with h | h <;> simp [circleGauge, axisSq_of_mem_cups hq, h]

lemma bandGauge_of_mem_cups {q : E} (hq : q ∈ cups) : bandGauge q = 0 := by
  rcases sq_eq_one_iff.1 hq.2 with h | h <;>
    simp [bandGauge, axisSq_of_mem_cups hq, h, expNegInvGlue.zero_iff_nonpos]

lemma bandGauge_pos_iff {q : E} : 0 < bandGauge q ↔ ¬(axisSq q = 1 ∧ q 1 ^ 2 ≤ 1) := by
  constructor
  · rintro h ⟨h1, h2⟩
    obtain ⟨hl, hu⟩ := abs_le.1 ((sq_le_one_iff_abs_le_one _).1 h2)
    simp [bandGauge, h1, expNegInvGlue.zero_of_nonpos (show q 1 - 1 ≤ 0 by linarith),
      expNegInvGlue.zero_of_nonpos (show -1 - q 1 ≤ 0 by linarith)] at h
  · refine fun h => lt_of_le_of_ne (bandGauge_nonneg q) fun h0 => h ?_
    obtain ⟨e1, e2⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _)
      (add_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _))).1 h0.symm
    obtain ⟨e3, e4⟩ := (add_eq_zero_iff_of_nonneg (expNegInvGlue.nonneg _)
      (expNegInvGlue.nonneg _)).1 e2
    rw [expNegInvGlue.zero_iff_nonpos] at e3 e4
    rw [sq_eq_zero_iff] at e1
    exact ⟨sub_eq_zero.1 e1, by nlinarith⟩

/-- Moving away from the middle along the axis does not lower the band gauge. -/
lemma bandGauge_mono {p q : E} (hs : axisSq q = axisSq p) (hy : p 1 ^ 2 ≤ q 1 ^ 2) :
    bandGauge p ≤ bandGauge q := by
  have h : ∀ x : ℝ, expNegInvGlue (x - 1) + expNegInvGlue (-1 - x) = expNegInvGlue (|x| - 1) := by
    intro x
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx, expNegInvGlue.zero_of_nonpos (x := -1 - x) (by linarith), add_zero]
    · rw [abs_of_nonpos hx, expNegInvGlue.zero_of_nonpos (x := x - 1) (by linarith), zero_add]
      congr 1
      ring
  rw [bandGauge, bandGauge, hs, h, h]
  gcongr
  exact expNegInvGlue.monotone (by linarith [sq_le_sq.1 hy])

/-- The cut-off in height: one at heights `≤ 1/16`, zero at heights `≥ 1/8`. -/
def lowCutoff (q : E) : ℝ := smoothTransition ((1 / 8 - q 2) / (1 / 8 - 1 / 16))

lemma lowCutoff_of_le {q : E} (h : q 2 ≤ 1 / 16) : lowCutoff q = 1 :=
  smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by norm_num)]; linarith)

lemma lowCutoff_of_ge {q : E} (h : 1 / 8 ≤ q 2) : lowCutoff q = 0 :=
  smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))

lemma contDiff_lowCutoff : ContDiff ℝ ∞ lowCutoff :=
  smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_euclidean.1 contDiff_id 2)).div_const _)

/-- The cut-off far from the origin: one where the squared length is at most `R`. -/
def farCutoff (R : ℝ) (q : E) : ℝ := smoothTransition (R + 1 - (axisSq q + q 1 ^ 2))

lemma farCutoff_of_le {R : ℝ} {q : E} (h : axisSq q + q 1 ^ 2 ≤ R) : farCutoff R q = 1 :=
  smoothTransition.one_of_one_le (by linarith)

lemma contDiff_farCutoff (R : ℝ) : ContDiff ℝ ∞ (farCutoff R) := by
  have h := contDiff_axisSq
  exact smoothTransition.contDiff.comp (contDiff_const.sub (h.add
    ((contDiff_euclidean.1 contDiff_id 1).pow 2)))

lemma hasCompactSupport_farCutoff (R : ℝ) : HasCompactSupport (farCutoff R) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : E) (|R| + 1)) fun q hq => ?_
  refine smoothTransition.zero_of_nonpos ?_
  rw [mem_closedBall_zero_iff, not_le] at hq
  have hn : ‖q‖ ^ 2 = axisSq q + q 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [axisSq]
    ring
  nlinarith [abs_nonneg R, le_abs_self R, mul_self_le_mul_self (by positivity : 0 ≤ |R| + 1) hq.le]

/-- A field that turns space about the axis, faster away from the vertical plane through it. -/
def turnField (R : ℝ) (q : E) : E :=
  (farCutoff R q * lowCutoff q * circleGauge q * q 0) • !₂[-q 2, 0, q 0]

/-- A field that pushes space along the axis away from the middle. -/
def spreadField (R : ℝ) (q : E) : E :=
  (farCutoff R q * lowCutoff q * bandGauge q * q 1) • !₂[0, 1, 0]

/-- A field that shrinks space towards the axis. -/
def shrinkField (R : ℝ) (q : E) : E :=
  -((farCutoff R q * lowCutoff q * bandGauge q) • !₂[q 0, 0, q 2])

/-- A field that lifts space near the axis. -/
def liftField (R : ℝ) (q : E) : E :=
  (farCutoff R q * lowCutoff q * smoothTransition ((1 / 2 - axisSq q) / (1 / 2 - 1 / 4))) •
    !₂[0, 0, 1]

/-- A smooth field that vanishes on the circles and at heights `≥ 1/8`. -/
structure IsLowField (V : E → E) : Prop where
  smooth : ContDiff ℝ ∞ V
  compact : HasCompactSupport V
  eq_zero : ∀ q, q ∈ cups ∨ 1 / 8 ≤ q 2 → V q = 0

lemma isLowField_smul (R : ℝ) {a : E → ℝ} {v : E → E} (ha : ContDiff ℝ ∞ a) (hv : ContDiff ℝ ∞ v)
    (h0 : ∀ q ∈ cups, a q = 0) : IsLowField fun q => (farCutoff R q * lowCutoff q * a q) • v q where
  smooth := (((contDiff_farCutoff R).mul contDiff_lowCutoff).mul ha).smul hv
  compact := (((hasCompactSupport_farCutoff R).mul_right).mul_right).smul_right
  eq_zero q hq := by
    rcases hq with hq | hq
    · simp [h0 q hq]
    · simp [lowCutoff_of_ge hq]

lemma isLowField_turnField (R : ℝ) : IsLowField (turnField R) := by
  have h := isLowField_smul R (a := fun q => circleGauge q * q 0) (v := fun q => !₂[-q 2, 0, q 0])
    (contDiff_circleGauge.mul (contDiff_euclidean.1 contDiff_id 0))
    (contDiff_euclidean.2 fun i => by fin_cases i <;> simp <;> fun_prop)
    (fun q hq => by simp [circleGauge_of_mem_cups hq])
  unfold turnField
  simpa only [mul_assoc] using h

lemma isLowField_spreadField (R : ℝ) : IsLowField (spreadField R) := by
  have h := isLowField_smul R (a := fun q => bandGauge q * q 1) (v := fun _ => !₂[0, 1, 0])
    (contDiff_bandGauge.mul (contDiff_euclidean.1 contDiff_id 1)) contDiff_const
    (fun q hq => by simp [bandGauge_of_mem_cups hq])
  unfold spreadField
  simpa only [mul_assoc] using h

lemma isLowField_shrinkField (R : ℝ) : IsLowField (shrinkField R) := by
  have h := isLowField_smul R (v := fun q => -!₂[q 0, 0, q 2]) contDiff_bandGauge
    (contDiff_euclidean.2 fun i => by fin_cases i <;> simp <;> fun_prop)
    (fun q hq => bandGauge_of_mem_cups hq)
  unfold shrinkField
  simpa only [smul_neg] using h

lemma isLowField_liftField (R : ℝ) : IsLowField (liftField R) := by
  have hs := contDiff_axisSq
  exact isLowField_smul R (smoothTransition.contDiff.comp ((contDiff_const.sub hs).div_const _))
    contDiff_const fun q hq => smoothTransition.zero_of_nonpos
      (by rw [axisSq_of_mem_cups hq]; norm_num)

/-- The flow of a field of this kind fixes the circles and the heights `≥ 1/8`. -/
lemma IsLowField.fixed {V : E → E} (hV : IsLowField V) {ψ : AmbientIsotopy}
    (hψ : ψ.FlowsAlong V) (t : ℝ) {q : E} (hq : q ∈ cups ∨ 1 / 8 ≤ q 2) : ψ.toFun t q = q :=
  hψ.toFun_eq_self hV.smooth hV.compact (hV.eq_zero q hq) t

variable {ψ : AmbientIsotopy} {V : E → E}

/-- A coordinate along a trajectory. -/
lemma hasDerivAt_coord (hψ : ψ.FlowsAlong V) (p : E) (i : Fin 3) (t : ℝ) :
    HasDerivAt (fun u => ψ.toFun u p i) (V (ψ.toFun t p) i) t :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t (hψ p t)

/-- The squared distance from the axis along a trajectory. -/
lemma hasDerivAt_axisSq (hψ : ψ.FlowsAlong V) (p : E) (t : ℝ) :
    HasDerivAt (fun u => axisSq (ψ.toFun u p))
      (2 * (ψ.toFun t p 0 * V (ψ.toFun t p) 0 + ψ.toFun t p 2 * V (ψ.toFun t p) 2)) t := by
  refine (((hasDerivAt_coord hψ p 0 t).fun_pow 2).fun_add
    ((hasDerivAt_coord hψ p 2 t).fun_pow 2)).congr_deriv ?_
  push_cast
  ring

lemma le_of_deriv_nonneg {h h' : ℝ → ℝ} (hd : ∀ t, HasDerivAt h (h' t) t)
    {a b : ℝ} (hab : a ≤ b) (h0 : ∀ t, a ≤ t → 0 ≤ h' t) : h a ≤ h b :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici a) (fun t _ => (hd t).continuousAt.continuousWithinAt)
    (fun t _ => (hd t).hasDerivWithinAt) (fun t ht => h0 t (le_of_lt (by simpa using ht)))
    self_mem_Ici hab hab

lemma exists_lt_of_deriv_ge {h h' : ℝ → ℝ} (hd : ∀ t, HasDerivAt h (h' t) t) {c : ℝ} (hc : 0 < c)
    (h0 : ∀ t, 0 ≤ t → c ≤ h' t) (B : ℝ) : ∃ t, 0 ≤ t ∧ B < h t := by
  refine ⟨max 0 ((B - h 0) / c) + 1, by positivity, ?_⟩
  have h1 : h 0 - c * 0 ≤ h (max 0 ((B - h 0) / c) + 1) - c * (max 0 ((B - h 0) / c) + 1) :=
    le_of_deriv_nonneg (h := fun t => h t - c * t) (h' := fun t => h' t - c)
      (fun t => (hd t).fun_sub (by simpa using (hasDerivAt_id t).const_mul c)) (by positivity)
      fun t ht => by linarith [h0 t ht]
  have h2 : B - h 0 ≤ c * max 0 ((B - h 0) / c) := by
    rw [← div_le_iff₀' hc]
    exact le_max_right _ _
  linarith

/-- An isotopy that fixes the circles and the heights `≥ 1/8` at all times. -/
def IsLowIsotopy (ψ : AmbientIsotopy) : Prop :=
  ∀ t q, q ∈ cups ∨ 1 / 8 ≤ q 2 → ψ.toFun t q = q

/-- If each point of a compact set flows into an open set that trajectories do not leave, all of
it is inside at one time, made time one. -/
lemma exists_stage {C U : Set E} (hC : IsCompact C) (hU : IsOpen U) (hV : IsLowField V)
    (hψ : ψ.FlowsAlong V) (hreach : ∀ p ∈ C, ∃ t, 0 ≤ t ∧ ψ.toFun t p ∈ U)
    (hstay : ∀ p a b, a ≤ b → ψ.toFun a p ∈ U → ψ.toFun b p ∈ U) :
    ∃ φ : AmbientIsotopy, IsLowIsotopy φ ∧ MapsTo (φ.toFun 1) C U := by
  obtain ⟨n, hn⟩ := hC.elim_directed_cover (fun n : ℕ => ψ.toFun n ⁻¹' U)
    (fun n => hU.preimage (ψ.smooth_at n).continuous) (fun p hp => by
      obtain ⟨t, ht, htU⟩ := hreach p hp
      obtain ⟨n, hn⟩ := exists_nat_ge t
      exact mem_iUnion.2 ⟨n, hstay p t n hn htU⟩)
    (Monotone.directed_le fun m n hmn p hp => hstay p m n (by exact_mod_cast hmn) hp)
  refine ⟨⟨fun t => ψ.toFun (n * t), fun t => ψ.invFun (n * t),
    ψ.smooth.comp ((contDiff_fst.const_smul (n : ℝ)).prodMk contDiff_snd),
    ψ.smooth_inv.comp ((contDiff_fst.const_smul (n : ℝ)).prodMk contDiff_snd),
    fun t => ψ.left_inv _, fun t => ψ.right_inv _, fun q => by simp [ψ.map_zero]⟩,
    fun t q hq => hV.fixed hψ _ hq, fun p hp => ?_⟩
  show ψ.toFun (n * 1) p ∈ U
  rw [mul_one]
  exact hn hp

/-- Points outside the band between the circles and the ray behind it. -/
def spreadable : Set E :=
  {q | 0 < q 2} ∪ {q | ¬(axisSq q = 1 ∧ q 1 ^ 2 ≤ 1 ∨ q 1 = 0 ∧ 1 ≤ axisSq q)}

/-- Points that shrink to the axis. -/
def shrinkable : Set E := {q | 0 < q 2} ∪ {q | axisSq q < 1 ∨ 9 / 4 < q 1 ^ 2}

/-- Points that rise above the plane. -/
def liftable : Set E := {q | 0 < q 2} ∪ {q | axisSq q < 1 / 4}

lemma continuous_coord (i : Fin 3) : Continuous fun q : E => q i := by fun_prop

lemma isOpen_spreadable : IsOpen spreadable :=
  (isOpen_lt continuous_const (continuous_coord 2)).union
    (IsClosed.isOpen_compl (s := {q : E | axisSq q = 1 ∧ q 1 ^ 2 ≤ 1 ∨ q 1 = 0 ∧ 1 ≤ axisSq q})
      (self := ((isClosed_eq continuous_axisSq continuous_const).inter
        (isClosed_le ((continuous_coord 1).pow 2) continuous_const)).union
      ((isClosed_eq (continuous_coord 1) continuous_const).inter
        (isClosed_le continuous_const continuous_axisSq))))

lemma isOpen_shrinkable : IsOpen shrinkable :=
  (isOpen_lt continuous_const (by fun_prop)).union
    ((isOpen_lt continuous_axisSq continuous_const).union
      (isOpen_lt continuous_const ((continuous_coord 1).pow 2)))

lemma isOpen_liftable : IsOpen liftable :=
  (isOpen_lt continuous_const (by fun_prop)).union (isOpen_lt continuous_axisSq continuous_const)

lemma exists_bound {C : Set E} (hC : IsCompact C) :
    ∃ R, ∀ q ∈ C, axisSq q + q 1 ^ 2 ≤ R := by
  obtain ⟨R, hR⟩ := hC.bddAbove_image (f := fun q : E => axisSq q + q 1 ^ 2)
    (continuous_axisSq.add (by fun_prop)).continuousOn
  exact ⟨R, fun q hq => hR (mem_image_of_mem _ hq)⟩

/-- The turn: off the circles and the tunnel, below the plane, points leave the plane of the
tunnel or are already off the band and the ray. -/
lemma exists_turn {C : Set E} (hC : IsCompact C)
    (h : ∀ q ∈ C, q 2 ≤ 0 → q ∉ cups ∧ q ∉ tunnel) :
    ∃ φ : AmbientIsotopy, IsLowIsotopy φ ∧ MapsTo (φ.toFun 1) C spreadable := by
  obtain ⟨R, hR⟩ := exists_bound hC
  obtain ⟨ψ, hψ, -⟩ := AmbientIsotopy.exists_flowsAlong (isLowField_turnField R).smooth
    (isLowField_turnField R).compact
  have hs : ∀ p t, axisSq (ψ.toFun t p) = axisSq p := fun p t => by
    have := is_const_of_deriv_eq_zero (fun u => (hasDerivAt_axisSq hψ p u).differentiableAt)
      (fun u => ((hasDerivAt_axisSq hψ p u).congr_deriv (by simp [turnField]; ring)).deriv) t 0
    simpa [ψ.map_zero] using this
  have hy : ∀ p t, ψ.toFun t p 1 = p 1 := fun p t => by
    have := is_const_of_deriv_eq_zero (fun u => (hasDerivAt_coord hψ p 1 u).differentiableAt)
      (fun u => ((hasDerivAt_coord hψ p 1 u).congr_deriv (by simp [turnField])).deriv) t 0
    simpa [ψ.map_zero] using this
  have hz : ∀ q, turnField R q 2 = farCutoff R q * lowCutoff q * circleGauge q * q 0 ^ 2 :=
    fun q => by simp [turnField]; ring
  have hz0 : ∀ q, 0 ≤ turnField R q 2 := fun q => by
    rw [hz]
    exact mul_nonneg (mul_nonneg (mul_nonneg (smoothTransition.nonneg _)
      (smoothTransition.nonneg _)) (by unfold circleGauge; positivity)) (sq_nonneg _)
  refine exists_stage hC isOpen_spreadable (isLowField_turnField R) hψ (fun p hp => ?_)
    fun p a b hab ha => ?_
  · by_cases hp1 : p ∈ spreadable
    · exact ⟨0, le_rfl, by rwa [ψ.map_zero]⟩
    have hbad : p 2 ≤ 0 ∧ (axisSq p = 1 ∧ p 1 ^ 2 ≤ 1 ∨ p 1 = 0 ∧ 1 ≤ axisSq p) :=
      ⟨not_lt.1 fun e => hp1 (.inl e), not_not.1 fun e => hp1 (.inr e)⟩
    obtain ⟨hcup, htun⟩ := h p hp hbad.1
    have hx0 : p 0 ≠ 0 := fun hx => by
      have hs2 : axisSq p = p 2 ^ 2 := by simp [axisSq, hx]
      refine htun ⟨hx, ?_⟩
      rcases hbad.2 with ⟨e, hy2⟩ | ⟨hy0, hle⟩
      · refine .inl ⟨?_, hy2⟩
        rw [hs2] at e
        exact (sq_eq_one_iff.1 e).resolve_left fun e' => by linarith [hbad.1]
      · refine .inr ⟨hy0, ?_⟩
        rw [hs2] at hle
        nlinarith [hbad.1]
    by_contra! hnot
    have hzle : ∀ t, 0 ≤ t → ψ.toFun t p 2 ≤ 0 := fun t ht =>
      not_lt.1 fun hlt => hnot t ht (.inl hlt)
    have hk : ∀ t, circleGauge (ψ.toFun t p) = circleGauge p := fun t => by
      simp [circleGauge, hs, hy]
    have hfar : ∀ t, farCutoff R (ψ.toFun t p) = 1 := fun t =>
      farCutoff_of_le (by rw [hs, hy]; exact hR p hp)
    have hsq : ∀ t, 0 ≤ t → p 0 ^ 2 ≤ ψ.toFun t p 0 ^ 2 := fun t ht => by
      have := le_of_deriv_nonneg (fun u => (hasDerivAt_coord hψ p 0 u).fun_pow 2) ht fun u hu => by
        have hc : (0 : ℝ) ≤ circleGauge (ψ.toFun u p) := by unfold circleGauge; positivity
        simp [turnField, hfar, lowCutoff_of_le (show ψ.toFun u p 2 ≤ 1 / 16 by linarith [hzle u hu])]
        nlinarith [mul_nonneg (mul_nonneg hc (sq_nonneg (ψ.toFun u p 0)))
          (neg_nonneg.2 (hzle u hu))]
      simpa [ψ.map_zero] using this
    obtain ⟨t, ht, hlt⟩ := exists_lt_of_deriv_ge (fun u => hasDerivAt_coord hψ p 2 u)
      (mul_pos (circleGauge_pos hcup) (pow_two_pos_of_ne_zero hx0)) (fun u hu => by
        rw [hz, hfar, hk, lowCutoff_of_le (by linarith [hzle u hu]), one_mul, one_mul]
        exact mul_le_mul_of_nonneg_left (hsq u hu) (by unfold circleGauge; positivity)) 0
    linarith [hzle t ht]
  · rcases ha with ha | ha
    · exact .inl (lt_of_lt_of_le ha
        (le_of_deriv_nonneg (fun u => hasDerivAt_coord hψ p 2 u) hab fun u _ => hz0 _))
    · exact .inr (by simpa [mem_ofPred_eq, hs, hy] using ha)

/-- The push along the axis. -/
lemma exists_spread {C : Set E} (hC : IsCompact C) (h : C ⊆ spreadable) :
    ∃ φ : AmbientIsotopy, IsLowIsotopy φ ∧ MapsTo (φ.toFun 1) C shrinkable := by
  obtain ⟨R₀, hR₀⟩ := exists_bound hC
  set R := R₀ + 9 / 4 with hR
  obtain ⟨ψ, hψ, -⟩ := AmbientIsotopy.exists_flowsAlong (isLowField_spreadField R).smooth
    (isLowField_spreadField R).compact
  have hc : ∀ (i : Fin 3), i ≠ 1 → ∀ p t, ψ.toFun t p i = p i := fun i hi p t => by
    have := is_const_of_deriv_eq_zero (fun u => (hasDerivAt_coord hψ p i u).differentiableAt)
      (fun u => ((hasDerivAt_coord hψ p i u).congr_deriv (by
        fin_cases i <;> simp [spreadField] at hi ⊢)).deriv) t 0
    simpa [ψ.map_zero] using this
  have hs : ∀ p t, axisSq (ψ.toFun t p) = axisSq p := fun p t => by
    simp [axisSq, hc 0 (by decide), hc 2 (by decide)]
  have hd : ∀ p t, HasDerivAt (fun u => ψ.toFun u p 1 ^ 2) (2 * (farCutoff R (ψ.toFun t p) *
      lowCutoff (ψ.toFun t p) * bandGauge (ψ.toFun t p)) * ψ.toFun t p 1 ^ 2) t := fun p t =>
    ((hasDerivAt_coord hψ p 1 t).fun_pow 2).congr_deriv (by simp [spreadField]; ring)
  have hmono : ∀ p a b, a ≤ b → ψ.toFun a p 1 ^ 2 ≤ ψ.toFun b p 1 ^ 2 := fun p a b hab =>
    le_of_deriv_nonneg (hd p) hab fun u _ => mul_nonneg (mul_nonneg zero_le_two (mul_nonneg
      (mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _)) (bandGauge_nonneg _)))
      (sq_nonneg _)
  refine exists_stage hC isOpen_shrinkable (isLowField_spreadField R) hψ (fun p hp => ?_)
    fun p a b hab ha => ?_
  · by_cases hp2 : p ∈ shrinkable
    · exact ⟨0, le_rfl, by rwa [ψ.map_zero]⟩
    simp only [shrinkable, mem_union, mem_ofPred_eq, not_or, not_lt] at hp2
    obtain ⟨hz, hs1, hy9⟩ := hp2
    have hgood := (h hp).resolve_left (not_lt.2 hz)
    simp only [mem_ofPred_eq, not_or, not_and] at hgood
    have hy0 : p 1 ≠ 0 := fun e => hgood.2 e hs1
    have hg : 0 < bandGauge p := bandGauge_pos_iff.2 fun e => hgood.1 e.1 e.2
    by_contra! hnot
    have hle : ∀ t, 0 ≤ t → ψ.toFun t p 1 ^ 2 ≤ 9 / 4 := fun t ht =>
      not_lt.1 fun hlt => hnot t ht (.inr (.inr hlt))
    obtain ⟨t, ht, hlt⟩ := exists_lt_of_deriv_ge (hd p) (c := 2 * bandGauge p * p 1 ^ 2)
      (by positivity) (fun u hu => by
        have hfar : farCutoff R (ψ.toFun u p) = 1 := farCutoff_of_le (by
          rw [hs, hR]; linarith [hle u hu, hR₀ p hp, sq_nonneg (p 1)])
        have hy' : p 1 ^ 2 ≤ ψ.toFun u p 1 ^ 2 := by simpa [ψ.map_zero] using hmono p 0 u hu
        rw [hfar, lowCutoff_of_le (by rw [hc 2 (by decide)]; linarith), one_mul, one_mul]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (bandGauge_mono (hs p u) hy') zero_le_two) hy'
          (sq_nonneg _) (mul_nonneg zero_le_two (bandGauge_nonneg _))) (9 / 4)
    linarith [hle t ht]
  · rcases ha with ha | ha | ha
    · exact .inl (by simpa [mem_ofPred_eq, hc 2 (by decide)] using ha)
    · exact .inr (.inl (by simpa [hs] using ha))
    · exact .inr (.inr (lt_of_lt_of_le ha (hmono p a b hab)))

/-- The shrinking towards the axis. -/
lemma exists_shrink {C : Set E} (hC : IsCompact C) (h : C ⊆ shrinkable) :
    ∃ φ : AmbientIsotopy, IsLowIsotopy φ ∧ MapsTo (φ.toFun 1) C liftable := by
  obtain ⟨R, hR⟩ := exists_bound hC
  obtain ⟨ψ, hψ, -⟩ := AmbientIsotopy.exists_flowsAlong (isLowField_shrinkField R).smooth
    (isLowField_shrinkField R).compact
  set a : E → ℝ := fun q => farCutoff R q * lowCutoff q * bandGauge q with hadef
  have ha0 : ∀ q, 0 ≤ a q := fun q => mul_nonneg
    (mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _)) (bandGauge_nonneg _)
  have hy : ∀ p t, ψ.toFun t p 1 = p 1 := fun p t => by
    have := is_const_of_deriv_eq_zero (fun u => (hasDerivAt_coord hψ p 1 u).differentiableAt)
      (fun u => ((hasDerivAt_coord hψ p 1 u).congr_deriv (by simp [shrinkField])).deriv) t 0
    simpa [ψ.map_zero] using this
  have hd : ∀ p t, HasDerivAt (fun u => axisSq (ψ.toFun u p))
      (-(2 * a (ψ.toFun t p) * axisSq (ψ.toFun t p))) t := fun p t =>
    (hasDerivAt_axisSq hψ p t).congr_deriv (by simp [shrinkField, axisSq, a]; ring)
  have hanti : ∀ p u v, u ≤ v → axisSq (ψ.toFun v p) ≤ axisSq (ψ.toFun u p) := fun p u v huv => by
    have := le_of_deriv_nonneg (fun w => (hd p w).fun_neg) huv fun w _ => by
      rw [neg_neg]
      exact mul_nonneg (mul_nonneg zero_le_two (ha0 _)) (by unfold axisSq; positivity)
    linarith
  obtain ⟨M, hM⟩ : ∃ M, ∀ q, |a q| ≤ M := by
    have hc : HasCompactSupport a := ((hasCompactSupport_farCutoff R).mul_right).mul_right
    obtain ⟨M, hM⟩ := hc.exists_bound_of_continuous
      (((contDiff_farCutoff R).mul contDiff_lowCutoff).mul contDiff_bandGauge).continuous
    exact ⟨M, fun q => by simpa using hM q⟩
  have hpos : ∀ p u v, 0 < ψ.toFun u p 2 → 0 < ψ.toFun v p 2 := by
    intro p u v hu
    by_contra! hv
    obtain ⟨w, -, hw⟩ := intermediate_value_uIcc
      (a := u) (b := v) (f := fun s => ψ.toFun s p 2)
      (fun s _ => (hasDerivAt_coord hψ p 2 s).continuousAt.continuousWithinAt)
      (mem_uIcc.2 (.inr ⟨hv, hu.le⟩) : (0 : ℝ) ∈ _)
    have hzero := eq_zero_of_abs_deriv_le_mul (fun s => hasDerivAt_coord hψ p 2 s)
      (M := M) (fun s => by
        rw [show shrinkField R (ψ.toFun s p) 2 = -(a (ψ.toFun s p) * ψ.toFun s p 2) from by
          simp [shrinkField, a], abs_neg, abs_mul]
        exact mul_le_mul_of_nonneg_right (hM _) (abs_nonneg _)) (show ψ.toFun w p 2 = 0 from hw) u
    linarith
  refine exists_stage hC isOpen_liftable (isLowField_shrinkField R) hψ (fun p hp => ?_)
    fun p u v huv hu => ?_
  · by_cases hp3 : p ∈ liftable
    · exact ⟨0, le_rfl, by rwa [ψ.map_zero]⟩
    simp only [liftable, mem_union, mem_ofPred_eq, not_or, not_lt] at hp3
    have hgood := (h hp).resolve_left (not_lt.2 hp3.1)
    simp only [mem_ofPred_eq] at hgood
    by_contra! hnot
    have hle : ∀ t, 0 ≤ t → ψ.toFun t p 2 ≤ 0 := fun t ht =>
      not_lt.1 fun hlt => hnot t ht (.inl hlt)
    have hge : ∀ t, 0 ≤ t → 1 / 4 ≤ axisSq (ψ.toFun t p) := fun t ht =>
      not_lt.1 fun hlt => hnot t ht (.inr hlt)
    have hs0 : ∀ t, 0 ≤ t → axisSq (ψ.toFun t p) ≤ axisSq p := fun t ht => by
      simpa [ψ.map_zero] using hanti p 0 t ht
    obtain ⟨c, hc, hcle⟩ : ∃ c, 0 < c ∧ ∀ t, 0 ≤ t → c ≤ bandGauge (ψ.toFun t p) := by
      rcases hgood with hlt | hlt
      · exact ⟨(1 - axisSq p) ^ 2, pow_pos (by linarith) 2, fun t ht =>
          le_add_of_le_of_nonneg (by nlinarith [hs0 t ht])
            (add_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _))⟩
      · have hpos1 : 0 < expNegInvGlue (p 1 - 1) + expNegInvGlue (-1 - p 1) := by
          rcases lt_or_gt_of_ne (show p 1 ≠ 0 by intro e; rw [e] at hlt; norm_num at hlt)
            with e | e
          · exact add_pos_of_nonneg_of_pos (expNegInvGlue.nonneg _)
              (expNegInvGlue.pos_of_pos (by nlinarith))
          · exact add_pos_of_pos_of_nonneg (expNegInvGlue.pos_of_pos (by nlinarith))
              (expNegInvGlue.nonneg _)
        exact ⟨_, hpos1, fun t _ => by
          rw [bandGauge, hy]
          exact le_add_of_nonneg_left (sq_nonneg _)⟩
    obtain ⟨t, ht, hlt⟩ := exists_lt_of_deriv_ge (fun u => (hd p u).fun_neg) (c := c / 2)
      (by positivity) (fun u hu => by
        have hfar : farCutoff R (ψ.toFun u p) = 1 := farCutoff_of_le (by
          rw [hy]; linarith [hs0 u hu, hR p hp])
        simp only [a, hfar, lowCutoff_of_le (show ψ.toFun u p 2 ≤ 1 / 16 by linarith [hle u hu]),
          one_mul, neg_neg]
        nlinarith [mul_le_mul (hcle u hu) (hge u hu) (by norm_num) (bandGauge_nonneg _)]) 0
    linarith [hge t ht]
  · rcases hu with hu | hu
    · exact .inl (hpos p u v hu)
    · exact .inr (lt_of_le_of_lt (hanti p u v huv) hu)

/-- The lift near the axis. -/
lemma exists_lift {C : Set E} (hC : IsCompact C) (h : C ⊆ liftable) :
    ∃ φ : AmbientIsotopy, IsLowIsotopy φ ∧ MapsTo (φ.toFun 1) C {q | 0 < q 2} := by
  obtain ⟨R, hR⟩ := exists_bound hC
  obtain ⟨ψ, hψ, -⟩ := AmbientIsotopy.exists_flowsAlong (isLowField_liftField R).smooth
    (isLowField_liftField R).compact
  have hc : ∀ (i : Fin 3), i ≠ 2 → ∀ p t, ψ.toFun t p i = p i := fun i hi p t => by
    have := is_const_of_deriv_eq_zero (fun u => (hasDerivAt_coord hψ p i u).differentiableAt)
      (fun u => ((hasDerivAt_coord hψ p i u).congr_deriv (by
        fin_cases i <;> simp [liftField] at hi ⊢)).deriv) t 0
    simpa [ψ.map_zero] using this
  have hz : ∀ q, liftField R q 2 = farCutoff R q * lowCutoff q *
      smoothTransition ((1 / 2 - axisSq q) / (1 / 2 - 1 / 4)) := fun q => by simp [liftField]
  have hz0 : ∀ q, 0 ≤ liftField R q 2 := fun q => by
    rw [hz]
    exact mul_nonneg (mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _))
      (smoothTransition.nonneg _)
  refine exists_stage hC (isOpen_lt continuous_const (by fun_prop)) (isLowField_liftField R) hψ
    (fun p hp => ?_)
    fun p u v huv hu => lt_of_lt_of_le hu
      (le_of_deriv_nonneg (fun w => hasDerivAt_coord hψ p 2 w) huv fun w _ => hz0 _)
  by_cases hp4 : 0 < p 2
  · exact ⟨0, le_rfl, by simpa [ψ.map_zero] using hp4⟩
  have hs : axisSq p < 1 / 4 := (h hp).resolve_left hp4
  by_contra! hnot
  have hle : ∀ t, 0 ≤ t → ψ.toFun t p 2 ≤ 0 := fun t ht => not_lt.1 (hnot t ht)
  obtain ⟨t, ht, hlt⟩ := exists_lt_of_deriv_ge (fun u => hasDerivAt_coord hψ p 2 u) one_pos
    (fun u hu => by
      have hm : p 2 ≤ ψ.toFun u p 2 := by
        simpa [ψ.map_zero] using
          le_of_deriv_nonneg (fun w => hasDerivAt_coord hψ p 2 w) hu fun w _ => hz0 _
      have hsu : axisSq (ψ.toFun u p) ≤ axisSq p := by
        simp only [axisSq, hc 0 (by decide)]
        nlinarith [hle u hu]
      rw [hz, farCutoff_of_le (by rw [hc 1 (by decide)]; linarith [hR p hp]),
        lowCutoff_of_le (by linarith [hle u hu]), one_mul, one_mul,
        smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by norm_num)]; linarith)]) 0
  linarith [hle t ht]

/-- A compact set that meets neither the circles nor the tunnel below the plane is carried above
the plane by an isotopy that fixes the circles and the heights `≥ 1/8`. -/
theorem exists_tunnelPush {C : Set E} (hC : IsCompact C)
    (h : ∀ q ∈ C, q 2 ≤ 0 → q ∉ cups ∧ q ∉ tunnel) :
    ∃ φ : AmbientIsotopy, IsLowIsotopy φ ∧ MapsTo (φ.toFun 1) C {q | 0 < q 2} := by
  obtain ⟨φ₁, hf₁, h₁⟩ := exists_turn hC h
  have hC₁ := hC.image (φ₁.smooth_at 1).continuous
  obtain ⟨φ₂, hf₂, h₂⟩ := exists_spread hC₁ h₁.image_subset
  have hC₂ := hC₁.image (φ₂.smooth_at 1).continuous
  obtain ⟨φ₃, hf₃, h₃⟩ := exists_shrink hC₂ h₂.image_subset
  have hC₃ := hC₂.image (φ₃.smooth_at 1).continuous
  obtain ⟨φ₄, hf₄, h₄⟩ := exists_lift hC₃ h₃.image_subset
  refine ⟨((φ₁.trans φ₂).trans φ₃).trans φ₄, fun t q hq => ?_, fun q hq => ?_⟩
  · show φ₄.toFun t (φ₃.toFun t (φ₂.toFun t (φ₁.toFun t q))) = q
    rw [hf₁ t q hq, hf₂ t q hq, hf₃ t q hq, hf₄ t q hq]
  · exact h₄ (mem_image_of_mem _ (mem_image_of_mem _ (mem_image_of_mem _ hq)))

end Canon.PlatModel

end
