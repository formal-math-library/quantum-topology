import Canon.Models.TangleStacking.VerticalMove

open Set Topology
open scoped unitInterval

noncomputable section

namespace TangleStacking

/-- The admissible parameters of a ramp: positive end slopes `α`, `β`, and a transition width
`w ≤ ¼` small enough that the middle slope is positive. -/
def RampParams (α β w : ℝ) : Prop :=
  0 < α ∧ 0 < β ∧ 0 < w ∧ w ≤ 1 / 4 ∧ 3 * w * (α + β) < 2

/-- The middle slope of the ramp, chosen so that the ramp rises by `1` over `[0, 1]`. -/
def rampMid (α β w : ℝ) : ℝ := (1 - 3 * w * (α + β) / 2) / (1 - 3 * w)

/-- The ramp: slope `α`, then `rampMid α β w`, then `β`, joined by two smoothed corners. -/
def ramp (α β w x : ℝ) : ℝ :=
  α * x + (rampMid α β w - α) * corner w (x - w) +
    (β - rampMid α β w) * corner w (x - (1 - 2 * w))

/-- Admissible ramp parameters exist for all positive end slopes. -/
theorem exists_rampParams {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    RampParams α β (1 / (4 + 3 * (α + β))) := by
  have hpos : 0 < 4 + 3 * (α + β) := by linarith
  refine ⟨hα, hβ, by positivity, ?_, ?_⟩
  · rw [div_le_div_iff₀ hpos (by norm_num)]
    linarith
  · rw [show 3 * (1 / (4 + 3 * (α + β))) * (α + β) = 3 * (α + β) / (4 + 3 * (α + β)) by ring,
      div_lt_iff₀ hpos]
    linarith

/-- The middle slope of admissible parameters is positive. -/
theorem rampMid_pos {α β w : ℝ} (h : RampParams α β w) : 0 < rampMid α β w := by
  obtain ⟨-, -, -, hw4, hs⟩ := h
  unfold rampMid
  apply div_pos <;> linarith

/-- The defining equation of the middle slope. -/
theorem rampMid_mul {α β w : ℝ} (h : RampParams α β w) :
    rampMid α β w * (1 - 3 * w) = 1 - 3 * w * (α + β) / 2 := by
  obtain ⟨-, -, -, hw4, -⟩ := h
  unfold rampMid
  exact div_mul_cancel₀ _ (by linarith)

/-- The ramp is `x ↦ α x` on `x ≤ w`. -/
theorem ramp_of_le {α β w x : ℝ} (h : RampParams α β w) (hx : x ≤ w) : ramp α β w x = α * x := by
  obtain ⟨-, -, hw, hw4, -⟩ := h
  unfold ramp
  rw [corner_of_nonpos hw (by linarith), corner_of_nonpos hw (by linarith)]
  ring

/-- The ramp is `x ↦ 1 - β + β x` on `x ≥ 1 - w`. -/
theorem ramp_of_ge {α β w x : ℝ} (h : RampParams α β w) (hx : 1 - w ≤ x) :
    ramp α β w x = 1 - β + β * x := by
  have hm := rampMid_mul h
  obtain ⟨-, -, hw, hw4, -⟩ := h
  unfold ramp
  rw [corner_of_ge hw (by linarith), corner_of_ge hw (by linarith)]
  linear_combination hm

/-- The ramp fixes `0`. -/
theorem ramp_zero {α β w : ℝ} (h : RampParams α β w) : ramp α β w 0 = 0 := by
  rw [ramp_of_le h h.2.2.1.le, mul_zero]

/-- The ramp sends `1` to `1`. -/
theorem ramp_one {α β w : ℝ} (h : RampParams α β w) : ramp α β w 1 = 1 := by
  rw [ramp_of_ge h (by linarith [h.2.2.1]), mul_one]
  ring

/-- The derivative of the ramp: a blend of the slopes `α`, `m`, `β`. -/
theorem hasDerivAt_ramp (α β w x : ℝ) :
    HasDerivAt (ramp α β w) (α + (rampMid α β w - α) * Real.smoothTransition ((x - w) / w) +
      (β - rampMid α β w) * Real.smoothTransition ((x - (1 - 2 * w)) / w)) x := by
  have h1 : HasDerivAt (fun x => corner w (x - w)) (Real.smoothTransition ((x - w) / w)) x :=
    (hasDerivAt_corner w (x - w)).comp_sub_const x w
  have h2 : HasDerivAt (fun x => corner w (x - (1 - 2 * w)))
      (Real.smoothTransition ((x - (1 - 2 * w)) / w)) x :=
    (hasDerivAt_corner w (x - (1 - 2 * w))).comp_sub_const x (1 - 2 * w)
  have h0 : HasDerivAt (fun x : ℝ => α * x) α x := by
    simpa using (hasDerivAt_id x).const_mul α
  exact (h0.add (h1.const_mul _)).add (h2.const_mul _)

/-- The ramp is smooth. -/
theorem contDiff_ramp (α β w : ℝ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ramp α β w) := by
  unfold ramp
  exact ((contDiff_const.mul contDiff_id).add
    (contDiff_const.mul ((contDiff_corner w).comp (contDiff_id.sub contDiff_const)))).add
    (contDiff_const.mul ((contDiff_corner w).comp (contDiff_id.sub contDiff_const)))

/-- A convex combination of two positive numbers is positive. -/
theorem convex_comb_pos {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (h0 : 0 ≤ c) (h1 : c ≤ 1) :
    0 < a + (b - a) * c := by
  rcases h0.lt_or_eq with h | h
  · have : 0 ≤ (1 - c) * a := mul_nonneg (by linarith) ha.le
    nlinarith [mul_pos h hb]
  · rw [← h]
    simpa using ha

/-- The derivative of the ramp is positive. -/
theorem deriv_ramp_pos {α β w : ℝ} (h : RampParams α β w) (x : ℝ) :
    0 < deriv (ramp α β w) x := by
  have hm := rampMid_pos h
  obtain ⟨hα, hβ, hw, hw4, -⟩ := h
  rw [(hasDerivAt_ramp α β w x).deriv]
  set m := rampMid α β w
  by_cases hx : x ≤ 1 - 2 * w
  · rw [Real.smoothTransition.zero_of_nonpos (show (x - (1 - 2 * w)) / w ≤ 0 from
      div_nonpos_of_nonpos_of_nonneg (by linarith) hw.le), mul_zero, add_zero]
    exact convex_comb_pos hα hm (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)
  · push Not at hx
    rw [Real.smoothTransition.one_of_one_le (show 1 ≤ (x - w) / w from
      (le_div_iff₀ hw).2 (by linarith)), mul_one, show α + (m - α) = m by ring]
    exact convex_comb_pos hm hβ (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)

/-- The ramp is strictly increasing. -/
theorem strictMono_ramp {α β w : ℝ} (h : RampParams α β w) : StrictMono (ramp α β w) :=
  strictMono_of_deriv_pos (deriv_ramp_pos h)

/-- The ramp is onto `ℝ`. -/
theorem surjective_ramp {α β w : ℝ} (h : RampParams α β w) : Function.Surjective (ramp α β w) := by
  intro y
  obtain ⟨hα, hβ, hw, hw4, -⟩ := id h
  by_cases hy : y ≤ 0
  · refine ⟨y / α, ?_⟩
    rw [ramp_of_le h (le_trans (div_nonpos_of_nonpos_of_nonneg hy hα.le) hw.le)]
    field_simp
  by_cases hy' : 1 ≤ y
  · refine ⟨(y - 1 + β) / β, ?_⟩
    have : 1 ≤ (y - 1 + β) / β := by rw [le_div_iff₀ hβ]; linarith
    rw [ramp_of_ge h (by linarith)]
    field_simp
    ring
  push Not at hy hy'
  obtain ⟨x, -, hx⟩ := intermediate_value_Icc zero_le_one
    (contDiff_ramp α β w).continuous.continuousOn
    (show y ∈ Icc (ramp α β w 0) (ramp α β w 1) by
      rw [ramp_zero h, ramp_one h]
      exact ⟨hy.le, hy'.le⟩)
  exact ⟨x, hx⟩

/-- The ramp as a homeomorphism of `ℝ`. -/
def rampHomeomorph {α β w : ℝ} (h : RampParams α β w) : ℝ ≃ₜ ℝ :=
  (StrictMono.orderIsoOfSurjective _ (strictMono_ramp h) (surjective_ramp h)).toHomeomorph

/-- The ramp homeomorphism is the ramp. -/
theorem rampHomeomorph_apply {α β w : ℝ} (h : RampParams α β w) (x : ℝ) :
    rampHomeomorph h x = ramp α β w x := rfl

/-- The ramp maps `[0, 1]` into `[0, 1]`. -/
theorem ramp_mem_I {α β w x : ℝ} (h : RampParams α β w) (hx : x ∈ Icc (0 : ℝ) 1) :
    ramp α β w x ∈ Icc (0 : ℝ) 1 := by
  have hm := (strictMono_ramp h).monotone
  exact ⟨ramp_zero h ▸ hm hx.1, ramp_one h ▸ hm hx.2⟩

/-- The inverse of the ramp maps `[0, 1]` into `[0, 1]`. -/
theorem ramp_symm_mem_I {α β w y : ℝ} (h : RampParams α β w) (hy : y ∈ Icc (0 : ℝ) 1) :
    (rampHomeomorph h).symm y ∈ Icc (0 : ℝ) 1 := by
  have hm : ∀ a b, ramp α β w a ≤ ramp α β w b ↔ a ≤ b := fun a b =>
    (strictMono_ramp h).le_iff_le
  set x := (rampHomeomorph h).symm y
  have hx : ramp α β w x = y := (rampHomeomorph h).apply_symm_apply y
  constructor
  · rw [← hm 0 x, ramp_zero h, hx]
    exact hy.1
  · rw [← hm x 1, ramp_one h, hx]
    exact hy.2

/-- The ramp has a smooth inverse. -/
theorem exists_smooth_ramp_inverse {α β w : ℝ} (h : RampParams α β w) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ ∧ (∀ x, ψ (ramp α β w x) = x) ∧
      ∀ x, ramp α β w (ψ x) = x :=
  exists_smooth_inverse (contDiff_ramp α β w) (deriv_ramp_pos h) (surjective_ramp h)

/-- The ramp restricted to the unit interval, as a map of `I`. -/
def rampI {α β w : ℝ} (h : RampParams α β w) (x : I) : I :=
  ⟨ramp α β w x, ramp_mem_I h x.2⟩

/-- The restricted ramp is continuous. -/
theorem continuous_rampI {α β w : ℝ} (h : RampParams α β w) : Continuous (rampI h) :=
  ((contDiff_ramp α β w).continuous.comp continuous_subtype_val).subtype_mk _

/-- The restricted ramp is strictly increasing. -/
theorem strictMono_rampI {α β w : ℝ} (h : RampParams α β w) : StrictMono (rampI h) :=
  fun _ _ hxy => (strictMono_ramp h) hxy

/-- The restricted ramp is a homeomorphism of `I` that fixes `0` and `1`. -/
def rampIHomeomorph {α β w : ℝ} (h : RampParams α β w) : I ≃ₜ I where
  toFun := rampI h
  invFun y := ⟨(rampHomeomorph h).symm y, ramp_symm_mem_I h y.2⟩
  left_inv x := Subtype.ext ((rampHomeomorph h).symm_apply_apply (x : ℝ))
  right_inv y := Subtype.ext ((rampHomeomorph h).apply_symm_apply (y : ℝ))
  continuous_toFun := continuous_rampI h
  continuous_invFun :=
    (((rampHomeomorph h).symm.continuous.comp continuous_subtype_val).subtype_mk _)

end TangleStacking
