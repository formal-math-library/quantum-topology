import Canon.Lemmas.Tangle.CurveRays
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Curves run one after the other, and arcs closed up

Two operations on parametrised curves in `ℝ × ℝ × ℝ` used to glue tangles:

* `TangleB.Curve.glue τ α β` runs along `α` during `[0, τ]` and along `β` during `[τ, 1]`.  If
  `α` ends where `β` starts, both are straight near that point and the break point `τ` matches
  the two velocities (`TangleB.Curve.IsGluable`), the result is smooth and its oriented image
  over `[0, 1]` is the union of those of `α` and `β`.
* `TangleB.Curve.loop α` runs along `α` during each unit of time.  If `α` ends where it starts,
  is straight near that point on both sides and has the same velocity at both ends
  (`TangleB.Curve.IsClosable`), the result is a smooth curve of period one with the oriented
  image of `α`.

Nothing here depends on the definition of a tangle.
-/

open Set Filter
open scoped ContDiff Topology

namespace TangleB

/-! ### Two curves run one after the other -/

/-- The curve that runs along `α` during the times `[0, τ]` and along `β` during `[τ, 1]`,
each at constant rate. -/
noncomputable def Curve.glue (τ : ℝ) (α β : ℝ → ℝ × ℝ × ℝ) (t : ℝ) : ℝ × ℝ × ℝ :=
  if t ≤ τ then α (τ⁻¹ * t + 0) else β ((1 - τ)⁻¹ * t + -((1 - τ)⁻¹ * τ))

/-- The hypotheses under which two curves are glued: the first ends where the second starts,
both are straight near that point, and the velocities there are matched by the break point. -/
structure Curve.IsGluable (τ : ℝ) (α β : ℝ → ℝ × ℝ × ℝ) : Prop where
  pos : 0 < τ
  lt_one : τ < 1
  left_contDiff : ContDiff ℝ ∞ α
  right_contDiff : ContDiff ℝ ∞ β
  join : α 1 = β 0
  left_collar : ∃ ε > 0, ∀ t : ℝ, |t| < ε → α (1 + t) = α 1 + t • deriv α 1
  right_collar : ∃ ε > 0, ∀ t : ℝ, |t| < ε → β t = β 0 + t • deriv β 0
  velocity : τ⁻¹ • deriv α 1 = (1 - τ)⁻¹ • deriv β 0

namespace Curve.IsGluable

variable {τ : ℝ} {α β : ℝ → ℝ × ℝ × ℝ}

theorem one_sub_pos (h : IsGluable τ α β) : 0 < 1 - τ := sub_pos.2 h.lt_one

/-- Near the break point the two pieces are the same straight segment. -/
theorem exists_agree (h : IsGluable τ α β) :
    ∃ η > 0, ∀ t : ℝ, |t - τ| < η →
      α (τ⁻¹ * t + 0) = β ((1 - τ)⁻¹ * t + -((1 - τ)⁻¹ * τ)) := by
  obtain ⟨ε₁, hε₁, h₁⟩ := h.left_collar
  obtain ⟨ε₂, hε₂, h₂⟩ := h.right_collar
  have hτ := h.pos
  have hτ' := h.one_sub_pos
  refine ⟨min (ε₁ * τ) (ε₂ * (1 - τ)), lt_min (mul_pos hε₁ hτ) (mul_pos hε₂ hτ'), fun t ht => ?_⟩
  have ht₁ : |t - τ| < ε₁ * τ := lt_of_lt_of_le ht (min_le_left _ _)
  have ht₂ : |t - τ| < ε₂ * (1 - τ) := lt_of_lt_of_le ht (min_le_right _ _)
  have e₁ : τ⁻¹ * t + 0 = 1 + τ⁻¹ * (t - τ) := by
    field_simp
    ring
  have e₂ : (1 - τ)⁻¹ * t + -((1 - τ)⁻¹ * τ) = (1 - τ)⁻¹ * (t - τ) := by ring
  have b₁ : |τ⁻¹ * (t - τ)| < ε₁ := by
    rw [abs_mul, abs_of_pos (inv_pos.2 hτ), inv_mul_lt_iff₀ hτ]
    linarith [mul_comm ε₁ τ]
  have b₂ : |(1 - τ)⁻¹ * (t - τ)| < ε₂ := by
    rw [abs_mul, abs_of_pos (inv_pos.2 hτ'), inv_mul_lt_iff₀ hτ']
    linarith [mul_comm ε₂ (1 - τ)]
  rw [e₁, e₂, h₁ _ b₁, h₂ _ b₂, h.join, mul_smul, mul_smul, smul_comm τ⁻¹, smul_comm (1 - τ)⁻¹,
    h.velocity]

/-- Up to the break point, the glued curve is the first curve. -/
theorem glue_of_le (τ : ℝ) (α β : ℝ → ℝ × ℝ × ℝ) {t : ℝ} (ht : t ≤ τ) :
    glue τ α β t = α (τ⁻¹ * t + 0) := if_pos ht

/-- From the break point on, the glued curve is the second curve. -/
theorem glue_of_ge (h : IsGluable τ α β) {t : ℝ} (ht : τ ≤ t) :
    glue τ α β t = β ((1 - τ)⁻¹ * t + -((1 - τ)⁻¹ * τ)) := by
  rcases ht.eq_or_lt with rfl | ht
  · obtain ⟨η, hη, hag⟩ := h.exists_agree
    rw [glue_of_le _ _ _ le_rfl]
    exact hag _ (by simpa using hη)
  · exact if_neg (not_le.2 ht)

/-- Near every time up to the break point, the glued curve is the first curve. -/
theorem eventuallyEq_left (h : IsGluable τ α β) {t : ℝ} (ht : t ≤ τ) :
    glue τ α β =ᶠ[𝓝 t] fun s => α (τ⁻¹ * s + 0) := by
  obtain ⟨η, hη, hag⟩ := h.exists_agree
  have hmem : Iio (τ + η) ∈ 𝓝 t := Iio_mem_nhds (by linarith)
  filter_upwards [hmem] with s hs
  by_cases hsτ : s ≤ τ
  · exact glue_of_le _ _ _ hsτ
  · rw [h.glue_of_ge (not_le.1 hsτ).le]
    refine (hag s ?_).symm
    rw [abs_lt]
    constructor <;> linarith [not_le.1 hsτ, mem_Iio.1 hs]

/-- Near every time from the break point on, the glued curve is the second curve. -/
theorem eventuallyEq_right (h : IsGluable τ α β) {t : ℝ} (ht : τ ≤ t) :
    glue τ α β =ᶠ[𝓝 t] fun s => β ((1 - τ)⁻¹ * s + -((1 - τ)⁻¹ * τ)) := by
  obtain ⟨η, hη, hag⟩ := h.exists_agree
  have hmem : Ioi (τ - η) ∈ 𝓝 t := Ioi_mem_nhds (by linarith)
  filter_upwards [hmem] with s hs
  by_cases hsτ : τ ≤ s
  · exact h.glue_of_ge hsτ
  · rw [glue_of_le _ _ _ (not_le.1 hsτ).le]
    refine hag s ?_
    rw [abs_lt]
    constructor <;> linarith [not_le.1 hsτ, mem_Ioi.1 hs]

/-- The glued curve is smooth. -/
theorem contDiff_glue (h : IsGluable τ α β) : ContDiff ℝ ∞ (glue τ α β) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  rcases le_total t τ with ht | ht
  · have hA : ContDiff ℝ ∞ fun s : ℝ => α (τ⁻¹ * s + 0) :=
      h.left_contDiff.comp (by fun_prop)
    exact hA.contDiffAt.congr_of_eventuallyEq (h.eventuallyEq_left ht)
  · have hB : ContDiff ℝ ∞ fun s : ℝ => β ((1 - τ)⁻¹ * s + -((1 - τ)⁻¹ * τ)) :=
      h.right_contDiff.comp (by fun_prop)
    exact hB.contDiffAt.congr_of_eventuallyEq (h.eventuallyEq_right ht)

end Curve.IsGluable

/-- The velocity of a curve run at an affine time. -/
theorem deriv_comp_affine (γ : ℝ → ℝ × ℝ × ℝ) (m b t : ℝ) :
    deriv (fun s => γ (m * s + b)) t = m • deriv γ (m * t + b) := by
  have h1 : deriv (fun s => γ (m * s + b)) t = m • deriv (fun u => γ (u + b)) (m * t) :=
    deriv_comp_mul_left m (fun u => γ (u + b)) t
  rw [h1, deriv_comp_add_const]

namespace Curve.IsGluable

variable {τ : ℝ} {α β : ℝ → ℝ × ℝ × ℝ}

/-- The velocity of the glued curve up to the break point. -/
theorem deriv_glue_of_le (h : IsGluable τ α β) {t : ℝ} (ht : t ≤ τ) :
    deriv (glue τ α β) t = τ⁻¹ • deriv α (τ⁻¹ * t + 0) :=
  (h.eventuallyEq_left ht).deriv_eq.trans (deriv_comp_affine α τ⁻¹ 0 t)

/-- The velocity of the glued curve from the break point on. -/
theorem deriv_glue_of_ge (h : IsGluable τ α β) {t : ℝ} (ht : τ ≤ t) :
    deriv (glue τ α β) t = (1 - τ)⁻¹ • deriv β ((1 - τ)⁻¹ * t + -((1 - τ)⁻¹ * τ)) :=
  (h.eventuallyEq_right ht).deriv_eq.trans (deriv_comp_affine β (1 - τ)⁻¹ _ t)

/-- The glued curve starts where the first curve starts. -/
theorem glue_zero (h : IsGluable τ α β) : glue τ α β 0 = α 0 := by
  rw [glue_of_le _ _ _ h.pos.le]
  simp

/-- The glued curve ends where the second curve ends. -/
theorem glue_one (h : IsGluable τ α β) : glue τ α β 1 = β 1 := by
  rw [h.glue_of_ge h.lt_one.le]
  congr 1
  have := h.one_sub_pos.ne'
  field_simp
  ring

/-- The initial velocity of the glued curve. -/
theorem deriv_glue_zero (h : IsGluable τ α β) : deriv (glue τ α β) 0 = τ⁻¹ • deriv α 0 := by
  rw [h.deriv_glue_of_le h.pos.le]
  simp

/-- The final velocity of the glued curve. -/
theorem deriv_glue_one (h : IsGluable τ α β) :
    deriv (glue τ α β) 1 = (1 - τ)⁻¹ • deriv β 1 := by
  rw [h.deriv_glue_of_ge h.lt_one.le]
  congr 2
  have := h.one_sub_pos.ne'
  field_simp
  ring

/-- Every point of the glued curve at a time of `[0, 1]` is a point of the first curve at the
time `s` of `[0, 1]` with `t = τ s`, or a point of the second curve at the time `s` of `[0, 1]`
with `t = τ + (1 - τ) s`; the velocities agree up to the positive factors `τ⁻¹` and
`(1 - τ)⁻¹`. -/
theorem exists_param (h : IsGluable τ α β) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ s ∈ Icc (0 : ℝ) 1,
      (t = τ * s ∧ glue τ α β t = α s ∧ deriv (glue τ α β) t = τ⁻¹ • deriv α s) ∨
      (t = τ + (1 - τ) * s ∧ glue τ α β t = β s ∧
        deriv (glue τ α β) t = (1 - τ)⁻¹ • deriv β s) := by
  have hτ := h.pos
  have hτ' := h.one_sub_pos
  rcases le_total t τ with htτ | htτ
  · refine ⟨τ⁻¹ * t, ⟨mul_nonneg (inv_pos.2 hτ).le ht.1, ?_⟩, Or.inl ⟨?_, ?_, ?_⟩⟩
    · rw [inv_mul_le_iff₀ hτ]
      linarith
    · field_simp
    · rw [glue_of_le _ _ _ htτ, add_zero]
    · rw [h.deriv_glue_of_le htτ, add_zero]
  · have e : (1 - τ)⁻¹ * t + -((1 - τ)⁻¹ * τ) = (1 - τ)⁻¹ * (t - τ) := by ring
    refine ⟨(1 - τ)⁻¹ * (t - τ), ⟨mul_nonneg (inv_pos.2 hτ').le (by linarith), ?_⟩,
      Or.inr ⟨?_, ?_, ?_⟩⟩
    · rw [inv_mul_le_iff₀ hτ']
      linarith [ht.2]
    · field_simp
      ring
    · rw [h.glue_of_ge htτ, e]
    · rw [h.deriv_glue_of_ge htτ, e]

/-- The oriented image of the glued curve consists of those of its two pieces. -/
theorem curveRays_glue (h : IsGluable τ α β) :
    curveRays (glue τ α β) (Icc 0 1) = curveRays α (Icc 0 1) ∪ curveRays β (Icc 0 1) := by
  have hτ := h.pos
  have hτ' := h.one_sub_pos
  have hsplit : Icc (0 : ℝ) 1 = Icc 0 τ ∪ Icc τ 1 :=
    (Icc_union_Icc_eq_Icc hτ.le h.lt_one.le).symm
  have h1 : curveRays (glue τ α β) (Icc 0 τ) = curveRays α (Icc 0 1) := by
    rw [curveRays_congr (γ := fun s => α (τ⁻¹ * s + 0)) (fun t ht => glue_of_le _ _ _ ht.2)
      (fun t ht => (h.deriv_glue_of_le ht.2).trans (deriv_comp_affine α τ⁻¹ 0 t).symm),
      curveRays_comp_affine α (inv_pos.2 hτ) 0, image_affine_Icc' (inv_pos.2 hτ)]
    congr 2
    · simp
    · rw [inv_mul_cancel₀ hτ.ne', add_zero]
  have h2 : curveRays (glue τ α β) (Icc τ 1) = curveRays β (Icc 0 1) := by
    rw [curveRays_congr (γ := fun s => β ((1 - τ)⁻¹ * s + -((1 - τ)⁻¹ * τ)))
      (fun t ht => h.glue_of_ge ht.1)
      (fun t ht => (h.deriv_glue_of_ge ht.1).trans (deriv_comp_affine β (1 - τ)⁻¹ _ t).symm),
      curveRays_comp_affine β (inv_pos.2 hτ') _, image_affine_Icc' (inv_pos.2 hτ')]
    congr 2
    · ring
    · field_simp
      ring
  calc curveRays (glue τ α β) (Icc 0 1) = curveRays (glue τ α β) (Icc 0 τ ∪ Icc τ 1) := by
        rw [← hsplit]
    _ = _ := by rw [curveRays_union, h1, h2]

/-- The glued curve is straight near its initial point if the first curve is. -/
theorem collar_zero (h : IsGluable τ α β)
    (hα : ∃ ε > 0, ∀ t : ℝ, |t| < ε → α t = α 0 + t • deriv α 0) :
    ∃ ε > 0, ∀ t : ℝ, |t| < ε →
      glue τ α β t = glue τ α β 0 + t • deriv (glue τ α β) 0 := by
  obtain ⟨ε, hε, hc⟩ := hα
  have hτ := h.pos
  refine ⟨min (ε * τ) τ, lt_min (mul_pos hε hτ) hτ, fun t ht => ?_⟩
  have ht₁ : |t| < ε * τ := lt_of_lt_of_le ht (min_le_left _ _)
  have ht₂ : |t| < τ := lt_of_lt_of_le ht (min_le_right _ _)
  have b : |τ⁻¹ * t| < ε := by
    rw [abs_mul, abs_of_pos (inv_pos.2 hτ), inv_mul_lt_iff₀ hτ]
    linarith [mul_comm ε τ]
  rw [glue_of_le _ _ _ (le_of_lt (lt_of_le_of_lt (le_abs_self t) ht₂)), add_zero, hc _ b,
    h.glue_zero, h.deriv_glue_zero, mul_smul, smul_comm]

/-- The glued curve is straight near its final point if the second curve is. -/
theorem collar_one (h : IsGluable τ α β)
    (hβ : ∃ ε > 0, ∀ t : ℝ, |t| < ε → β (1 + t) = β 1 + t • deriv β 1) :
    ∃ ε > 0, ∀ t : ℝ, |t| < ε →
      glue τ α β (1 + t) = glue τ α β 1 + t • deriv (glue τ α β) 1 := by
  obtain ⟨ε, hε, hc⟩ := hβ
  have hτ' := h.one_sub_pos
  refine ⟨min (ε * (1 - τ)) (1 - τ), lt_min (mul_pos hε hτ') hτ', fun t ht => ?_⟩
  have ht₁ : |t| < ε * (1 - τ) := lt_of_lt_of_le ht (min_le_left _ _)
  have ht₂ : |t| < 1 - τ := lt_of_lt_of_le ht (min_le_right _ _)
  have b : |(1 - τ)⁻¹ * t| < ε := by
    rw [abs_mul, abs_of_pos (inv_pos.2 hτ'), inv_mul_lt_iff₀ hτ']
    linarith [mul_comm ε (1 - τ)]
  have e : (1 - τ)⁻¹ * (1 + t) + -((1 - τ)⁻¹ * τ) = 1 + (1 - τ)⁻¹ * t := by
    have := hτ'.ne'
    field_simp
    ring
  rw [h.glue_of_ge (by linarith [neg_abs_le t]), e, hc _ b, h.glue_one, h.deriv_glue_one,
    mul_smul, smul_comm]

end Curve.IsGluable

/-! ### An arc closed up into a closed curve -/

/-- The closed curve of period one that runs along `α` during each unit of time. -/
noncomputable def Curve.loop (α : ℝ → ℝ × ℝ × ℝ) (t : ℝ) : ℝ × ℝ × ℝ :=
  α (Int.fract t)

/-- The hypotheses under which an arc is closed up: it ends where it starts, it is straight
near that point on both sides, and the two velocities there are equal. -/
structure Curve.IsClosable (α : ℝ → ℝ × ℝ × ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ α
  join : α 1 = α 0
  collar_zero : ∃ ε > 0, ∀ t : ℝ, |t| < ε → α t = α 0 + t • deriv α 0
  collar_one : ∃ ε > 0, ∀ t : ℝ, |t| < ε → α (1 + t) = α 1 + t • deriv α 1
  velocity : deriv α 1 = deriv α 0

namespace Curve

variable {α : ℝ → ℝ × ℝ × ℝ}

/-- The closed-up curve has period one. -/
theorem loop_periodic (α : ℝ → ℝ × ℝ × ℝ) : Function.Periodic (loop α) 1 := fun t => by
  simp [loop, Int.fract_add_one]

/-- During the first unit of time the closed-up curve is the arc. -/
theorem loop_of_mem_Ico (α : ℝ → ℝ × ℝ × ℝ) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    loop α t = α t := by
  rw [loop, Int.fract_eq_self.2 ht]

/-- Near every time of `[0, 1)` the closed-up curve is the arc. -/
theorem IsClosable.eventuallyEq_loop (h : IsClosable α) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    loop α =ᶠ[𝓝 t] α := by
  rcases ht.1.eq_or_lt with rfl | h0
  · obtain ⟨ε₀, hε₀, h₀⟩ := h.collar_zero
    obtain ⟨ε₁, hε₁, h₁⟩ := h.collar_one
    have hmem : Ioo (-min (min ε₀ ε₁) 1) (min (min ε₀ ε₁) 1) ∈ 𝓝 (0 : ℝ) :=
      Ioo_mem_nhds (by simp [hε₀, hε₁]) (by simp [hε₀, hε₁])
    filter_upwards [hmem] with s hs
    have hs₁ : s < 1 := lt_of_lt_of_le hs.2 (min_le_right _ _)
    have hs₂ : -1 < s := lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) hs.1
    have hs₃ : |s| < ε₀ :=
      abs_lt.2 ⟨lt_of_le_of_lt (neg_le_neg ((min_le_left _ _).trans (min_le_left _ _))) hs.1,
        lt_of_lt_of_le hs.2 ((min_le_left _ _).trans (min_le_left _ _))⟩
    have hs₄ : |s| < ε₁ :=
      abs_lt.2 ⟨lt_of_le_of_lt (neg_le_neg ((min_le_left _ _).trans (min_le_right _ _))) hs.1,
        lt_of_lt_of_le hs.2 ((min_le_left _ _).trans (min_le_right _ _))⟩
    rcases le_or_gt 0 s with hs0 | hs0
    · exact loop_of_mem_Ico α ⟨hs0, hs₁⟩
    · have hfr : Int.fract s = 1 + s := by
        rw [Int.fract_eq_iff]
        exact ⟨by linarith, by linarith, -1, by push_cast; ring⟩
      rw [loop, hfr, h₁ s hs₄, h₀ s hs₃, h.join, h.velocity]
  · have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝 t := Ioo_mem_nhds h0 ht.2
    filter_upwards [hmem] with s hs
    exact loop_of_mem_Ico α ⟨hs.1.le, hs.2⟩

/-- Near every time the closed-up curve is a translate in time of the arc. -/
theorem IsClosable.eventuallyEq_loop_sub (h : IsClosable α) (t : ℝ) :
    loop α =ᶠ[𝓝 t] fun s => α (s - ⌊t⌋) := by
  have hE := h.eventuallyEq_loop (t := Int.fract t) ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩
  have htend : Tendsto (fun s : ℝ => s - ⌊t⌋) (𝓝 t) (𝓝 (Int.fract t)) :=
    (continuous_id.sub continuous_const).tendsto t
  have h2 := hE.comp_tendsto htend
  filter_upwards [h2] with s hs
  have h3 : loop α (s - ⌊t⌋) = loop α s := by
    rw [loop, loop, Int.fract_sub_intCast]
  rw [← h3]
  exact hs

/-- The closed-up curve is smooth. -/
theorem IsClosable.contDiff_loop (h : IsClosable α) : ContDiff ℝ ∞ (loop α) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  have hA : ContDiff ℝ ∞ fun s : ℝ => α (s - ⌊t⌋) := h.contDiff.comp (by fun_prop)
  exact hA.contDiffAt.congr_of_eventuallyEq (h.eventuallyEq_loop_sub t)

/-- The velocity of the closed-up curve. -/
theorem IsClosable.deriv_loop (h : IsClosable α) (t : ℝ) :
    deriv (loop α) t = deriv α (Int.fract t) :=
  (h.eventuallyEq_loop_sub t).deriv_eq.trans (deriv_comp_sub_const α (⌊t⌋ : ℝ) t)

/-- The oriented image of the closed-up curve is that of the arc. -/
theorem IsClosable.curveRays_loop (h : IsClosable α) :
    curveRays (loop α) univ = curveRays α (Icc 0 1) := by
  ext q
  constructor
  · rintro ⟨t, -, k, hk, rfl⟩
    exact ⟨Int.fract t, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, k, hk, by
      rw [h.deriv_loop, loop]⟩
  · rintro ⟨t, ht, k, hk, rfl⟩
    rcases ht.2.eq_or_lt with rfl | h1
    · exact ⟨0, mem_univ _, k, hk, by
        rw [h.deriv_loop, loop, Int.fract_zero, h.join, h.velocity]⟩
    · exact ⟨t, mem_univ _, k, hk, by
        rw [h.deriv_loop, loop, Int.fract_eq_self.2 ⟨ht.1, h1⟩]⟩

end Curve

end TangleB
