/-
A smooth arch with straight legs.
-/
import Canon.Lemmas.Knot.Cobordism.Isotopy
import Mathlib.Analysis.Calculus.Deriv.Abs

/-!
# An arch

The curve `θ ↦ (archX θ, - archDrop θ)` of the plane runs up along a vertical line, turns round at
the parameter `0`, and runs down along another vertical line.  It is regular, and it is given by the
equation `x ^ 2 = archSq (d + d ^ 2)` for the depth `d` below its top.

## Main definitions

* `FurtherTheorems.TangleMovie.archDrop`, `FurtherTheorems.TangleMovie.archX`: the coordinates.
* `FurtherTheorems.TangleMovie.archSq`: the square of the first coordinate.
-/

open Set Filter
open scoped ContDiff Topology

namespace FurtherTheorems.TangleMovie

section Drop

/-- The depth below the top of the arch: `θ ^ 2` near the top and `|θ|` on the legs. -/
noncomputable def archDrop (θ : ℝ) : ℝ :=
  θ ^ 2 + Knot.smoothStep (1 / 64) (1 / 16) (θ ^ 2) * (|θ| - θ ^ 2)

theorem archDrop_of_le {θ : ℝ} (h : θ ^ 2 ≤ 1 / 64) : archDrop θ = θ ^ 2 := by
  rw [archDrop, Knot.smoothStep_of_le (by norm_num) h, zero_mul, add_zero]

theorem archDrop_of_ge {θ : ℝ} (h : 1 / 16 ≤ θ ^ 2) : archDrop θ = |θ| := by
  rw [archDrop, Knot.smoothStep_of_ge (by norm_num) h]
  ring

theorem archDrop_neg (θ : ℝ) : archDrop (-θ) = archDrop θ := by
  rw [archDrop, archDrop, abs_neg, neg_sq]

theorem contDiff_archDrop : ContDiff ℝ ∞ archDrop := by
  rw [contDiff_iff_contDiffAt]
  intro θ
  by_cases h : θ = 0
  · subst h
    have h1 : archDrop =ᶠ[𝓝 0] fun θ => θ ^ 2 := by
      have h2 : ∀ᶠ θ : ℝ in 𝓝 0, θ ^ 2 < 1 / 64 :=
        (isOpen_lt (by fun_prop) continuous_const).mem_nhds (show (0 : ℝ) ^ 2 < 1 / 64 by norm_num)
      filter_upwards [h2] with θ hθ using archDrop_of_le (le_of_lt hθ)
    exact (contDiff_id.pow 2).contDiffAt.congr_of_eventuallyEq h1
  · have h1 : ContDiffAt ℝ ∞ (fun θ : ℝ => |θ|) θ := contDiffAt_abs h
    have h2 : ContDiff ℝ ∞ fun θ : ℝ => θ ^ 2 := contDiff_id.pow 2
    exact h2.contDiffAt.add
      (((Knot.contDiff_smoothStep _ _).comp h2).contDiffAt.mul (h1.sub h2.contDiffAt))

theorem deriv_archDrop_pos {θ : ℝ} (h : 0 < θ) : 0 < deriv archDrop θ := by
  rcases lt_or_ge (1 / 4) θ with h4 | h4
  · have h1 : archDrop =ᶠ[𝓝 θ] id := by
      filter_upwards [isOpen_Ioi.mem_nhds h4] with s hs
      have hs' : 1 / 4 < s := hs
      rw [archDrop_of_ge (by nlinarith), abs_of_pos (by linarith)]
      rfl
    rw [h1.deriv_eq, deriv_id]
    exact one_pos
  · have hm : MonotoneOn (fun s : ℝ => Knot.smoothStep (1 / 64) (1 / 16) (s ^ 2)) (Ici 0) :=
      fun s hs t _ hst => Knot.monotone_smoothStep (by norm_num) (pow_le_pow_left₀ hs hst 2)
    have hd : DifferentiableAt ℝ (fun s : ℝ => Knot.smoothStep (1 / 64) (1 / 16) (s ^ 2)) θ :=
      (((Knot.contDiff_smoothStep _ _).comp (contDiff_id.pow 2)).differentiable (by simp)) θ
    have h0 : 0 ≤ deriv (fun s : ℝ => Knot.smoothStep (1 / 64) (1 / 16) (s ^ 2)) θ := by
      have := hm.derivWithin_nonneg (x := θ)
      rwa [derivWithin_of_mem_nhds (Ici_mem_nhds h)] at this
    have h1 : archDrop =ᶠ[𝓝 θ]
        fun s => s ^ 2 + Knot.smoothStep (1 / 64) (1 / 16) (s ^ 2) * (s - s ^ 2) := by
      filter_upwards [isOpen_Ioi.mem_nhds h] with s hs
      rw [archDrop, abs_of_pos hs]
    have hs2 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * θ) θ := by simpa using hasDerivAt_pow 2 θ
    have h2 := hs2.add (hd.hasDerivAt.mul ((hasDerivAt_id θ).sub hs2))
    have h3 : deriv (fun s => s ^ 2 + Knot.smoothStep (1 / 64) (1 / 16) (s ^ 2) * (s - s ^ 2)) θ =
      2 * θ + (deriv (fun s : ℝ => Knot.smoothStep (1 / 64) (1 / 16) (s ^ 2)) θ * (θ - θ ^ 2) +
        Knot.smoothStep (1 / 64) (1 / 16) (θ ^ 2) * (1 - 2 * θ)) := h2.deriv
    rw [h1.deriv_eq, h3]
    have h5 := Knot.smoothStep_nonneg (1 / 64) (1 / 16) (θ ^ 2)
    have h6 := mul_nonneg h0 (show 0 ≤ θ - θ ^ 2 by nlinarith)
    nlinarith

theorem deriv_archDrop_neg {θ : ℝ} (h : θ < 0) : deriv archDrop θ < 0 := by
  have h1 : deriv archDrop θ = -deriv archDrop (-θ) := by
    have : archDrop = fun θ => archDrop (-θ) := funext fun θ => (archDrop_neg θ).symm
    conv_lhs => rw [this]
    exact deriv_comp_neg archDrop θ
  rw [h1, neg_lt_zero]
  exact deriv_archDrop_pos (neg_pos.2 h)

theorem strictMonoOn_archDrop : StrictMonoOn archDrop (Ici 0) :=
  strictMonoOn_of_deriv_pos (convex_Ici 0) contDiff_archDrop.continuous.continuousOn fun θ hθ => by
    rw [interior_Ici] at hθ
    exact deriv_archDrop_pos hθ

theorem archDrop_abs (θ : ℝ) : archDrop |θ| = archDrop θ := by
  rcases abs_choice θ with h | h <;> rw [h]
  exact archDrop_neg θ

theorem archDrop_zero : archDrop 0 = 0 := by
  rw [archDrop_of_le (by norm_num)]
  norm_num

theorem archDrop_nonneg (θ : ℝ) : 0 ≤ archDrop θ := by
  rw [← archDrop_abs, ← archDrop_zero]
  exact strictMonoOn_archDrop.monotoneOn self_mem_Ici (abs_nonneg θ) (abs_nonneg θ)

theorem abs_eq_abs_of_archDrop_eq {θ θ' : ℝ} (h : archDrop θ = archDrop θ') : |θ| = |θ'| := by
  rw [← archDrop_abs, ← archDrop_abs θ'] at h
  exact strictMonoOn_archDrop.injOn (abs_nonneg θ) (abs_nonneg θ') h

theorem archDrop_lt {θ : ℝ} (h : |θ| < 1 / 2) : archDrop θ < 1 / 2 := by
  have h1 : archDrop (1 / 2) = 1 / 2 := by
    rw [archDrop_of_ge (by norm_num), abs_of_pos (by norm_num)]
  rw [← archDrop_abs, ← h1]
  exact strictMonoOn_archDrop (abs_nonneg θ) (by norm_num : (0 : ℝ) ≤ 1 / 2) h

theorem exists_archDrop_eq {d : ℝ} (h : 0 ≤ d) : ∃ θ, archDrop θ = d := by
  have h1 : archDrop (d + 1) = d + 1 := by
    rw [archDrop_of_ge (by nlinarith), abs_of_pos (by linarith)]
  obtain ⟨θ, -, hθ⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ d + 1 by linarith)
    contDiff_archDrop.continuous.continuousOn
    (show d ∈ Icc (archDrop 0) (archDrop (d + 1)) by
      rw [archDrop_zero, h1]
      exact ⟨h, by linarith⟩)
  exact ⟨θ, hθ⟩

end Drop

section Width

/-- The square of the horizontal coordinate of the arch at the depth `d`, as a function of
`w = d + d ^ 2`. -/
noncomputable def archSq (w : ℝ) : ℝ :=
  (1 - Knot.smoothStep (1 / 8) (1 / 4) w) * (w / 15) + Knot.smoothStep (1 / 8) (1 / 4) w / 4

theorem contDiff_archSq : ContDiff ℝ ∞ archSq := by
  have h := Knot.contDiff_smoothStep (1 / 8) (1 / 4)
  unfold archSq
  fun_prop

theorem archSq_of_le {w : ℝ} (h : w ≤ 1 / 8) : archSq w = w / 15 := by
  rw [archSq, Knot.smoothStep_of_le (by norm_num) h]
  ring

theorem archSq_of_ge {w : ℝ} (h : 1 / 4 ≤ w) : archSq w = 1 / 4 := by
  rw [archSq, Knot.smoothStep_of_ge (by norm_num) h]
  ring

theorem archSq_le (w : ℝ) : archSq w ≤ 1 / 4 := by
  rcases le_total w (1 / 4) with h | h
  · have h1 := Knot.smoothStep_le_one (1 / 8) (1 / 4) w
    unfold archSq
    nlinarith
  · exact (archSq_of_ge h).le

theorem archSq_pos {w : ℝ} (h : 0 < w) : 0 < archSq w := by
  have h0 := Knot.smoothStep_nonneg (1 / 8) (1 / 4) w
  have h1 := Knot.smoothStep_le_one (1 / 8) (1 / 4) w
  rcases eq_or_lt_of_le h0 with h2 | h2
  · rw [archSq, ← h2]
    linarith
  · unfold archSq
    have : 0 ≤ (1 - Knot.smoothStep (1 / 8) (1 / 4) w) * (w / 15) :=
      mul_nonneg (by linarith) (by linarith)
    linarith

/-- The horizontal coordinate of the arch. -/
noncomputable def archX (θ : ℝ) : ℝ :=
  θ * √(archSq (archDrop θ + archDrop θ ^ 2) / θ ^ 2)

theorem archX_zero : archX 0 = 0 := zero_mul _

theorem archX_neg (θ : ℝ) : archX (-θ) = -archX θ := by
  rw [archX, archX, archDrop_neg, neg_sq, neg_mul]

theorem archDrop_pos {θ : ℝ} (h : θ ≠ 0) : 0 < archDrop θ :=
  (archDrop_nonneg θ).lt_of_ne fun h0 => h (by
    have := abs_eq_abs_of_archDrop_eq (h0.symm.trans archDrop_zero.symm)
    rwa [abs_zero, abs_eq_zero] at this)

theorem archSq_archDrop_pos {θ : ℝ} (h : θ ≠ 0) :
    0 < archSq (archDrop θ + archDrop θ ^ 2) / θ ^ 2 :=
  div_pos (archSq_pos (by have := archDrop_pos h; positivity)) (by positivity)

theorem archX_sq (θ : ℝ) : archX θ ^ 2 = archSq (archDrop θ + archDrop θ ^ 2) := by
  by_cases h : θ = 0
  · rw [h, archX_zero, archDrop_zero, archSq_of_le (by norm_num)]
    norm_num
  · rw [archX, mul_pow, Real.sq_sqrt (archSq_archDrop_pos h).le]
    field_simp

theorem archX_pos {θ : ℝ} (h : 0 < θ) : 0 < archX θ :=
  mul_pos h (Real.sqrt_pos.2 (archSq_archDrop_pos h.ne'))

theorem archX_of_le {θ : ℝ} (h : θ ^ 2 ≤ 1 / 64) : archX θ = θ * √((1 + θ ^ 2) / 15) := by
  by_cases h0 : θ = 0
  · rw [h0, archX_zero, zero_mul]
  · rw [archX, archDrop_of_le h, archSq_of_le (by nlinarith [sq_nonneg θ])]
    congr 2
    field_simp

theorem archX_of_ge {θ : ℝ} (h : 1 / 4 ≤ θ) : archX θ = 1 / 2 := by
  have h1 : archX θ ^ 2 = (1 / 2) ^ 2 := by
    rw [archX_sq, archDrop_of_ge (by nlinarith), abs_of_pos (by linarith),
      archSq_of_ge (by nlinarith)]
    norm_num
  exact (pow_left_inj₀ (archX_pos (by linarith)).le (by norm_num) two_ne_zero).1 h1

theorem archX_of_le_neg {θ : ℝ} (h : θ ≤ -(1 / 4)) : archX θ = -(1 / 2) := by
  rw [← neg_neg θ, archX_neg, archX_of_ge (by linarith)]

theorem archX_eventuallyEq : archX =ᶠ[𝓝 0] fun θ => θ * √((1 + θ ^ 2) / 15) := by
  have h : ∀ᶠ θ : ℝ in 𝓝 0, θ ^ 2 < 1 / 64 :=
    (isOpen_lt (by fun_prop) continuous_const).mem_nhds (show (0 : ℝ) ^ 2 < 1 / 64 by norm_num)
  filter_upwards [h] with θ hθ using archX_of_le (le_of_lt hθ)

theorem contDiff_archX : ContDiff ℝ ∞ archX := by
  have h2 : ContDiff ℝ ∞ fun θ : ℝ => θ ^ 2 := contDiff_id.pow 2
  rw [contDiff_iff_contDiffAt]
  intro θ
  by_cases h : θ = 0
  · subst h
    refine ContDiffAt.congr_of_eventuallyEq ?_ archX_eventuallyEq
    refine contDiffAt_id.mul (ContDiffAt.sqrt ?_ (by norm_num))
    exact ((contDiff_const.add h2).div_const 15).contDiffAt
  · refine contDiffAt_id.mul (ContDiffAt.sqrt ?_ (archSq_archDrop_pos h).ne')
    exact ((contDiff_archSq.comp (contDiff_archDrop.add (contDiff_archDrop.pow 2))).contDiffAt).div
      h2.contDiffAt (by positivity)

theorem deriv_archX_zero_pos : 0 < deriv archX 0 := by
  have h1 : DifferentiableAt ℝ (fun θ : ℝ => √((1 + θ ^ 2) / 15)) 0 :=
    (ContDiffAt.sqrt (n := 1) (by fun_prop) (by norm_num)).differentiableAt (by simp)
  have h2 := (hasDerivAt_id (0 : ℝ)).mul h1.hasDerivAt
  have h3 : deriv (fun θ : ℝ => θ * √((1 + θ ^ 2) / 15)) 0 = _ := h2.deriv
  rw [archX_eventuallyEq.deriv_eq, h3]
  simp

end Width

end FurtherTheorems.TangleMovie
