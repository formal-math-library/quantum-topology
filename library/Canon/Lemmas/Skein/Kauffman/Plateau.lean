/-
Plateau heights and angles over a straightened crossing of a plane diagram.
-/
import Canon.Lemmas.Skein.Kauffman.Code
import Canon.Lemmas.Analysis.CircleArcs
import Canon.Lemmas.Knot.FramedTwist
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Canon.Lemmas.Diagram.PlaneLift

/-!
# Plateau heights and angles over a straightened crossing

Let a plane diagram of the cores of a family of bands of `ℝ³` be straight near one of its
crossings: the two branches are a horizontal and a vertical segment of the plane, run through
at constant speed.  The diagram is then the vertical projection of a framed link, isotopic to
the framed link of the bands, whose two branches over the crossing lie at constant heights and
carry constant horizontal fields (`Skein.KauffmanSphere.exists_plateau_framedLink_numbered`).
This file provides the ingredients: heights and turning angles that are constant on the two
windows of the crossing, and the vertical field turned about a horizontal velocity.

## Main results

* `Skein.KauffmanSphere.exists_window_cutoff`: a smooth periodic cut-off around a window of a
  circle, together with a smooth periodic function that is the parameter of the window.
* `Skein.KauffmanSphere.exists_plateau_height`: heights of a plane diagram that are constant on
  the two windows of a straight crossing.
* `Skein.KauffmanSphere.exists_plateau_angle`: angles with given advances that are constant on
  two disjoint windows.
* `Skein.KauffmanSphere.normalRot_normalPart_vertical`: the vertical unit vector turned about a
  horizontal vector.
-/

open scoped Manifold ContDiff Topology

open Diagram Real

noncomputable section

namespace Skein

namespace KauffmanSphere

/-! ### Windows of a circle -/

/-- **A cut-off around a window of a circle, with the parameter of the window.**  For
`0 < ρ < π` and a point `θ₀` of the `i₀`-th of `n` circles there are smooth `2π`-periodic
functions `c i` and `s i` on the circles such that `c` takes its values in `[0, 1]`, vanishes
outside the window `|t - θ₀| ≤ ρ` of the `i₀`-th circle and is equal to `1` near every point
`θ₀ + ϑ` of it with `|ϑ| ≤ ρ / 2`, while `s` vanishes where `c` does and is equal to `ϑ` at the
point `θ₀ + ϑ` for `|ϑ| ≤ ρ / 2`. -/
theorem exists_window_cutoff {n : ℕ} (i₀ : Fin n) (θ₀ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (hρπ : ρ < π) :
    ∃ c s : Fin n → ℝ → ℝ, (∀ i, ContDiff ℝ ∞ (c i)) ∧ (∀ i, ContDiff ℝ ∞ (s i)) ∧
      (∀ i, Function.Periodic (c i) (2 * π)) ∧ (∀ i, Function.Periodic (s i) (2 * π)) ∧
      (∀ i t, 0 ≤ c i t) ∧ (∀ i t, c i t ≤ 1) ∧
      (∀ i t, c i t ≠ 0 → i = i₀ ∧ ∃ (ϑ : ℝ) (m : ℤ), |ϑ| ≤ ρ ∧ t = θ₀ + ϑ + m * (2 * π)) ∧
      (∀ i t, c i t = 0 → s i t = 0) ∧
      (∀ ϑ, |ϑ| ≤ ρ / 2 → ∀ᶠ t in 𝓝 (θ₀ + ϑ), c i₀ t = 1) ∧
      ∀ ϑ, |ϑ| ≤ ρ / 2 → s i₀ (θ₀ + ϑ) = ϑ := by
  have ha : 0 < cos (ρ / 2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hba : cos ρ < cos (ρ / 2) :=
    cos_lt_cos_of_nonneg_of_le_pi (by linarith) hρπ.le (by linarith)
  -- the thresholds of the cut-off: it vanishes where `cos ≤ a₀` and is `1` where `a₁ ≤ cos`
  obtain ⟨a₀, ha₀, ha₀b, ha₀a⟩ : ∃ a₀ : ℝ, 0 < a₀ ∧ cos ρ ≤ a₀ ∧ a₀ < cos (ρ / 2) :=
    ⟨max (cos ρ) (cos (ρ / 2) / 2), lt_max_of_lt_right (by linarith), le_max_left _ _,
      max_lt hba (by linarith)⟩
  obtain ⟨a₁, ha₁, ha₁a⟩ : ∃ a₁ : ℝ, a₀ < a₁ ∧ a₁ < cos (ρ / 2) :=
    ⟨(a₀ + cos (ρ / 2)) / 2, by linarith, by linarith⟩
  set χ : ℝ → ℝ := CircleArc.cutoff θ₀ a₁ a₀ with hχdef
  have hχ : ContDiff ℝ ∞ χ := CircleArc.contDiff_cutoff θ₀ a₁ a₀
  have hχper : Function.Periodic χ (2 * π) := CircleArc.periodic_cutoff θ₀ a₁ a₀
  have hχnn : ∀ t, 0 ≤ χ t := fun t => smoothTransition.nonneg _
  have hχle : ∀ t, χ t ≤ 1 := fun t => smoothTransition.le_one _
  have hχ0 : ∀ t, cos (t - θ₀) ≤ a₀ → χ t = 0 := fun t ht => CircleArc.cutoff_eq_zero ha₁ ht
  have hχ1 : ∀ t, a₁ ≤ cos (t - θ₀) → χ t = 1 := fun t ht => CircleArc.cutoff_eq_one ha₁ ht
  have hplat : ∀ ϑ, |ϑ| ≤ ρ / 2 → a₁ < cos (θ₀ + ϑ - θ₀) := by
    intro ϑ hϑ
    have h1 : cos (ρ / 2) ≤ cos |ϑ| :=
      cos_le_cos_of_nonneg_of_le_pi (abs_nonneg ϑ) (by linarith) hϑ
    rw [cos_abs] at h1
    rw [add_sub_cancel_left]
    linarith
  have hS : ContDiff ℝ ∞ fun t => χ t * arcsin (sin (t - θ₀)) := by
    rw [contDiff_iff_contDiffAt]
    intro t
    by_cases ht : sin (t - θ₀) ≠ -1 ∧ sin (t - θ₀) ≠ 1
    · have h1 : ContDiffAt ℝ ∞ (fun u : ℝ => sin (u - θ₀)) t :=
        (contDiff_sin.comp (contDiff_id.sub contDiff_const)).contDiffAt
      have h2 : ContDiffAt ℝ ∞ (fun u : ℝ => arcsin (sin (u - θ₀))) t :=
        ContDiffAt.comp (g := arcsin) (f := fun u : ℝ => sin (u - θ₀)) t
          (contDiffAt_arcsin ht.1 ht.2) h1
      exact hχ.contDiffAt.mul h2
    · have hcos : cos (t - θ₀) = 0 := by
        have h1 := sin_sq_add_cos_sq (t - θ₀)
        have h2 : sin (t - θ₀) = -1 ∨ sin (t - θ₀) = 1 := by
          by_contra hcon
          rw [not_or] at hcon
          exact ht hcon
        rcases h2 with h2 | h2 <;> rw [h2] at h1 <;> nlinarith
      have hev : ∀ᶠ u in 𝓝 t, cos (u - θ₀) < a₀ :=
        (isOpen_lt (continuous_cos.comp (continuous_id.sub continuous_const))
          continuous_const).mem_nhds (by
            show cos (t - θ₀) < a₀
            rw [hcos]
            exact ha₀)
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hev] with u hu
      rw [hχ0 u hu.le, zero_mul]
  refine ⟨fun i t => if i = i₀ then χ t else 0,
    fun i t => if i = i₀ then χ t * arcsin (sin (t - θ₀)) else 0, fun i => ?_, fun i => ?_,
    fun i t => ?_, fun i t => ?_, fun i t => ?_, fun i t => ?_, fun i t hc => ?_,
    fun i t hc => ?_, fun ϑ hϑ => ?_, fun ϑ hϑ => ?_⟩
  · by_cases hi : i = i₀
    · simpa only [hi, if_true] using hχ
    · simpa only [hi, if_false] using contDiff_const
  · by_cases hi : i = i₀
    · simpa only [hi, if_true] using hS
    · simpa only [hi, if_false] using contDiff_const
  · simp only [hχper t]
  · simp only [hχper t, show t + 2 * π - θ₀ = t - θ₀ + 2 * π by ring, sin_add_two_pi]
  · by_cases hi : i = i₀
    · simpa only [hi, if_true] using hχnn t
    · simp only [hi, if_false, le_refl]
  · by_cases hi : i = i₀
    · simpa only [hi, if_true] using hχle t
    · simp only [hi, if_false, zero_le_one]
  · by_cases hi : i = i₀
    · refine ⟨hi, ?_⟩
      simp only [hi, if_true] at hc
      have hcos : cos ρ ≤ cos (t - θ₀) := by
        by_contra hcon
        exact hc (hχ0 t (by linarith [not_le.1 hcon]))
      have hab : θ₀ - ρ ≤ θ₀ + ρ := by linarith
      have hb : θ₀ + ρ < θ₀ - ρ + 2 * π := by linarith
      obtain ⟨k, hk⟩ := (CircleArc.exists_int_mem_Icc_iff_cos hab hb).2 (by
        rw [show (θ₀ + ρ - (θ₀ - ρ)) / 2 = ρ by ring, show (θ₀ - ρ + (θ₀ + ρ)) / 2 = θ₀ by ring]
        exact hcos)
      refine ⟨t + k * (2 * π) - θ₀, -k, abs_le.2 ⟨by linarith [hk.1], by linarith [hk.2]⟩, ?_⟩
      push_cast
      ring
    · simp only [hi, if_false, ne_eq, not_true_eq_false] at hc
  · by_cases hi : i = i₀
    · simp only [hi, if_true] at hc ⊢
      rw [hc, zero_mul]
    · simp only [hi, if_false]
  · have hev : ∀ᶠ t in 𝓝 (θ₀ + ϑ), a₁ < cos (t - θ₀) :=
      (isOpen_lt continuous_const (continuous_cos.comp
        (continuous_id.sub continuous_const))).mem_nhds (hplat ϑ hϑ)
    filter_upwards [hev] with t ht
    simp only [if_true]
    exact hχ1 t ht.le
  · have h1 := abs_le.1 hϑ
    simp only [if_true, hχ1 _ (hplat ϑ hϑ).le, one_mul, add_sub_cancel_left]
    exact arcsin_sin (by linarith) (by linarith)

/-- Two segments of the plane from a common point, one along the first axis and one along the
second, meet only at this point. -/
theorem eq_zero_of_axes_eq {x₀ : EuclideanSpace ℝ (Fin 2)} {a b : ℝ}
    (h : x₀ + !₂[a, 0] = x₀ + !₂[0, b]) : a = 0 ∧ b = 0 := by
  have h' := add_left_cancel h
  have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) h'
  have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 1) h'
  simp at h0 h1
  exact ⟨h0, h1.symm⟩

/-- A closed plane curve of period `2π` that runs along a segment at constant nonzero speed for
the parameters within `ρ` of a given one has `ρ < π`. -/
theorem lt_pi_of_straight {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : Function.Periodic γ (2 * π)) {x₀ : EuclideanSpace ℝ (Fin 2)} {θ ρ v : ℝ} (hv : v ≠ 0)
    (h : ∀ ϑ, |ϑ| ≤ ρ → γ (θ + ϑ) = x₀ + !₂[v * ϑ, 0]) : ρ < π := by
  by_contra hcon
  have hπ : π ≤ ρ := not_lt.1 hcon
  have e1 := h (-π) (by rwa [abs_neg, abs_of_pos pi_pos])
  have e2 := h π (by rwa [abs_of_pos pi_pos])
  have e3 : γ (θ + π) = γ (θ + -π) := by
    rw [show θ + π = θ + -π + 2 * π by ring, hγ]
  rw [e1, e2] at e3
  have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) (add_left_cancel e3)
  simp only [Matrix.cons_val_zero] at h0
  have : v * π = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · exact hv h
  · exact pi_ne_zero h

/-! ### Heights with plateaus -/

/-- **Heights with plateaus over a straight crossing.**  Let the plane diagram `D₁` run, for
the parameters within `ρ < π` of `θ₁` on the circle `i₁` and of `θ₂` on the circle `i₂`, along
two segments through the point `x₀` in the directions of the two axes, the first one being the
overcrossing at `x₀`.  Then there are smooth `2π`-periodic heights on the circles, larger on
the overcrossing at every crossing, which are equal to `3 / 4` near the middle half of the
first window and to `1 / 4` near the middle half of the second. -/
theorem exists_plateau_height {n : ℕ} (D₁ : PlaneDiagram n) {i₁ i₂ : Fin n} {θ₁ θ₂ : ℝ}
    (hne : ¬ SameParam i₁ i₂ θ₁ θ₂) (hov : D₁.IsOver i₁ θ₁)
    {x₀ : EuclideanSpace ℝ (Fin 2)} {ρ v₁ v₂ σ : ℝ} (hρ : 0 < ρ) (hρπ : ρ < π) (hv₁ : 0 < v₁)
    (hv₂ : 0 < v₂) (hσ : |σ| = 1)
    (h₁ : ∀ ϑ, |ϑ| ≤ ρ → D₁ i₁ (θ₁ + ϑ) = x₀ + !₂[v₁ * ϑ, 0])
    (h₂ : ∀ ϑ, |ϑ| ≤ ρ → D₁ i₂ (θ₂ + ϑ) = x₀ + !₂[0, σ * v₂ * ϑ]) :
    ∃ h : Fin n → ℝ → ℝ, (∀ i, ContDiff ℝ ∞ (h i)) ∧
      (∀ i, Function.Periodic (h i) (2 * π)) ∧
      (∀ i j s t, D₁ i s = D₁ j t → ¬ SameParam i j s t → (D₁.IsOver i s ↔ h j t < h i s)) ∧
      (∀ ϑ, |ϑ| ≤ ρ / 2 → ∀ᶠ t in 𝓝 (θ₁ + ϑ), h i₁ t = 3 / 4) ∧
      ∀ ϑ, |ϑ| ≤ ρ / 2 → ∀ᶠ t in 𝓝 (θ₂ + ϑ), h i₂ t = 1 / 4 := by
  obtain ⟨c₁, -, hc₁, -, hp₁, -, h0₁, h1₁, hw₁, -, hpl₁, -⟩ :=
    exists_window_cutoff i₁ θ₁ hρ hρπ
  obtain ⟨c₂, -, hc₂, -, hp₂, -, h0₂, h1₂, hw₂, -, hpl₂, -⟩ :=
    exists_window_cutoff i₂ θ₂ hρ hρπ
  obtain ⟨h₀, hh₀, hh₀p, hh₀v⟩ := D₁.exists_height
  have hσ0 : σ ≠ 0 := by
    rintro rfl
    simp at hσ
  -- the diagram on the two windows
  have hval₁ : ∀ i t, c₁ i t ≠ 0 → ∃ (ϑ : ℝ) (m : ℤ), i = i₁ ∧ t = θ₁ + ϑ + m * (2 * π) ∧
      D₁ i t = x₀ + !₂[v₁ * ϑ, 0] := by
    intro i t hc
    obtain ⟨rfl, ϑ, m, hϑ, rfl⟩ := hw₁ i t hc
    exact ⟨ϑ, m, rfl, rfl, by rw [(D₁.periodic i).int_mul m, h₁ ϑ hϑ]⟩
  have hval₂ : ∀ i t, c₂ i t ≠ 0 → ∃ (ϑ : ℝ) (m : ℤ), i = i₂ ∧ t = θ₂ + ϑ + m * (2 * π) ∧
      D₁ i t = x₀ + !₂[0, σ * v₂ * ϑ] := by
    intro i t hc
    obtain ⟨rfl, ϑ, m, hϑ, rfl⟩ := hw₂ i t hc
    exact ⟨ϑ, m, rfl, rfl, by rw [(D₁.periodic i).int_mul m, h₂ ϑ hϑ]⟩
  have hz : (!₂[(0 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) = 0 := by
    ext k
    fin_cases k <;> simp
  have hx₁ : D₁ i₁ θ₁ = x₀ := by
    have := h₁ 0 (by simpa using hρ.le)
    rwa [add_zero, mul_zero, hz, add_zero] at this
  have hx₂ : D₁ i₂ θ₂ = x₀ := by
    have := h₂ 0 (by simpa using hρ.le)
    rwa [add_zero, mul_zero, hz, add_zero] at this
  have hunder : ¬ D₁.IsOver i₂ θ₂ := (D₁.isOver_xor (hx₁.trans hx₂.symm) hne).1 hov
  -- two parameters of one window with the same image are the same
  have G1 : ∀ i j s t, c₁ i s ≠ 0 → c₁ j t ≠ 0 → D₁ i s = D₁ j t → SameParam i j s t := by
    intro i j s t hs ht hst
    obtain ⟨ϑ, m, rfl, rfl, e⟩ := hval₁ i s hs
    obtain ⟨ϑ', m', rfl, rfl, e'⟩ := hval₁ j t ht
    rw [e, e'] at hst
    have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) (add_left_cancel hst)
    simp only [Matrix.cons_val_zero] at h0
    have hϑ : ϑ = ϑ' := mul_left_cancel₀ hv₁.ne' h0
    refine ⟨rfl, m - m', ?_⟩
    rw [hϑ]
    push_cast
    ring
  have G2 : ∀ i j s t, c₂ i s ≠ 0 → c₂ j t ≠ 0 → D₁ i s = D₁ j t → SameParam i j s t := by
    intro i j s t hs ht hst
    obtain ⟨ϑ, m, rfl, rfl, e⟩ := hval₂ i s hs
    obtain ⟨ϑ', m', rfl, rfl, e'⟩ := hval₂ j t ht
    rw [e, e'] at hst
    have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 1) (add_left_cancel hst)
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h1
    have hϑ : ϑ = ϑ' := mul_left_cancel₀ (mul_ne_zero hσ0 hv₂.ne') h1
    refine ⟨rfl, m - m', ?_⟩
    rw [hϑ]
    push_cast
    ring
  -- a common point of the two windows is the crossing, where the second window passes under
  have G3 : ∀ i j s t, c₂ i s ≠ 0 → c₁ j t ≠ 0 → D₁ i s = D₁ j t → ¬ D₁.IsOver i s := by
    intro i j s t hs ht hst
    obtain ⟨ϑ, m, rfl, rfl, e⟩ := hval₂ i s hs
    obtain ⟨ϑ', m', rfl, rfl, e'⟩ := hval₁ j t ht
    rw [e, e'] at hst
    obtain ⟨ha, hb⟩ := eq_zero_of_axes_eq hst.symm
    have hϑ : ϑ = 0 := by
      rcases mul_eq_zero.1 hb with h | h
      · exact absurd h (mul_ne_zero hσ0 hv₂.ne')
      · exact h
    have hper : Function.Periodic (D₁.IsOver i) (2 * π) := fun t =>
      propext (D₁.isOver_periodic i t)
    rw [hϑ, add_zero, hper.int_mul m]
    exact hunder
  -- the two windows are disjoint
  have G4 : ∀ i t, c₁ i t ≠ 0 → c₂ i t = 0 := by
    intro i t ht
    by_contra ht'
    obtain ⟨ϑ, m, rfl, rfl, e⟩ := hval₁ i t ht
    obtain ⟨ϑ', m', hi, hm, e'⟩ := hval₂ _ _ ht'
    rw [e] at e'
    obtain ⟨ha, hb⟩ := eq_zero_of_axes_eq e'
    have hϑ : ϑ = 0 := by
      rcases mul_eq_zero.1 ha with h | h
      · exact absurd h hv₁.ne'
      · exact h
    have hϑ' : ϑ' = 0 := by
      rcases mul_eq_zero.1 hb with h | h
      · exact absurd h (mul_ne_zero hσ0 hv₂.ne')
      · exact h
    refine hne ⟨hi, m' - m, ?_⟩
    rw [hϑ, hϑ'] at hm
    push_cast
    linarith
  refine ⟨fun i t => h₀ i t + c₁ i t * (3 / 4 - h₀ i t) + c₂ i t * (1 / 4 - h₀ i t),
    fun i => ?_, fun i t => ?_, ?_, fun ϑ hϑ => ?_, fun ϑ hϑ => ?_⟩
  · exact ((hh₀ i).add ((hc₁ i).mul (contDiff_const.sub (hh₀ i)))).add
      ((hc₂ i).mul (contDiff_const.sub (hh₀ i)))
  · simp only [hh₀p i t, hp₁ i t, hp₂ i t]
  · -- at every crossing the overcrossing is higher
    have key : ∀ i j s t, D₁ i s = D₁ j t → ¬ SameParam i j s t → D₁.IsOver i s →
        h₀ j t + c₁ j t * (3 / 4 - h₀ j t) + c₂ j t * (1 / 4 - h₀ j t) <
          h₀ i s + c₁ i s * (3 / 4 - h₀ i s) + c₂ i s * (1 / 4 - h₀ i s) := by
      intro i j s t hst hns ho
      have hns' : ¬ SameParam j i t s := by
        rintro ⟨rfl, k, hk⟩
        exact hns ⟨rfl, -k, by push_cast; linarith⟩
      have ho' : ¬ D₁.IsOver j t := (D₁.isOver_xor hst hns).1 ho
      rw [(hh₀v i s ⟨j, t, hst, hns⟩).1 ho, (hh₀v j t ⟨i, s, hst.symm, hns'⟩).2 ho']
      rcases eq_or_ne (c₁ j t) 0 with a | a
      · rcases eq_or_ne (c₂ j t) 0 with b | b
        · rcases eq_or_ne (c₁ i s) 0 with d | d
          · rw [a, b, d]
            linarith [h1₂ i s]
          · rw [a, b, G4 i s d]
            linarith [h1₁ i s]
        · have d : c₂ i s = 0 := by
            by_contra d
            exact hns (G2 i j s t d b hst)
          rw [a, d]
          linarith [h1₁ i s, h1₂ j t]
      · have d : c₁ i s = 0 := by
          by_contra d
          exact hns (G1 i j s t d a hst)
        have d' : c₂ i s = 0 := by
          by_contra d'
          exact G3 i j s t d' a hst ho
        rw [G4 j t a, d, d']
        linarith [h1₁ j t]
    intro i j s t hst hns
    have hns' : ¬ SameParam j i t s := by
      rintro ⟨rfl, k, hk⟩
      exact hns ⟨rfl, -k, by push_cast; linarith⟩
    refine ⟨key i j s t hst hns, fun hlt => ?_⟩
    by_contra ho
    have ho' : D₁.IsOver j t := by
      by_contra hc
      exact ho ((D₁.isOver_xor hst hns).2 hc)
    exact lt_asymm hlt (key j i t s hst.symm hns' ho')
  · filter_upwards [hpl₁ ϑ hϑ] with t ht
    rw [ht, G4 i₁ t (by rw [ht]; exact one_ne_zero)]
    ring
  · filter_upwards [hpl₂ ϑ hϑ] with t ht
    have hc : c₁ i₂ t = 0 := by
      by_contra hc
      have := G4 i₂ t hc
      rw [ht] at this
      exact one_ne_zero this
    rw [ht, hc]
    ring

/-! ### Angles with plateaus -/

/-- **Angles that are constant on two windows.**  Given two disjoint windows of half-width
`ρ < π` around the points `θ₁` and `θ₂` of the circles `i₁` and `i₂`, integers `k i` and two
angles `a₁`, `a₂`, there are smooth angle functions on the circles which advance by `k i` full
turns over a period and are equal to `a₁` on the middle half of the first window and to `a₂` on
the middle half of the second. -/
theorem exists_plateau_angle {n : ℕ} {i₁ i₂ : Fin n} {θ₁ θ₂ ρ : ℝ} (hρ : 0 < ρ) (hρπ : ρ < π)
    (hdis : i₁ = i₂ → ∀ (ϑ ϑ' : ℝ) (m : ℤ), |ϑ| ≤ ρ → |ϑ'| ≤ ρ →
      θ₁ + ϑ ≠ θ₂ + ϑ' + m * (2 * π))
    (k : Fin n → ℤ) (a₁ a₂ : ℝ) :
    ∃ φ : Fin n → ℝ → ℝ, (∀ i, ContDiff ℝ ∞ (φ i)) ∧
      (∀ i t, φ i (t + 2 * π) = φ i t + k i * (2 * π)) ∧
      (∀ ϑ, |ϑ| ≤ ρ / 2 → φ i₁ (θ₁ + ϑ) = a₁) ∧ ∀ ϑ, |ϑ| ≤ ρ / 2 → φ i₂ (θ₂ + ϑ) = a₂ := by
  obtain ⟨c₁, s₁, hc₁, hs₁, hp₁, hq₁, -, -, hw₁, hz₁, hpl₁, hsv₁⟩ :=
    exists_window_cutoff i₁ θ₁ hρ hρπ
  obtain ⟨c₂, s₂, hc₂, hs₂, hp₂, hq₂, -, -, hw₂, hz₂, hpl₂, hsv₂⟩ :=
    exists_window_cutoff i₂ θ₂ hρ hρπ
  have hdis' : ∀ i t, c₁ i t ≠ 0 → c₂ i t = 0 := by
    intro i t h1
    by_contra h2
    obtain ⟨rfl, ϑ, m, hϑ, rfl⟩ := hw₁ i t h1
    obtain ⟨hi, ϑ', m', hϑ', ht⟩ := hw₂ _ _ h2
    refine hdis hi ϑ ϑ' (m' - m) hϑ hϑ' ?_
    push_cast
    linarith
  refine ⟨fun i t => k i * t - c₁ i t * (k i * θ₁ - a₁) - s₁ i t * k i -
      c₂ i t * (k i * θ₂ - a₂) - s₂ i t * k i, fun i => ?_, fun i t => ?_, fun ϑ hϑ => ?_,
    fun ϑ hϑ => ?_⟩
  · exact ((((contDiff_const.mul contDiff_id).sub ((hc₁ i).mul contDiff_const)).sub
      ((hs₁ i).mul contDiff_const)).sub ((hc₂ i).mul contDiff_const)).sub
        ((hs₂ i).mul contDiff_const)
  · simp only [hp₁ i t, hq₁ i t, hp₂ i t, hq₂ i t]
    ring
  · have h1 : c₁ i₁ (θ₁ + ϑ) = 1 := (hpl₁ ϑ hϑ).self_of_nhds
    have h2 : c₂ i₁ (θ₁ + ϑ) = 0 := hdis' _ _ (by rw [h1]; exact one_ne_zero)
    simp only [h1, h2, hsv₁ ϑ hϑ, hz₂ _ _ h2]
    ring
  · have h2 : c₂ i₂ (θ₂ + ϑ) = 1 := (hpl₂ ϑ hϑ).self_of_nhds
    have h1 : c₁ i₂ (θ₂ + ϑ) = 0 := by
      by_contra hc
      have := hdis' _ _ hc
      rw [h2] at this
      exact one_ne_zero this
    simp only [h1, h2, hsv₂ ϑ hϑ, hz₁ _ _ h1]
    ring

/-! ### The vertical field turned about a horizontal velocity -/

/-- A curve that is `p + (s - θ) • w` for the parameters `s` near `t` has the velocity `w`
at `t`. -/
theorem deriv_eq_of_eventually_eq_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ : ℝ → E} {p w : E} {θ t : ℝ} (h : ∀ᶠ s in 𝓝 t, γ s = p + (s - θ) • w) :
    deriv γ t = w := by
  have h1 : HasDerivAt (fun s : ℝ => p + (s - θ) • w) w t := by
    simpa using (((hasDerivAt_id t).sub_const θ).smul_const w).const_add p
  exact (h1.congr_of_eventuallyEq h).deriv

/-- The vertical unit vector turned by the angle `θ` about a horizontal vector `T` of `ℝ³`. -/
theorem normalRot_normalPart_vertical {T : E3} (hT : T 2 = 0) (θ : ℝ) :
    Knot.normalRot T (Knot.normalPart T (EuclideanSpace.single 2 1)) θ =
      !₂[sin θ * (‖T‖⁻¹ * T 1), -(sin θ * (‖T‖⁻¹ * T 0)), cos θ] := by
  have h0 : inner ℝ (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) T = 0 := by
    rw [EuclideanSpace.inner_single_left]
    simp [hT]
  rw [Knot.normalPart_of_inner_eq_zero h0]
  ext k
  fin_cases k <;> simp [Knot.normalRot, Knot.normalQuarter, Knot.cross, hT]

/-- The length of a vector of `ℝ³` along the first axis. -/
theorem norm_axis_zero (v : ℝ) : ‖(!₂[v, 0, 0] : E3)‖ = |v| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp [Real.sqrt_sq_eq_abs]

/-- The length of a vector of `ℝ³` along the second axis. -/
theorem norm_axis_one (v : ℝ) : ‖(!₂[0, v, 0] : E3)‖ = |v| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp [Real.sqrt_sq_eq_abs]

end KauffmanSphere

end Skein
