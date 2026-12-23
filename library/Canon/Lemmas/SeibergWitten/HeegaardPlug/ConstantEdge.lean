/-
The fields that belong to constant edges.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuideVector

/-!
# Constant edges

If the edge of a disc is one point, then the field does not move, and the real lines stay real. The
lines are turned in the neck only.

## Main results

* `SeibergWitten.HeegaardPlug.im_curlField_edgeGuide`
* `SeibergWitten.HeegaardPlug.cutForm_edgeGuide_const`
* `SeibergWitten.HeegaardPlug.cutForm_edgeGuide_eq_zero`
* `SeibergWitten.HeegaardPlug.exists_vector_edgeGuide_const`
* `SeibergWitten.HeegaardPlug.abs_cutForm_edgeGuide_le`
-/

open Complex Filter Topology

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The derivative of a function in a direction in which it is constant. -/
private theorem fderiv_apply_eq_zero {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x v : E}
    (h : ∀ t : ℝ, f (x + t • v) = f x) : fderiv ℝ f x v = 0 := by
  by_cases hf : DifferentiableAt ℝ f x
  · have h1 : HasDerivAt (fun t : ℝ => f (x + t • v)) (fderiv ℝ f x v) 0 :=
      hf.hasFDerivAt.hasLineDerivAt v
    simp only [h] at h1
    exact h1.unique (hasDerivAt_const 0 (f x))
  · rw [fderiv_zero_of_not_differentiableAt hf]
    rfl

/-- The derivative of a real function is real. -/
private theorem im_fderiv_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℂ}
    (h : ∀ x, (f x).im = 0) (x v : E) : (fderiv ℝ f x v).im = 0 := by
  by_cases hf : DifferentiableAt ℝ f x
  · have h1 := (imCLM.hasFDerivAt.comp x hf.hasFDerivAt).unique
      ((hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq (.of_forall h))
    exact congrArg (fun L : E →L[ℝ] ℝ => L v) h1
  · rw [fderiv_zero_of_not_differentiableAt hf]
    rfl

/-- **Constant edges**: the real lines stay real. -/
theorem im_curlField_edgeGuide (w σ μ d D : ℝ) (ν : ℂ × ℝ → ℂ) (h r : ℝ → ℝ) (y s x t : ℝ) :
    (curlField ((edgeGuide w σ μ d D ν h fun _ => y).cutForm r) (s, x, t)).1.im = 0 := by
  set E := edgeGuide w σ μ d D ν h fun _ => y with hE
  have h1 (s s' t : ℝ) : E.curve (s, t) = E.curve (s', t) := by
    simp [hE, edgeGuide, edgeCurve]
  have h2 (p : ℝ × ℝ) : (E.curve p).im = 0 := by
    simp [hE, edgeGuide, edgeCurve]
  have h3 (p : ℝ × ℝ) : (E.vector p).1.im = 0 := by
    have h4 : fderiv ℝ E.curve p (1, 0) = 0 := fderiv_apply_eq_zero fun t => by
      rw [show p + t • ((1 : ℝ), (0 : ℝ)) = (p.1 + t, p.2) by ext <;> simp]
      exact h1 _ p.1 p.2
    simp [Guide.vector, h4, im_fderiv_apply h2, quarterTurn]
  have h4 (s x t : ℝ) : E.cutForm r (s, x, t) = 0 := by
    simp [Guide.cutForm, Guide.form, h2, h3]
  have h5 : fderiv ℝ (E.cutForm r) (s, x, t) (0, 0, 1) = 0 := fderiv_apply_eq_zero fun ε => by
    simp [h4]
  have h6 : fderiv ℝ (E.cutForm r) (s, x, t) (0, 1, 0) = 0 := fderiv_apply_eq_zero fun ε => by
    have h6 := h4 s (x + ε) t
    rw [ofReal_add] at h6
    simp [h4, h6]
  rw [curlField, h5, h6]
  exact sub_self 0

/-- The one-form of a constant edge does not depend on the time. -/
theorem cutForm_edgeGuide_const (w σ μ d D : ℝ) (ν : ℂ × ℝ → ℂ) (h r : ℝ → ℝ) (y s : ℝ)
    (p : ℂ × ℝ) : (edgeGuide w σ μ d D ν h fun _ => y).cutForm r (s, p) =
      (edgeGuide w σ μ d D ν h fun _ => y).cutForm r (0, p) := by
  set E := edgeGuide w σ μ d D ν h fun _ => y with hE
  have h0 {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ × ℝ → F}
      (hf : ∀ x, f (x + (s, 0)) = f x) (x : ℝ × ℝ) : fderiv ℝ f (x + (s, 0)) = fderiv ℝ f x := by
    rw [← fderiv_comp_add_right, funext hf]
  have h1 (x : ℝ × ℝ) : E.curve (x + (s, 0)) = E.curve x := by
    simp [hE, edgeGuide, edgeCurve]
  have h2 (x : ℝ × ℝ) : E.vector (x + (s, 0)) = E.vector x := by
    simp [Guide.vector, h1, h0 h1]
  have h3 (x : ℝ × ℝ) : E.change (x + (s, 0)) = E.change x := by
    simp [Guide.change, h0 (f := fun x => (E.vector x).2) fun x => by rw [h2]]
  have h4 (x : ℝ × ℝ) : E.tilt (x + (s, 0)) = E.tilt x := by
    simp [Guide.tilt, Guide.pairing, Guide.slope, h1, h2, h3, h0 h1]
  have h5 : (s, p.2) = (0, p.2) + (s, (0 : ℝ)) := by simp
  simp only [Guide.cutForm, Guide.form, Guide.wave, h5, h1, h2, h3, h4]

section Bounds

variable {w σ μ d D : ℝ} {ν : ℂ × ℝ → ℂ} {h r : ℝ → ℝ} (y : ℝ)

/-- The curve of a constant edge. -/
private theorem curve_edgeGuide_const (s t : ℝ) :
    (edgeGuide w σ μ d D ν h fun _ => y).curve (s, t) =
      (Real.smoothTransition (((D - t) / μ - 1) / (d - 2)) * y +
        Real.smoothTransition (2 - 16 * t / μ) *
          (y - Real.smoothTransition (((D - t) / μ - 1) / (d - 2)) * y) : ℝ) := by
  simp [edgeGuide, edgeCurve]

/-- The square of the length does not change in the directions across the lines. -/
private theorem fderiv_turnSq_eq_zero (ν : ℂ) : fderiv ℝ (turnSq ν) (0, 1) (I, 0) = 0 := by
  by_cases h : DifferentiableAt ℝ (turnSq ν) (0, 1)
  · have h1 : HasDerivAt (fun t : ℝ => turnSq ν ((0, 1) + t • (I, 0)))
        (fderiv ℝ (turnSq ν) (0, 1) (I, 0)) 0 := h.hasFDerivAt.hasLineDerivAt _
    have h2 : HasDerivAt (fun t : ℝ => t ^ 2 * turnSq ν (I, 0) + 1) 0 0 :=
      ((((hasDerivAt_id (0 : ℝ)).pow 2).mul_const _).add_const 1).congr_deriv (by simp)
    refine h1.unique (h2.congr_of_eventuallyEq (.of_forall fun t => ?_))
    simp [turnSq, quarterTurn]
    ring
  · rw [fderiv_zero_of_not_differentiableAt h]
    rfl

/-- Where the curve does not move, its vector is that of the lines. -/
private theorem Guide.vector_eq {E : Guide} {x : ℝ × ℝ} (h : fderiv ℝ E.curve x = 0) :
    E.vector x = (0, 1) ∧ E.tilt x = 0 := by
  have h1 (ν : ℂ) : turnSq ν (0, 1) = 1 := by simp [turnSq, quarterTurn]
  have h2 : E.vector x = (0, 1) := by
    simp [vector, h, quarterTurn, h1]
  have h3 (a : ℂ) : E.slope x a = 0 := by
    simp [slope, h2, h1]
  have h4 : E.pairing x (I, 0) = 0 := by
    rw [pairing, h2, fderiv_turnSq_eq_zero, zero_div]
  exact ⟨h2, Complex.ext (by simp [tilt, h3]) (by simp [tilt, h3, h4])⟩

/-- Outside the neck the curve of a constant edge is constant. -/
private theorem exists_curve_edgeGuide_eventuallyEq (hμ : 0 < μ) (hd : 2 < d) (hD : μ * d ≤ D)
    {t : ℝ} (ht : t < D - μ * (d - 1) ∨ D - μ < t) (s : ℝ) :
    ∃ k : ℝ, (edgeGuide w σ μ d D ν h fun _ => y).curve =ᶠ[𝓝 (s, t)] fun _ => (k : ℂ) := by
  rcases ht with ht | ht
  · refine ⟨y, ((continuous_snd.tendsto (s, t)).eventually (gt_mem_nhds ht)).mono fun x hx => ?_⟩
    rw [curve_edgeGuide_const, Real.smoothTransition.one_of_one_le]
    · simp
    · have h1 : d - 1 ≤ (D - x.2) / μ := (le_div_iff₀ hμ).2 (by linarith)
      exact (one_le_div (by linarith)).2 (by linarith)
  · refine ⟨0, ((continuous_snd.tendsto (s, t)).eventually (lt_mem_nhds ht)).mono fun x hx => ?_⟩
    rw [curve_edgeGuide_const,
      Real.smoothTransition.zero_of_nonpos (x := ((D - x.2) / μ - 1) / _),
      Real.smoothTransition.zero_of_nonpos]
    · simp
    · have h1 : 1 ≤ 16 * x.2 / μ / 2 := by
        rw [div_div, le_div_iff₀ (by positivity)]
        nlinarith
      linarith
    · have h1 : (D - x.2) / μ ≤ 1 := (div_le_one hμ).2 (by linarith)
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)

/-- **The one-form of a constant edge** is zero outside the neck. -/
theorem cutForm_edgeGuide_eq_zero (hμ : 0 < μ) (hd : 2 < d) (hD : μ * d ≤ D) {t : ℝ}
    (ht : t < D - μ * (d - 1) ∨ D - μ < t) (s : ℝ) (z : ℂ) :
    (edgeGuide w σ μ d D ν h fun _ => y).cutForm r (s, z, t) = 0 := by
  obtain ⟨k, hk⟩ := exists_curve_edgeGuide_eventuallyEq (w := w) (σ := σ) (ν := ν) (h := h) y
    hμ hd hD ht s
  obtain ⟨h1, h2⟩ := Guide.vector_eq
    ((hasFDerivAt_const (k : ℂ) (s, t)).congr_of_eventuallyEq hk).fderiv
  simp [Guide.cutForm, Guide.form, h1, h2, hk.self_of_nhds]

/-- The vector of a constant edge behind the front. -/
private theorem exists_vector_edgeGuide_eq {t : ℝ} (ht : μ ≤ t) (hh : 0 < h t) (s : ℝ) :
    let E := edgeGuide w σ μ d D ν h fun _ => y
    ∃ β : ℝ, fderiv ℝ E.curve (s, t) (0, 1) = β ∧
      E.vector (s, t) = (√(h t * β ^ 2 + 1))⁻¹ • ((β : ℂ), (1 : ℝ)) ∧ E.tilt (s, t) = 0 := by
  intro E
  have h1 (z : ℂ) : E.turn (z, t) = h t * I := if_neg ht.not_gt
  have h2 (x : ℝ × ℝ) : (E.curve x).im = 0 := by
    simp [E, edgeGuide, edgeCurve]
  have h3 : fderiv ℝ E.curve (s, t) (1, 0) = 0 := fderiv_apply_eq_zero fun x => by
    simp [E, edgeGuide, edgeCurve]
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, fderiv ℝ E.curve (s, t) (0, 1) = β :=
    ⟨_, Complex.ext rfl (im_fderiv_apply h2 _ _)⟩
  have h4 : E.vector (s, t) = (√(h t * β ^ 2 + 1))⁻¹ • ((β : ℂ), (1 : ℝ)) := by
    have h4 : turnSq (h t * I) ((β : ℂ), (1 : ℝ)) = h t * β ^ 2 + 1 := by
      simp [turnSq_mul_I hh.ne']
    simp [Guide.vector, h1, h3, hβ, quarterTurn, h4]
  have h5 (a : ℂ) : E.slope (s, t) a = 0 := by
    simp [Guide.slope, h1]
  have h6 : E.pairing (s, t) (I, 0) = 0 := by
    have h6 := Guide.pairing_eq hh (h1 (E.curve (s, t))) (by simp [h4])
    have h7 : E.pairing (s, t) (I, 0) = E.pairing (s, t) ((1 : ℝ) * I, 1) -
        E.pairing (s, t) ((0 : ℝ) * I, 1) := by
      rw [Guide.pairing, Guide.pairing, Guide.pairing, ← sub_div, ← map_sub]
      simp
    rw [h7, h6, h6, sub_self]
  exact ⟨β, hβ, h4, Complex.ext (by simp [Guide.tilt, h5]) (by simp [Guide.tilt, h5, h6])⟩

/-- **The vector of a constant edge** is real, and the field is not tilted. -/
theorem exists_vector_edgeGuide_const (hμ : 0 < μ) (hd : 2 < d) (hD : μ * d ≤ D) {t : ℝ}
    (hh : 0 < h t) (s : ℝ) : let E := edgeGuide w σ μ d D ν h fun _ => y
    ∃ β k : ℝ, fderiv ℝ E.curve (s, t) (0, 1) = β ∧ E.vector (s, t) = k • ((β : ℂ), (1 : ℝ)) ∧
      E.tilt (s, t) = 0 := by
  intro E
  by_cases ht : μ ≤ t
  · obtain ⟨β, h1⟩ := exists_vector_edgeGuide_eq (w := w) (σ := σ) (d := d) (D := D) (ν := ν) y
      ht hh s
    exact ⟨β, _, h1⟩
  · obtain ⟨k, hk⟩ := exists_curve_edgeGuide_eventuallyEq (w := w) (σ := σ) (ν := ν) (h := h) y
      hμ hd hD (t := t) (.inl (by linarith)) s
    have h1 : fderiv ℝ E.curve (s, t) = 0 :=
      ((hasFDerivAt_const (k : ℂ) (s, t)).congr_of_eventuallyEq hk).fderiv
    obtain ⟨h2, h3⟩ := Guide.vector_eq h1
    exact ⟨0, 1, by simp [E, h1], by simpa using h2, h3⟩

/-- **The one-form of a constant edge** is small near the real lines. -/
theorem abs_cutForm_edgeGuide_le {t : ℝ} (ht : μ ≤ t) (hh : 0 < h t) (s : ℝ) (z : ℂ) :
    |((edgeGuide w σ μ d D ν h fun _ => y).cutForm r (s, z, t)).1| ≤ |z.im| ∧
      √(h t) * |((edgeGuide w σ μ d D ν h fun _ => y).cutForm r (s, z, t)).2| ≤ |z.im| := by
  obtain ⟨β, -, h1, h2⟩ := exists_vector_edgeGuide_eq (w := w) (σ := σ) (d := d) (D := D) (ν := ν) y
    ht hh s
  set E := edgeGuide w σ μ d D ν h fun _ => (y : ℂ) with hE
  have h3 : (E.curve (s, t)).im = 0 := by
    simp [hE, edgeGuide, edgeCurve]
  have h4 : 1 ≤ √(h t * β ^ 2 + 1) := Real.one_le_sqrt.2 (by nlinarith [sq_nonneg β])
  set k := (√(h t * β ^ 2 + 1))⁻¹
  have hk0 : 0 < k := inv_pos.2 (one_pos.trans_le h4)
  have hk1 : k ≤ 1 := inv_le_one_of_one_le₀ h4
  have h5 : E.form (s, z, t) = ((1 - k) * z.im, k * β * z.im) := by
    simp [Guide.form, h1, h2, h3]
  have h6 : √(h t) * (k * |β|) ≤ 1 := by
    have h6 : √(h t) * |β| ≤ √(h t * β ^ 2 + 1) := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul hh.le]
      exact Real.sqrt_le_sqrt (by linarith)
    calc √(h t) * (k * |β|) = √(h t) * |β| / √(h t * β ^ 2 + 1) := by ring
      _ ≤ 1 := (div_le_one (one_pos.trans_le h4)).2 h6
  have h7 (q : ℝ) : |Real.smoothTransition q| ≤ 1 := by
    rw [abs_of_nonneg (Real.smoothTransition.nonneg q)]
    exact Real.smoothTransition.le_one q
  rw [Guide.cutForm, h5]
  simp only [Prod.smul_mk, smul_eq_mul, abs_mul, abs_of_pos hk0, abs_of_nonneg (sub_nonneg.2 hk1)]
  constructor
  · exact (mul_le_of_le_one_left (by positivity) (h7 _)).trans
      (mul_le_of_le_one_left (abs_nonneg _) (by linarith))
  · calc √(h t) * (|Real.smoothTransition (2 - (z.im / r t) ^ 2)| * (k * |β| * |z.im|))
        = |Real.smoothTransition (2 - (z.im / r t) ^ 2)| * (√(h t) * (k * |β|)) * |z.im| := by ring
      _ ≤ _ := mul_le_of_le_one_left (abs_nonneg _)
        (mul_le_one₀ (h7 _) (by positivity) h6)

end Bounds

end SeibergWitten.HeegaardPlug
