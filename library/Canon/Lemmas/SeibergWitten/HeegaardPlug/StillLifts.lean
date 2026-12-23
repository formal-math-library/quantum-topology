/-
A field that does not move leads the points of one lift to the handles.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ConstantEdge
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuidedField
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NeckHeight

/-!
# The lift of a still field

A still field leads the points of a generator to the axes of the handles. These points are given by
coordinates in the collars of the curves, which are unique up to periods. We show that the field
determines the coordinates: behind the pages it follows the straight way from them to zero.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.IsStill.lift_unique`
-/

open Complex Filter Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {w σ μ d D : ℝ} {ν : ℂ × ℝ → ℂ} {h : ℝ → ℝ}

/-- The profile of the curves of constant edges behind the pages. -/
private def profile (μ d D t : ℝ) : ℝ := Real.smoothTransition (((D - t) / μ - 1) / (d - 2))

private theorem contDiff_profile : ContDiff ℝ ∞ (profile μ d D) := by
  unfold profile
  exact Real.smoothTransition.contDiff.comp (by fun_prop)

/-- The profile is not constant. -/
private theorem exists_deriv_profile_ne_zero (hμ : 0 < μ) (hd : 2 < d) (hD : μ * d ≤ D) :
    ∃ t ∈ Ioo μ (D - μ), deriv (profile μ d D) t ≠ 0 := by
  have h0 : μ < D - μ := by nlinarith
  have h1 : profile μ d D μ = 1 := Real.smoothTransition.one_of_one_le <|
    (one_le_div (by linarith)).2 (by
      have := (le_div_iff₀ hμ).2 (show (d - 1) * μ ≤ D - μ by linarith)
      linarith)
  have h2 : profile μ d D (D - μ) = 0 := Real.smoothTransition.zero_of_nonpos <| by
    rw [sub_sub_cancel, div_self hμ.ne', sub_self, zero_div]
  obtain ⟨t, ht, h3⟩ := exists_deriv_eq_slope (profile μ d D) h0
    contDiff_profile.continuous.continuousOn
      (contDiff_profile.differentiable (by simp)).differentiableOn
  refine ⟨t, ht, ?_⟩
  rw [h3, h1, h2]
  exact div_ne_zero (by norm_num) (by linarith)

/-- The one-form of a constant edge determines its speed. -/
private theorem exists_form_edgeGuide_eq (hμ : 0 < μ) (hd : 2 < d) (hD : μ * d ≤ D) {t : ℝ}
    (ht : μ < t) (hh : 0 < h t) (y : ℝ) : ∃ k : ℝ, k ≠ 0 ∧ ∀ x : ℝ,
      (edgeGuide w σ μ d D ν h fun _ => y).form (0, x * I, t) =
        ((1 - k) * x, k * (y * deriv (profile μ d D) t) * x) := by
  set E := edgeGuide w σ μ d D ν h fun _ => (y : ℂ) with hE
  obtain ⟨β, k, h1, h2, h3⟩ := exists_vector_edgeGuide_const (w := w) (σ := σ) (ν := ν) y hμ hd hD
    hh 0
  rw [← hE] at h1 h2 h3
  have h4 (p : ℝ × ℝ) : (E.curve p).im = 0 := by
    simp [hE, edgeGuide, edgeCurve]
  -- the curve moves with the profile
  have h5 : E.curve =ᶠ[𝓝 (0, t)] fun x => (profile μ d D x.2 * y : ℝ) := by
    filter_upwards [(continuous_snd.tendsto ((0 : ℝ), t)).eventually (lt_mem_nhds ht)] with x hx
    have h5 : Real.smoothTransition (2 - 16 * x.2 / μ) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by
        have := (one_lt_div hμ).2 hx
        rw [mul_div_assoc]
        linarith)
    simp [hE, edgeGuide, edgeCurve, h5, profile]
  have h6 : HasDerivAt (profile μ d D) (deriv (profile μ d D) t) t :=
    (contDiff_profile.differentiable (by simp) t).hasDerivAt
  replace h6 := (ofRealCLM.hasFDerivAt.comp ((0 : ℝ), t) ((h6.mul_const y).comp_hasFDerivAt
    ((0 : ℝ), t) hasFDerivAt_snd)).congr_of_eventuallyEq h5
  rw [h6.fderiv] at h1
  have h7 : β = y * deriv (profile μ d D) t := by
    simpa [mul_comm] using (congrArg re h1).symm
  refine ⟨k, ?_, fun x => by simp [Guide.form, h2, h3, h4, ← h7]⟩
  rintro rfl
  have h8 : E.turn (E.curve (0, t), t) = h t * I := if_neg ht.not_gt
  refine absurd (congrArg Prod.snd h2) ?_
  simp only [Guide.vector, h6.fderiv, h8]
  simp [quarterTurn, Real.sqrt_eq_zero', turnSq_mul_I hh.ne']
  positivity

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ B : ℝ}
  {N : AlignedField F A H P ν ε δ μ B} {η η' : ℝ} {x x' : Fin g ⊕ Fin g → ℝ} {G : ExactField o}

/-- **A still field has one lift.** -/
theorem AlignedField.IsStill.lift_unique (hμ : 0 < μ) (hd : 2 < d) (hη : 0 < η) (hη' : 0 < η')
    (h : N.IsStill η x G) (h' : N.IsStill η' x' G) : x = x' := by
  funext j
  have hD : μ * d ≤ N.delay j := by linarith [N.lt_delay j]
  obtain ⟨t, ht, h0⟩ := exists_deriv_profile_ne_zero hμ hd hD
  have hh : 0 < N.height j t := neckHeight_pos H.stretch_pos hμ.ne' t
  obtain ⟨k, hk, h1⟩ := exists_form_edgeGuide_eq (w := w) (σ := zeroSign j) (ν := ν j) hμ hd hD ht.1
    hh (x j)
  obtain ⟨k', -, h1'⟩ := exists_form_edgeGuide_eq (w := w) (σ := zeroSign j) (ν := ν j) hμ hd hD
    ht.1 hh (x' j)
  -- a point near the real line
  obtain ⟨y, hy, hy'⟩ : ∃ y > 0, y < min η η' * N.height j t / 2 :=
    exists_between (by have := lt_min hη hη'; positivity)
  have h3 {r : ℝ} (hr : 0 < r) (h : min η η' ≤ r) : ((y * I, t) : ℂ × ℝ) ∈ N.strip r j ∧
      Real.smoothTransition (2 - (y / (r * N.height j t / 2)) ^ 2) = 1 := by
    have h3 : y < r * N.height j t / 2 := hy'.trans_le (by gcongr)
    refine ⟨⟨⟨hμ.trans ht.1, by linarith [ht.2]⟩, ?_⟩, Real.smoothTransition.one_of_one_le ?_⟩
    · change |(y * I : ℂ).im| < r * N.height j t
      rw [im_ofReal_mul, I_im, mul_one, abs_of_pos hy]
      linarith
    · have h4 : y / (r * N.height j t / 2) ≤ 1 := (div_le_one (by positivity)).2 h3.le
      have h5 : 0 ≤ y / (r * N.height j t / 2) := by positivity
      nlinarith
  obtain ⟨h4, h5⟩ := h3 hη (min_le_left _ _)
  obtain ⟨h4', h5'⟩ := h3 hη' (min_le_right _ _)
  have h6 (u : ℂ × ℝ) := (h.form_apply j _ h4 u).symm.trans (h'.form_apply j _ h4' u)
  obtain rfl : k = k' := by
    simpa [Guide.cutForm, h1, h1', h5, h5', hy.ne'] using h6 (1, 0)
  have h7 : k * (x j * deriv (profile μ d (N.delay j)) t) =
      k * (x' j * deriv (profile μ d (N.delay j)) t) := by
    have h7 := h6 (0, 1)
    simp only [Guide.cutForm, im_ofReal_mul, I_im, mul_one, h5, h5', one_smul, h1, h1', zero_re,
      mul_zero, zero_add] at h7
    exact mul_right_cancel₀ hy.ne' (add_left_cancel h7)
  exact mul_right_cancel₀ h0 (mul_left_cancel₀ hk h7)

end SeibergWitten.HeegaardPlug
