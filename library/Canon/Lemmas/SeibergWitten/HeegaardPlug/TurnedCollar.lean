/-
Smaller collars of a curve of the Heegaard surface.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.AlignedField

/-!
# Smaller collars

The coordinates of a collar can be used on a smaller collar, and its lines end near the zero.

## Main results

* `SeibergWitten.HeegaardPlug.PlugField.HasCollar.mono`: a smaller collar.
* `SeibergWitten.HeegaardPlug.exists_forall_flatPoint_mem`: small collars lead to points near the
  zero.
-/

open Complex Filter Manifold Set Topology
open scoped ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ} {F : PlugField o ι a b c thin T L}
  {C : Set S} {σ w δ R₀ : ℝ} {f : OpenPartialHomeomorph (ℂ × ℝ) M} {P : ℂ → S}

/-- A smaller collar. -/
theorem IsCollar.mono (h : IsCollar C w δ P) {δ' : ℝ} (hδ : δ' ≤ δ) : IsCollar C w δ' P where
  contMDiffOn := h.contMDiffOn.mono fun _ hz => lt_of_lt_of_le hz hδ
  injective_mfderiv z hz := h.injective_mfderiv z (hz.trans_le hδ)
  eq_iff z z' hz hz' := h.eq_iff z z' (hz.trans_le hδ) (hz'.trans_le hδ)
  mem_iff z hz := h.mem_iff z (hz.trans_le hδ)
  subset := h.subset

/-- A smaller collar of a zero. -/
theorem PlugField.HasCollar.mono (h : F.HasCollar σ w δ R₀ f C P) {δ' R₁ : ℝ} (hδ : δ' ≤ δ)
    (hR : R₁ ≤ R₀) : F.HasCollar σ w δ' R₁ f C P where
  isCollar := h.isCollar.mono hδ
  exists_page_eq z R hR0 hR₁ hz := h.exists_page_eq z R hR0 (hR₁.trans hR)
    (hz.trans_le (mul_le_mul_of_nonneg_right hδ (sq_nonneg R)))
  extDeriv_apply z t hz := h.extDeriv_apply z t (hz.trans_le hδ)

/-- A squeezed region near a smaller collar. -/
theorem IsSqueeze.mono {ν : ℂ × ℝ → ℂ} (h : IsSqueeze w δ P ν) {δ' : ℝ} (hδ : δ' ≤ δ) :
    IsSqueeze w δ' P ν where
  contDiffOn := h.contDiffOn.mono (prod_mono_left fun _ hz => lt_of_lt_of_le hz hδ)
  add_period := h.add_period
  im_pos z t hz := h.im_pos z t (hz.trans_le hδ)
  mfderiv_apply z t hz := h.mfderiv_apply z t (hz.trans_le hδ)
  exists_eq_exp := by
    obtain ⟨k, hk, h1⟩ := h.exists_eq_exp
    exact ⟨k, hk, fun z t hz => h1 z t (hz.trans_le hδ)⟩
  integral_eq := h.integral_eq

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- Small collars lead to points near the zero. -/
theorem exists_forall_flatPoint_mem (h0 : (0 : ℂ × ℝ) ∈ f.source) (hσ : σ = 1 ∨ σ = -1)
    (hw : 0 < w) {ρ : ℝ} (hρ : 0 < ρ) {W : Set M} (hW : W ∈ 𝓝 (f 0)) :
    ∃ r > 0, ∀ z : ℂ, ∀ R ∈ Ioc 0 r, |z.im| < r * R ^ 2 → f (flatPoint σ ρ w R z) ∈ W := by
  obtain ⟨r, hr, h1⟩ := Metric.mem_nhds_iff.1 ((f.continuousAt h0).preimage_mem_nhds hW)
  refine ⟨min (r / 2) (r * (π * ρ ^ 2) / w), by positivity, fun z R hR hz => h1 ?_⟩
  have h2 : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have h3 : (2 * π * z.re / w * I : ℂ) = (2 * π * z.re / w : ℝ) * I := by
    push_cast
    ring
  rw [mem_ball_zero_iff, flatPoint, Prod.norm_def, max_lt_iff]
  constructor
  · rw [h3, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg hR.1.le]
    linarith [hR.2.trans (min_le_left _ _)]
  · have h4 := hz.trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg R))
    have h5 : 0 < R := hR.1
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul, h2, one_mul, abs_of_pos hw,
      abs_of_pos (by positivity : 0 < π * ρ ^ 2 * R ^ 2), div_lt_iff₀ (by positivity)]
    rw [div_mul_eq_mul_div, lt_div_iff₀ hw] at h4
    linarith

/-- Near a point whose line runs through the handles the height of the pages is zero. -/
theorem PlugField.eventually_height_eq_zero (hT : 0 < T) {p : S} {t : ℝ}
    (hp : (p, t) ∈ F.page.source) (hF : F.handles ∈ 𝓝 (F.page (p, t))) :
    ∀ᶠ q in 𝓝 p, F.height q = 0 := by
  have h1 : Tendsto (fun q : S => (q, t)) (𝓝 p) (𝓝 (p, t)) :=
    (by fun_prop : Continuous fun q : S => (q, t)).tendsto p
  filter_upwards [h1.eventually (F.page.open_source.mem_nhds hp),
    h1.eventually ((F.page.continuousAt hp).eventually hF)] with q hq hqF
  obtain ⟨t', -, h2⟩ := F.winding_handles _ hqF
  have h3 := congrArg norm ((F.winding_page _ hq).symm.trans h2)
  have h4 (h s : ℝ) : (2 * π / T * (h + s * I) : ℂ).re = 2 * π / T * h := by
    have h5 : (2 * π / T * (h + s * I) : ℂ) =
        ((2 * π / T * h : ℝ) : ℂ) + (2 * π / T * s : ℝ) * I := by
      push_cast
      ring
    simp [h5]
  have h5 := h4 0 t'
  rw [ofReal_zero, zero_add, mul_zero] at h5
  rw [norm_exp, norm_exp, h4, h5, Real.exp_zero, Real.exp_eq_one_iff] at h3
  exact (mul_eq_zero.1 h3).resolve_left (by positivity)

end SeibergWitten.HeegaardPlug
