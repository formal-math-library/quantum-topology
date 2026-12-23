/-
Two holomorphic curves in a collar, from an edge into the strip.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.AlignedField
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuideLength
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StripDepth

/-!
# Holomorphic curves in a collar near an edge

We compare a holomorphic curve in a collar with the edge of a disc. Both satisfy the equation of
Cauchy and Riemann for the complex structure of the collar, so their imaginary parts satisfy an
equation of second order and determine the derivatives. Nothing is known of the real part of the
curve near the edge. Nevertheless the imaginary part of the difference is controlled by the one at
the edge and by the difference farther inside.

## Main result

* `SeibergWitten.HeegaardPlug.IsEdge.exists_integral_im_sq_le`: the estimate.
-/

open Complex Filter FloerAnalysis MeasureTheory Set Topology
open scoped ContDiff

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- Periodic functions on a strip are bounded and Lipschitz. -/
private theorem exists_norm_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {w δ : ℝ}
    {φ : ℂ → E} (hw : 0 < w) (hδ : 0 < δ) (hφ : ContDiffOn ℝ 1 φ {z | |z.im| < δ})
    (hper : Function.Periodic φ (w : ℂ)) : ∃ K, 0 ≤ K ∧ ∀ z z' : ℂ, |z.im| ≤ δ / 2 →
      |z'.im| ≤ δ / 2 → ‖φ z‖ ≤ K ∧ ‖φ z - φ z'‖ ≤ K * ‖z - z'‖ := by
  have hO : IsOpen {z : ℂ | |z.im| < δ} := isOpen_lt (by fun_prop) continuous_const
  have hper' : Function.Periodic (fderiv ℝ φ) (w : ℂ) := fun z => by
    rw [← fderiv_comp_add_right]
    congr 1
    exact funext hper
  have hc : IsCompact (Icc 0 w ×ℂ Icc (-(δ / 2)) (δ / 2)) := isCompact_Icc.reProdIm isCompact_Icc
  have hs : Icc 0 w ×ℂ Icc (-(δ / 2)) (δ / 2) ⊆ {z : ℂ | |z.im| < δ} := fun z hz =>
    (abs_le.2 hz.2).trans_lt (by linarith)
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuousOn (hφ.continuousOn.mono hs)
  obtain ⟨M', hM'⟩ := hc.exists_bound_of_continuousOn
    ((hφ.continuousOn_fderiv_of_isOpen hO le_rfl).mono hs)
  -- all points are equivalent to such in a compact set
  have h1 (z : ℂ) (hz : |z.im| ≤ δ / 2) : ‖φ z‖ ≤ M ∧ ‖fderiv ℝ φ z‖ ≤ M' := by
    obtain ⟨k, hk, -⟩ := existsUnique_sub_zsmul_mem_Ico hw z.re 0
    have h2 : z - k • (w : ℂ) ∈ Icc 0 w ×ℂ Icc (-(δ / 2)) (δ / 2) := by
      simp only [zsmul_eq_mul, zero_add] at hk
      exact ⟨by simpa using Ico_subset_Icc_self hk, by simpa using abs_le.1 hz⟩
    rw [← hper.sub_zsmul_eq k, ← hper'.sub_zsmul_eq k]
    exact ⟨hM _ h2, hM' _ h2⟩
  refine ⟨max M M', ?_, fun z z' hz hz' => ⟨(h1 z hz).1.trans (le_max_left _ _), ?_⟩⟩
  · exact (norm_nonneg _).trans ((h1 0 (by rw [zero_im, abs_zero]; positivity)).1.trans
      (le_max_left _ _))
  · have h2 : Convex ℝ {z : ℂ | |z.im| ≤ δ / 2} := by
      have h3 : {z : ℂ | |z.im| ≤ δ / 2} = imCLM ⁻¹' Icc (-(δ / 2)) (δ / 2) := by
        ext z
        simp [abs_le]
      rw [h3]
      exact (convex_Icc _ _).linear_preimage imCLM.toLinearMap
    exact h2.norm_image_sub_le_of_norm_fderiv_le (fun z hz => (hφ.contDiffAt (hO.mem_nhds
      (lt_of_le_of_lt (show |z.im| ≤ δ / 2 from hz) (by linarith)))).differentiableAt (by simp))
      (fun z hz => (h1 z hz).2.trans (le_max_right _ _)) hz' hz

/-- If the quarter turn takes `1` to `n`, then these numbers are the coefficients of the equations
for holomorphic curves. -/
private def coeffs (n : ℂ → ℂ) (z : ℂ) : ℝ × ℂ × ℝ :=
  ((n z).im⁻¹, ((n z).im⁻¹ : ℝ) * n z,
    fderiv ℝ (fun z => (n z).re * (n z).im⁻¹) z 1 - fderiv ℝ (fun z => (n z).im⁻¹) z (n z))

private theorem exists_norm_coeffs_le {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {w δ : ℝ}
    {P : ℂ → S} {ν : ℂ × ℝ → ℂ} (hν : IsSqueeze w δ P ν) (hw : 0 < w) (hδ : 0 < δ) :
    ∃ K, 0 ≤ K ∧ ∀ z z' : ℂ, |z.im| ≤ δ / 2 → |z'.im| ≤ δ / 2 →
      ‖coeffs (fun z => ν (z, 0)) z‖ ≤ K ∧
      ‖coeffs (fun z => ν (z, 0)) z - coeffs (fun z => ν (z, 0)) z'‖ ≤ K * ‖z - z'‖ := by
  have hO : IsOpen {z : ℂ | |z.im| < δ} := isOpen_lt (by fun_prop) continuous_const
  have hn : ContDiffOn ℝ ∞ (fun z : ℂ => ν (z, 0)) {z | |z.im| < δ} :=
    hν.contDiffOn.comp (by fun_prop) fun z hz => ⟨hz, mem_univ _⟩
  have ha : ContDiffOn ℝ ∞ (fun z : ℂ => (ν (z, 0)).im⁻¹) {z | |z.im| < δ} :=
    (imCLM.contDiff.comp_contDiffOn hn).inv fun z hz => (hν.im_pos z 0 hz).ne'
  have hb : ContDiffOn ℝ ∞ (fun z : ℂ => (ν (z, 0)).re * (ν (z, 0)).im⁻¹) {z | |z.im| < δ} :=
    (reCLM.contDiff.comp_contDiffOn hn).mul ha
  refine exists_norm_sub_le hw hδ (ha.prodMk (((ofRealCLM.contDiff.comp_contDiffOn ha).mul
    hn).prodMk (((hb.fderiv_of_isOpen hO (m := ∞) (by simp)).clm_apply contDiffOn_const).sub
      ((ha.fderiv_of_isOpen hO (m := ∞) (by simp)).clm_apply hn))) |>.of_le (by simp)) fun z => ?_
  simp only [coeffs]
  rw [← fderiv_comp_add_right, ← fderiv_comp_add_right]
  simp only [hν.add_period]

section Equation

variable {n : ℂ → ℂ} {F : ℝ × ℝ → ℂ} {σ : ℝ} {p : ℝ × ℝ}

/-- The derivatives of a holomorphic curve are determined by those of its imaginary part. -/
private theorem dirDeriv_eq (hσ : σ = 1 ∨ σ = -1) (hn : 0 < (n (F p)).im)
    (hF : dirDeriv (0, 1) F p = σ * quarterTurn (n (F p)) (dirDeriv (1, 0) F p)) :
    dirDeriv (1, 0) F p = σ * (coeffs n (F p)).1 * (dirDeriv (0, 1) F p).im +
      (coeffs n (F p)).2.1 * (dirDeriv (1, 0) F p).im ∧
    dirDeriv (0, 1) F p = (coeffs n (F p)).2.1 * (dirDeriv (0, 1) F p).im -
      σ * (coeffs n (F p)).1 * (dirDeriv (1, 0) F p).im := by
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have h1 := congrArg Complex.re hF
  have h2 := congrArg Complex.im hF
  simp only [coeffs]
  generalize dirDeriv (1, 0) F p = a at *
  generalize dirDeriv (0, 1) F p = b at *
  generalize n (F p) = ν at *
  have hν := hn.ne'
  simp only [quarterTurn_eq, re_ofReal_mul, im_ofReal_mul, sub_re, sub_im, smul_re, smul_im, add_re,
    add_im, one_re, one_im, smul_eq_mul, add_zero] at h1 h2
  field_simp at h1 h2
  rw [← ofReal_mul]
  constructor <;> apply Complex.ext <;>
    simp only [re_ofReal_mul, im_ofReal_mul, add_re, add_im, sub_re, sub_im, re_mul_ofReal,
      im_mul_ofReal, ofReal_re, ofReal_im, zero_mul, zero_add, sub_zero] <;> field_simp
  · linear_combination -σ * h2 - (a.re * ν.im - a.im * ν.re) * hσ2
  · linear_combination h1 - ν.re * h2

/-- The imaginary part of a holomorphic curve satisfies an equation of second order. -/
private theorem im_planeLaplacian_eq {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hp : p ∈ Ω)
    (hFs : ContDiffOn ℝ ∞ F Ω) (hσ : σ = 1 ∨ σ = -1) {T : Set ℂ} (hT : IsOpen T)
    (hn : ContDiffOn ℝ ∞ n T) (hn0 : ∀ z ∈ T, 0 < (n z).im) (hFT : MapsTo F Ω T)
    (hF : ∀ p ∈ Ω, dirDeriv (0, 1) F p = σ * quarterTurn (n (F p)) (dirDeriv (1, 0) F p)) :
    (planeLaplacian F p).im = (coeffs n (F p)).2.2 * imSlope F p := by
  set a : ℂ → ℝ := fun z => (n z).im⁻¹
  set b : ℂ → ℝ := fun z => (n z).re * (n z).im⁻¹
  have hΩp := hΩ.mem_nhds hp
  have hFp := hFs.contDiffAt hΩp
  have hnp : DifferentiableAt ℝ n (F p) :=
    (hn.contDiffAt (hT.mem_nhds (hFT hp))).differentiableAt (by simp)
  have ha : DifferentiableAt ℝ a (F p) :=
    (imCLM.differentiableAt.comp _ hnp).fun_inv (hn0 _ (hFT hp)).ne'
  have hb : DifferentiableAt ℝ b (F p) := (reCLM.differentiableAt.comp _ hnp).fun_mul ha
  have hv (v : ℝ × ℝ) : HasFDerivAt (dirDeriv v F) (fderiv ℝ (dirDeriv v F) p) p :=
    ((contDiffAt_dirDeriv (m := ∞) hFp (by simp)).differentiableAt (by simp)).hasFDerivAt
  have hre (v : ℝ × ℝ) := reCLM.hasFDerivAt.comp p (hv v)
  have him (v : ℝ × ℝ) := imCLM.hasFDerivAt.comp p (hv v)
  have haF := ha.hasFDerivAt.comp p (hFp.differentiableAt (by simp)).hasFDerivAt
  have hbF := hb.hasFDerivAt.comp p (hFp.differentiableAt (by simp)).hasFDerivAt
  -- the real parts are determined by the imaginary parts
  have h1 : (fun q => (dirDeriv (1, 0) F q).re) =ᶠ[𝓝 p] fun q =>
      σ * (a (F q) * (dirDeriv (0, 1) F q).im) + b (F q) * (dirDeriv (1, 0) F q).im := by
    filter_upwards [hΩp] with q hq
    have h1 := congrArg Complex.re (dirDeriv_eq hσ (hn0 _ (hFT hq)) (hF q hq)).1
    simp only [coeffs, ← ofReal_mul, re_ofReal_mul, add_re, re_mul_ofReal, ofReal_re] at h1
    simp only [a, b] at h1 ⊢
    linarith
  have h2 : (fun q => (dirDeriv (0, 1) F q).re) =ᶠ[𝓝 p] fun q =>
      b (F q) * (dirDeriv (0, 1) F q).im - σ * (a (F q) * (dirDeriv (1, 0) F q).im) := by
    filter_upwards [hΩp] with q hq
    have h1 := congrArg Complex.re (dirDeriv_eq hσ (hn0 _ (hFT hq)) (hF q hq)).2
    simp only [coeffs, ← ofReal_mul, re_ofReal_mul, sub_re, re_mul_ofReal, ofReal_re] at h1
    simp only [a, b] at h1 ⊢
    linarith
  have h3 := congrArg (fun L => L (0, 1)) ((hre (1, 0)).unique (((haF.fun_mul
    (him (0, 1))).const_mul σ |>.fun_add (hbF.fun_mul (him (1, 0)))).congr_of_eventuallyEq h1))
  have h4 := congrArg (fun L => L (1, 0)) ((hre (0, 1)).unique (((hbF.fun_mul
    (him (0, 1))).fun_sub ((haF.fun_mul (him (1, 0))).const_mul σ)).congr_of_eventuallyEq h2))
  have h5 : dirDeriv (0, 1) (dirDeriv (1, 0) F) p = dirDeriv (1, 0) (dirDeriv (0, 1) F) p :=
    dirDeriv_comm (hFp.of_le (WithTop.coe_le_coe.2 le_top))
  obtain ⟨h6, h7⟩ := dirDeriv_eq hσ (hn0 _ (hFT hp)) (hF p hp)
  have h8 : (coeffs n (F p)).1 ≠ 0 := inv_ne_zero (hn0 _ (hFT hp)).ne'
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hd (v : ℝ × ℝ) (f : ℝ × ℝ → ℂ) : fderiv ℝ f p v = dirDeriv v f p := rfl
  simp only [ContinuousLinearMap.comp_apply, hd, reCLM_apply, Function.comp_apply, imCLM_apply,
    smul_add, sub_apply, add_apply, smul_apply, smul_eq_mul] at h3 h4
  simp only [planeLaplacian, imSlope, add_im]
  change _ = (fderiv ℝ b (F p) 1 - fderiv ℝ a (F p) (n (F p))) * _
  change dirDeriv (1, 0) F p = σ * (a (F p) : ℝ) * _ + ((a (F p) : ℝ) * n (F p)) * _ at h6
  change dirDeriv (0, 1) F p = ((a (F p) : ℝ) * n (F p)) * _ - σ * (a (F p) : ℝ) * _ at h7
  change a (F p) ≠ 0 at h8
  rw [h5] at h3
  generalize fderiv ℝ b (F p) = db at *
  generalize fderiv ℝ a (F p) = da at *
  generalize a (F p) = a₀ at *
  generalize n (F p) = ν at *
  generalize dirDeriv (1, 0) F p = s at *
  generalize dirDeriv (0, 1) F p = t at *
  have h9 : t.im * db s - s.im * db t = σ * a₀ * (s.im ^ 2 + t.im ^ 2) * db 1 := by
    have h9 : t.im • s - s.im • t = (σ * a₀ * (s.im ^ 2 + t.im ^ 2)) • (1 : ℂ) := by
      simp only [real_smul]
      push_cast
      linear_combination (t.im : ℂ) * h6 - s.im * h7
    simpa only [map_sub, map_smul, smul_eq_mul] using congrArg db h9
  have h10 : t.im * da t + s.im * da s = a₀ * (s.im ^ 2 + t.im ^ 2) * da ν := by
    have h10 : t.im • t + s.im • s = (a₀ * (s.im ^ 2 + t.im ^ 2)) • ν := by
      simp only [real_smul]
      push_cast
      linear_combination (s.im : ℂ) * h6 + t.im * h7
    simpa only [map_add, map_smul, smul_eq_mul] using congrArg da h10
  refine mul_left_cancel₀ (mul_ne_zero hσ0 h8) ?_
  linear_combination h4 - h3 + h9 - σ * h10

end Equation

section Numbers

variable {K M d s t s' t' : ℝ}

/-- The first estimate, for numbers. -/
private theorem norm_sub_sq_le {a a' σ : ℝ} {c c' x y : ℂ} (hσ : σ = 1 ∨ σ = -1) (ha : |a| ≤ K)
    (hc : ‖c‖ ≤ K) (haa : |a - a'| ≤ K * d) (hcc : ‖c - c'‖ ≤ K * d) (hs' : |s'| ≤ M)
    (ht' : |t'| ≤ M) (hx : x = c * t - σ * a * s) (hy : y = c' * t' - σ * a' * s') :
    ‖x - y‖ ^ 2 ≤ 3 * K ^ 2 * (1 + 4 * M ^ 2) * ((s - s') ^ 2 + (t - t') ^ 2 + d ^ 2) := by
  have hσ1 : ‖(σ : ℂ)‖ = 1 := by rcases hσ with rfl | rfl <;> simp
  have hd : 0 ≤ K * d := (abs_nonneg _).trans haa
  have h1 : x - y = c * (t - t' : ℝ) - σ * (a : ℝ) * (s - s' : ℝ) + (c - c') * t' -
      σ * (a - a' : ℝ) * s' := by
    rw [hx, hy]
    push_cast
    ring
  have h2 : ‖x - y‖ ≤ K * |t - t'| + K * |s - s'| + K * d * M + K * d * M := by
    rw [h1]
    refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
      ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) ?_)) ?_)
    all_goals simp only [norm_mul, hσ1, one_mul, norm_real, Real.norm_eq_abs]
    all_goals gcongr
  have h3 : (K * |t - t'| + K * |s - s'| + K * d * M + K * d * M) ^ 2 ≤
      3 * (K ^ 2 * (t - t') ^ 2 + K ^ 2 * (s - s') ^ 2 + K ^ 2 * (4 * M ^ 2) * d ^ 2) := by
    rw [← sq_abs (t - t'), ← sq_abs (s - s')]
    linarith [sq_nonneg (K * |t - t'| - K * |s - s'|), sq_nonneg (K * |t - t'| - 2 * (K * d * M)),
      sq_nonneg (K * |s - s'| - 2 * (K * d * M))]
  have h4 : 0 ≤ K ^ 2 * (4 * M ^ 2) * ((s - s') ^ 2 + (t - t') ^ 2) := by positivity
  have h5 : 0 ≤ K ^ 2 * d ^ 2 := by positivity
  linarith [pow_le_pow_left₀ (norm_nonneg _) h2 2]

/-- The second estimate, for numbers. -/
private theorem neg_le_mul_sub {q q' v x y : ℝ} (hK : 0 ≤ K) (hM : 0 ≤ M) (hq : |q| ≤ K)
    (hqq : |q - q'| ≤ K * d) (hs' : |s'| ≤ M) (ht' : |t'| ≤ M) (hv : 4 * K * |v| ≤ 1)
    (hvd : |v| ≤ d) (hx : x = q * (s ^ 2 + t ^ 2)) (hy : y = q' * (s' ^ 2 + t' ^ 2)) :
    -(((s - s') ^ 2 + (t - t') ^ 2) / 2 + (8 * K ^ 2 * M ^ 2 + 2 * K * M ^ 2) * d ^ 2) ≤
      v * (x - y) := by
  have h1 : v * (x - y) = v * (q * ((s - s') ^ 2 + (t - t') ^ 2)) +
      v * (q * (2 * (s' * (s - s')))) + v * (q * (2 * (t' * (t - t')))) +
      v * ((q - q') * (s' ^ 2 + t' ^ 2)) := by
    rw [hx, hy]
    ring
  have hvq : |v * q| ≤ K * |v| := by
    rw [abs_mul, mul_comm]
    gcongr
  have h2 : |v * (q * ((s - s') ^ 2 + (t - t') ^ 2))| ≤ 1 / 4 * ((s - s') ^ 2 + (t - t') ^ 2) := by
    rw [← mul_assoc, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (s - s') ^ 2 + (t - t') ^ 2)]
    gcongr
    linarith
  have h3 {a b : ℝ} (ha : |a| ≤ M) :
      |v * (q * (2 * (a * b)))| ≤ 1 / 4 * b ^ 2 + 4 * K ^ 2 * M ^ 2 * d ^ 2 := by
    have h4 : |v * (q * (2 * (a * b)))| ≤ K * |v| * (2 * (M * |b|)) := by
      rw [← mul_assoc, abs_mul, abs_mul 2, abs_mul a, abs_two]
      gcongr
    have h5 : K * |v| * (2 * (M * |b|)) ≤ K * d * (2 * (M * |b|)) := by gcongr
    rw [← sq_abs b]
    linarith [sq_nonneg (|b| / 2 - 2 * (K * M * d))]
  have h4 : |v * ((q - q') * (s' ^ 2 + t' ^ 2))| ≤ 2 * K * M ^ 2 * d ^ 2 := by
    have h5 : s' ^ 2 + t' ^ 2 ≤ 2 * M ^ 2 := by
      rw [← sq_abs s', ← sq_abs t', two_mul]
      gcongr
    have h6 : 0 ≤ d := (abs_nonneg v).trans hvd
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ s' ^ 2 + t' ^ 2)]
    calc |v| * (|q - q'| * (s' ^ 2 + t' ^ 2)) ≤ d * (K * d * (2 * M ^ 2)) := by gcongr
      _ = 2 * K * M ^ 2 * d ^ 2 := by ring
  rw [h1]
  linarith [h3 (b := s - s') hs', h3 (b := t - t') ht',
    neg_abs_le (v * (q * ((s - s') ^ 2 + (t - t') ^ 2))),
    neg_abs_le (v * (q * (2 * (s' * (s - s'))))), neg_abs_le (v * (q * (2 * (t' * (t - t'))))),
    neg_abs_le (v * ((q - q') * (s' ^ 2 + t' ^ 2)))]

end Numbers

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- **From the edge into the strip**: two holomorphic curves in a collar are compared. At the small
distance `r` from the edge the imaginary part of their difference is controlled by that at the edge
and by a small part of the whole difference. -/
theorem IsEdge.exists_integral_im_sq_le {w δ κ ℓ σ : ℝ} {C : ℕ → ℝ} {P : ℂ → S} {ν : ℂ × ℝ → ℂ}
    {f : ℝ × ℝ → ℂ} (hw : 0 < w) (hδ : 0 < δ) (hℓ : 0 < ℓ) (hκ : 0 < κ) (hσ : σ = 1 ∨ σ = -1)
    (hν : IsSqueeze w δ P ν) (hf : IsEdge σ κ ℓ C ν f) :
    ∃ ε ∈ Ioo 0 (min δ ℓ), ∀ R ∈ Ioc 0 ε, ∃ K : ℝ, ∀ (μ' μ r γ : ℝ) (Y : ℝ × ℝ → ℂ),
      0 ≤ μ' → μ' < μ → μ ≤ r → r ≤ R / 8 → γ ∈ Ioc 0 1 →
      ContDiffOn ℝ ∞ Y (univ ×ˢ Ioo μ' R) → (∃ B, ∀ s, ∀ t ∈ Ioo μ' R, ‖Y (s, t)‖ ≤ B) →
      (∀ s, ∀ t ∈ Ioo μ' R, |(Y (s, t)).im| ≤ ε ∧ fderiv ℝ Y (s, t) (0, 1) =
        σ * quarterTurn (ν (Y (s, t), 0)) (fderiv ℝ Y (s, t) (1, 0))) →
      let D (s t : ℝ) : ℝ := (‖Y (s, t) - f (s, t)‖ / Real.cosh (γ * s)) ^ 2
      let E (t : ℝ) : ℝ := ∫ s, ((Y (s, t) - f (s, t)).im / Real.cosh (γ * s)) ^ 2
      E r ≤ K * (r * (∫ s, ∫ t in r..R, D s t) + E μ) ∧
        ∫ s, ∫ t in μ..R, D s t ≤ K * ((∫ s, ∫ t in r..R, D s t) + E μ) := by
  obtain ⟨K, hK, hKz⟩ := exists_norm_coeffs_le hν hw hδ
  set M := C 1
  have hfM (p : ℝ × ℝ) (hp : p.2 ∈ Ioo (-ℓ) ℓ) : ‖fderiv ℝ f p‖ ≤ M := by
    have h1 := hf.norm_iteratedFDeriv_le 0 p.1 p.2 hp
    have h2 : Real.exp (-κ * |p.1|) ≤ 1 :=
      Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (by linarith) (abs_nonneg _))
    rw [zero_add, norm_iteratedFDeriv_one] at h1
    exact h1.trans (mul_le_of_le_one_right
      (nonneg_of_mul_nonneg_left ((norm_nonneg _).trans h1) (Real.exp_pos _)) h2)
  have hM : 0 ≤ M := (norm_nonneg _).trans (hfM (0, 0) ⟨neg_lt_zero.2 hℓ, hℓ⟩)
  obtain ⟨ε₀, hε₀, hstrip⟩ := exists_forall_le_of_isNearlyHarmonicAt
    (C := 3 * K ^ 2 * (1 + 4 * M ^ 2) + (8 * K ^ 2 * M ^ 2 + 2 * K * M ^ 2)) (by positivity)
  obtain ⟨m, hm⟩ : ∃ m, m = min (min ε₀ ℓ) (min δ (1 / (K + 1))) := ⟨_, rfl⟩
  have hm0 : 0 < m := by
    rw [hm]
    exact lt_min (lt_min hε₀ hℓ) (lt_min hδ (by positivity))
  have hm1 : m ≤ ε₀ ∧ m ≤ ℓ ∧ m ≤ δ ∧ m ≤ 1 / (K + 1) := by simp [hm]
  have hε : (1 + M) * (m / (4 * (1 + M))) = m / 4 := by field_simp
  set ε := m / (4 * (1 + M))
  have hε0 : 0 < ε := by positivity
  have hMε0 : 0 ≤ M * ε := by positivity
  refine ⟨ε, ⟨hε0, lt_min (by linarith) (by linarith)⟩, fun R hR => ?_⟩
  obtain ⟨K₁, hK₁⟩ := hstrip R ⟨hR.1, by linarith [hR.2]⟩
  refine ⟨K₁, ?_⟩
  intro μ' μ r γ Y hμ' hμ hr hrR hγ hY ⟨B, hB⟩ hYF
  have hRℓ : R < ℓ := by linarith [hR.2]
  have hΩ : IsOpen (univ ×ˢ Ioo μ' R : Set (ℝ × ℝ)) := isOpen_univ.prod isOpen_Ioo
  have hO : IsOpen (univ ×ˢ Ioo (-ℓ) ℓ : Set (ℝ × ℝ)) := isOpen_univ.prod isOpen_Ioo
  have hΩf : (univ ×ˢ Ioo μ' R : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ioo (-ℓ) ℓ :=
    prod_mono_right (Ioo_subset_Ioo (by linarith) hRℓ.le)
  have hfs := hf.contDiffOn.mono hΩf
  -- both curves are near the edge
  have hYε (p : ℝ × ℝ) (hp : p ∈ univ ×ˢ Ioo μ' R) : |(Y p).im| ≤ ε := (hYF p.1 p.2 hp.2).1
  have hfε (p : ℝ × ℝ) (hp : p ∈ univ ×ˢ Ioo μ' R) : |(f p).im| ≤ M * ε := by
    have h1 := (convex_univ.prod (convex_Ioo (-ℓ) ℓ)).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (f := f) (C := M)
      (fun q hq => (hf.contDiffOn.contDiffAt (hO.mem_nhds hq)).differentiableAt (by simp))
      (fun q hq => hfM q hq.2) (x := (p.1, 0)) (y := p) ⟨mem_univ _, neg_lt_zero.2 hℓ, hℓ⟩ (hΩf hp)
    have h2 : ‖p - (p.1, 0)‖ ≤ ε := by
      have h2 : p - (p.1, 0) = (0, p.2) := by ext <;> simp
      rw [h2, Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _),
        Real.norm_of_nonneg (hμ'.trans hp.2.1.le)]
      exact hp.2.2.le.trans hR.2
    rw [show (f p).im = (f p - f (p.1, 0)).im by rw [sub_im, hf.im_eq_zero, sub_zero]]
    exact (abs_im_le_norm _).trans (h1.trans (by gcongr))
  refine hK₁ μ' μ r γ (fun p => Y p - f p) (hμ'.trans hμ.le) hμ hr hrR hγ (hY.sub hfs)
    ⟨B + C 0, fun p hp => (norm_sub_le _ _).trans (add_le_add (hB p.1 p.2 hp.2)
      (hf.norm_le p.1 p.2 (hΩf hp).2))⟩ fun p hp => ?_
  -- the equations
  have hT : IsOpen {z : ℂ | |z.im| < δ} := isOpen_lt (by fun_prop) continuous_const
  have hn : ContDiffOn ℝ ∞ (fun z : ℂ => ν (z, 0)) {z | |z.im| < δ} :=
    hν.contDiffOn.comp (by fun_prop) fun z hz => ⟨hz, mem_univ _⟩
  have hn0 (z : ℂ) (hz : z ∈ {z : ℂ | |z.im| < δ}) : 0 < (ν (z, 0)).im := hν.im_pos z 0 hz
  have hYT : MapsTo Y (univ ×ˢ Ioo μ' R) {z | |z.im| < δ} := fun q hq =>
    (hYε q hq).trans_lt (by linarith)
  have hfT : MapsTo f (univ ×ˢ Ioo μ' R) {z | |z.im| < δ} := fun q hq =>
    (hfε q hq).trans_lt (by linarith)
  have hfF (q : ℝ × ℝ) (hq : q ∈ univ ×ˢ Ioo μ' R) :=
    hf.fderiv_apply q.1 q.2 ⟨hμ'.trans hq.2.1.le, hq.2.2.trans hRℓ⟩
  have h1 := (dirDeriv_eq (n := fun z => ν (z, 0)) hσ (hn0 _ (hYT hp)) (hYF p.1 p.2 hp.2).2).2
  have h2 := (dirDeriv_eq (n := fun z => ν (z, 0)) hσ (hn0 _ (hfT hp)) (hfF p hp)).2
  have h3 := im_planeLaplacian_eq hΩ hp hY hσ hT hn hn0 hYT fun q hq => (hYF q.1 q.2 hq.2).2
  have h4 := im_planeLaplacian_eq hΩ hp hfs hσ hT hn hn0 hfT hfF
  obtain ⟨h5, h6⟩ := hKz (Y p) (f p) ((hYε p hp).trans (by linarith))
    ((hfε p hp).trans (by linarith))
  -- the derivatives of the difference
  have hYp := hY.contDiffAt (hΩ.mem_nhds hp)
  have hfp := hfs.contDiffAt (hΩ.mem_nhds hp)
  have h7 (v : ℝ × ℝ) : dirDeriv v (fun p => Y p - f p) p = dirDeriv v Y p - dirDeriv v f p := by
    simp only [dirDeriv]
    rw [fderiv_fun_sub (hYp.differentiableAt (by simp)) (hfp.differentiableAt (by simp)), sub_apply]
  have h8 : planeLaplacian (fun p => Y p - f p) p = planeLaplacian Y p - planeLaplacian f p := by
    have h8 : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top
    simp only [sub_eq_add_neg]
    rw [planeLaplacian_add (hYp.of_le h8) (hfp.of_le h8).neg, planeLaplacian_neg]
  have h9 (v : ℝ × ℝ) (hv : ‖v‖ ≤ 1) : |(dirDeriv v f p).im| ≤ M :=
    (abs_im_le_norm _).trans ((ContinuousLinearMap.le_opNorm _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hv).trans (hfM p (hΩf hp).2)))
  have h10 : 4 * K * |(Y p - f p).im| ≤ 1 := by
    have h10 : |(Y p - f p).im| ≤ m / 4 := by
      rw [sub_im]
      exact (abs_sub _ _).trans ((add_le_add (hYε p hp) (hfε p hp)).trans (by linarith))
    have h11 := hm1.2.2.2
    rw [le_div_iff₀ (by positivity)] at h11
    have h12 : 4 * K * |(Y p - f p).im| ≤ 4 * K * (m / 4) := by gcongr
    linarith
  constructor
  · refine (h7 (0, 1) ▸ norm_sub_sq_le hσ ((norm_fst_le _).trans h5)
      ((norm_fst_le _).trans ((norm_snd_le _).trans h5)) ((norm_fst_le _).trans h6)
      ((norm_fst_le _).trans ((norm_snd_le _).trans h6)) (h9 (1, 0) (by simp))
      (h9 (0, 1) (by simp)) h1 h2).trans ?_
    simp only [imSlope, h7, sub_im]
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  · rw [h8, sub_im (planeLaplacian Y p)]
    refine le_trans (neg_le_neg ?_) (neg_le_mul_sub hK hM
      ((norm_snd_le _).trans ((norm_snd_le _).trans h5))
      ((norm_snd_le _).trans ((norm_snd_le _).trans h6)) (h9 (1, 0) (by simp))
      (h9 (0, 1) (by simp)) h10 (abs_im_le_norm _) h3 h4)
    simp only [imSlope, h7, sub_im]
    have h11 : 0 ≤ 3 * K ^ 2 * (1 + 4 * M ^ 2) * ‖Y p - f p‖ ^ 2 := by positivity
    linarith

end SeibergWitten.HeegaardPlug
