/-
Smooth upper barriers of the distance from a point.
-/
import Canon.Lemmas.Riemannian.Geodesic.IndexForm

/-!
# Upper barriers of the distance

* `Riemannian.exists_rampVariation`: the variations by a parallel frame times `min(s/r, 1)`.
* `Riemannian.exists_upperBarrier_edist`: if a unit geodesic of length `L ≥ r` joins `γ 0` to
  `γ L`, near `γ L` the distance from `γ 0` has a smooth upper barrier of value `L`, with
  differential of length one and Laplacian at most
  `(n - 1)/r - ∫₀ʳ (s/r)² Ric(γ', γ') - ∫ᵣᴸ Ric(γ', γ')` up to any `η > 0`.
-/

open Bundle Set Filter MeasureTheory Module
open scoped Manifold ContDiff Topology ENNReal

set_option maxSynthPendingDepth 3

namespace Riemannian

open AdmitsCompleteMetricWithCurvatureIn (chartMetric)
open Coord (Space vec ginv pd hess lap gradInner gamma)

variable {n : ℕ}

section Quadratic

variable {g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {U : Set (Space n)} {y : Space n}
  (c : ℝ) (ℓ : Space n →L[ℝ] ℝ) (Φ : Space n →L[ℝ] Space n →L[ℝ] ℝ)

/-- The derivative of a quadratic polynomial. -/
theorem hasFDerivAt_quadratic (y z : Space n) :
    HasFDerivAt (fun z => c + ℓ (z - y) + Φ (z - y) (z - y))
      (ℓ + (Φ (z - y) + Φ.flip (z - y))) z := by
  have hw := (hasFDerivAt_id (𝕜 := ℝ) z).sub_const y
  refine (((ℓ.hasFDerivAt.comp z hw).const_add c).add
    ((Φ.hasFDerivAt.comp z hw).clm_apply hw)).congr_fderiv (ContinuousLinearMap.ext fun u => ?_)
  simp

/-- The first and second partial derivatives of a quadratic polynomial at its centre. -/
theorem pd_quadratic (y : Space n) (i j : Fin n) :
    pd i (fun z => c + ℓ (z - y) + Φ (z - y) (z - y)) y = ℓ (vec i) ∧
      pd i (pd j fun z => c + ℓ (z - y) + Φ (z - y) (z - y)) y =
        Φ (vec i) (vec j) + Φ (vec j) (vec i) := by
  refine ⟨by rw [pd, (hasFDerivAt_quadratic c ℓ Φ y y).fderiv]; simp, ?_⟩
  have h : (pd j fun z => c + ℓ (z - y) + Φ (z - y) (z - y)) =
      fun z => ℓ (vec j) + (Φ.flip (vec j) (z - y) + Φ (vec j) (z - y)) := by
    funext z
    rw [pd, (hasFDerivAt_quadratic c ℓ Φ y z).fderiv]
    simp
  rw [h, pd]
  have hw := (hasFDerivAt_id (𝕜 := ℝ) y).sub_const y
  have hd : HasFDerivAt (fun z => ℓ (vec j) + (Φ.flip (vec j) (z - y) + Φ (vec j) (z - y)))
      (Φ.flip (vec j) + Φ (vec j)) y := by
    simpa [Function.comp_def] using ((((Φ.flip (vec j)).hasFDerivAt.comp y hw).add
      ((Φ (vec j)).hasFDerivAt.comp y hw)).const_add (ℓ (vec j)))
  rw [hd.fderiv]
  simp

/-- The differential of a quadratic polynomial with linear part `g(·, T)` has the length of `T`
at the centre. -/
theorem gradInner_quadratic (hg : IsMetricOn g U) (hy : y ∈ U) {T : Space n}
    (hℓ : ℓ = (g y).flip T) :
    gradInner g (fun z => c + ℓ (z - y) + Φ (z - y) (z - y))
      (fun z => c + ℓ (z - y) + Φ (z - y) (z - y)) y = g y T T := by
  rw [Coord.apply_eq_sum_ginv hg hy T T]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [(pd_quadratic c ℓ Φ y i i).1, (pd_quadratic c ℓ Φ y j j).1, hℓ, hg.symm y T, hg.symm y T]
  rfl

/-- The Laplacian at the centre of a quadratic polynomial. -/
theorem lap_quadratic (hg : IsMetricOn g U) (hy : y ∈ U) {w : Fin n → Space n}
    (hw : ∀ i j, g y (w i) (w j) = if i = j then 1 else 0) :
    lap g (fun z => c + ℓ (z - y) + Φ (z - y) (z - y)) y =
      ∑ a, (2 * Φ (w a) (w a) - ℓ (christoffelCLM g y (w a) (w a))) := by
  set Ψ := Φ + Φ.flip - (ContinuousLinearMap.compL ℝ (Space n) (Space n) ℝ ℓ).comp
    (christoffelCLM g y) with hΨ
  have hhess : ∀ i j, hess g (fun z => c + ℓ (z - y) + Φ (z - y) (z - y)) i j y =
      Ψ (vec i) (vec j) := fun i j => by
    have e : ∑ k, gamma g k i j y * ℓ (vec k) = ℓ (christoffelCLM g y (vec i) (vec j)) := by
      conv_rhs => rw [← Coord.sum_smul_vec (christoffelCLM g y (vec i) (vec j))]
      simp [gamma, ← christoffelCLM_apply]
    simp only [hess, Coord.cov1, (pd_quadratic c ℓ Φ y i j).2]
    rw [Finset.sum_congr rfl fun k _ => by rw [(pd_quadratic c ℓ Φ y k k).1], e]
    simp [hΨ]
  simp only [lap, hhess]
  rw [hg.sum_ginv_mul_eq_trace hy hw Ψ]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [hΨ, sub_apply, add_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply]
  ring

/-- Replacing a vector `w` by `V = w + ½ C(w, w)` changes a quadratic polynomial, the square of
a linear image and the defect `C(w, w) - C(V, V)` by at most `o(‖w‖²)`. -/
theorem exists_eventually_quadratic_le (C : Space n →L[ℝ] Space n →L[ℝ] Space n)
    (B : Space n →L[ℝ] Space n →L[ℝ] ℝ) (R : Space n →L[ℝ] Space n) {D ε : ℝ} (hD : 0 ≤ D)
    (hε : 0 < ε) :
    ∃ δ > 0, ∀ᶠ w in 𝓝 (0 : Space n),
      ℓ (w + (1 / 2 : ℝ) • C w w) +
          B (w + (1 / 2 : ℝ) • C w w) (w + (1 / 2 : ℝ) • C w w) / 2 +
          δ * ‖R (w + (1 / 2 : ℝ) • C w w)‖ ^ 2 +
          D * ‖(1 / 2 : ℝ) • (C w w -
            C (w + (1 / 2 : ℝ) • C w w) (w + (1 / 2 : ℝ) • C w w))‖ ≤
        ℓ w + (1 / 2) * ℓ (C w w) + (1 / 2) * B w w + ε * ‖w‖ ^ 2 := by
  set c := ‖C‖ + 1 with hc
  have hc0 : 0 < c := by positivity
  set K := 2 * D * ‖C‖ * c + 2 * ‖B‖ * c + 1 with hK
  have hK0 : 0 < K := by positivity
  refine ⟨ε / (8 * (‖R‖ ^ 2 + 1)), by positivity, ?_⟩
  filter_upwards [tendsto_norm_zero.eventually_le_const
    (show 0 < min (1 / c) (ε / (2 * K)) by positivity)] with w hw
  rw [le_min_iff, le_div_iff₀ hc0, le_div_iff₀ (by positivity)] at hw
  set V := w + (1 / 2 : ℝ) • C w w with hV
  set v := ‖w‖ with hv
  have hv0 : 0 ≤ v := norm_nonneg _
  have hVw : ‖V - w‖ ≤ c * v ^ 2 := by
    rw [hV, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have := C.le_opNorm₂ w w
    nlinarith [norm_nonneg (C w w), norm_nonneg C]
  have hVn : ‖V‖ ≤ 2 * v := by
    have h1 := norm_le_norm_add_norm_sub' V w
    nlinarith [norm_sub_rev V w, hw.1]
  have hbil : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      (A : Space n →L[ℝ] Space n →L[ℝ] F), ‖A V V - A w w‖ ≤ 3 * ‖A‖ * c * v ^ 3 := fun A => by
    have e : A V V - A w w = A (V - w) V + A w (V - w) := by simp [map_sub, sub_apply]
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖A (V - w) V‖ ≤ ‖A‖ * (c * v ^ 2) * (2 * v) :=
      (A.le_opNorm₂ _ _).trans (by gcongr)
    have h2 : ‖A w (V - w)‖ ≤ ‖A‖ * v * (c * v ^ 2) := (A.le_opNorm₂ _ _).trans (by gcongr)
    linarith
  have hl : ℓ V = ℓ w + (1 / 2) * ℓ (C w w) := by simp [hV]
  have hR : ε / (8 * (‖R‖ ^ 2 + 1)) * ‖R V‖ ^ 2 ≤ ε / 2 * v ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _)
      ((R.le_opNorm V).trans (mul_le_mul_of_nonneg_left hVn (norm_nonneg _))) 2
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h1 hε.le, mul_nonneg hε.le (sq_nonneg v)]
  have hd : D * ‖(1 / 2 : ℝ) • (C w w - C V V)‖ ≤ D * (1 / 2 * (3 * ‖C‖ * c * v ^ 3)) := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), norm_sub_rev]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hbil C) (by norm_num)) hD
  have hB := (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le (hbil B))
  have hsum : D * (1 / 2 * (3 * ‖C‖ * c * v ^ 3)) + 3 * ‖B‖ * c * v ^ 3 / 2 ≤ K * v ^ 3 := by
    rw [hK]
    nlinarith [mul_nonneg (mul_nonneg hD (norm_nonneg C)) (mul_nonneg hc0.le (pow_nonneg hv0 3)),
      mul_nonneg (norm_nonneg B) (mul_nonneg hc0.le (pow_nonneg hv0 3)), pow_nonneg hv0 3]
  have hcube : K * v ^ 3 ≤ ε / 2 * v ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hw.2 (sq_nonneg v)]
  linarith

end Quadratic

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Space n) M] [IsManifold (𝓡 n) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n) (fun x : M => TangentSpace (𝓡 n) x)}
  {γ : ℝ → M} {L r : ℝ} {e : OpenPartialHomeomorph M (Space n)}

/-- The integral of a form, applied to two vectors. -/
theorem intervalIntegral_smul_form_apply {K : ℝ → Space n →L[ℝ] Space n →L[ℝ] ℝ} {a b : ℝ}
    (hK : IntervalIntegrable K volume a b) {φ : ℝ → ℝ} (hφ : Continuous φ) (x y : Space n) :
    (∫ s in a..b, φ s • K s) x y = ∫ s in a..b, φ s * K s x y := by
  have hi : IntervalIntegrable (fun s => φ s • K s) volume a b :=
    hK.continuousOn_smul hφ.continuousOn
  set E₁ := ContinuousLinearMap.apply ℝ (Space n →L[ℝ] ℝ) x
  have hi' : IntervalIntegrable (fun s => (φ s • K s) x) volume a b :=
    ⟨E₁.integrable_comp hi.1, E₁.integrable_comp hi.2⟩
  rw [ContinuousLinearMap.intervalIntegral_apply hi x,
    ContinuousLinearMap.intervalIntegral_apply hi' y]
  simp

/-- **The ramp variation.** Along a unit geodesic on `[0, L]` the variations by the multiples of
a parallel frame by the ramp `min(s/r, 1)` move the end to `exp(S x)` and give it a distance from
the start of at most `L`, plus the first variation, plus half the form `I`. -/
theorem exists_rampVariation (hr : 0 < r) (hrL : r ≤ L)
    (hγ : ∀ s ∈ Icc 0 L, IsUnitGeodesicAt g γ s) (he : e ∈ atlas (Space n) M)
    (heL : γ L ∈ e.source) :
    letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
    ∃ (S : Space n →L[ℝ] Space n) (I : Space n →L[ℝ] Space n →L[ℝ] ℝ)
      (B : Basis (Fin n) ℝ (Space n)),
      Function.Injective S ∧
      (∀ i j, chartMetric g.inner e (e (γ L)) (S (B i)) (S (B j)) = if i = j then 1 else 0) ∧
      (∑ i, I (B i) (B i)) = (n - 1) / r -
        ((∫ s in (0)..r, (s / r) ^ 2 * ricciAlong g γ s) + ∫ s in r..L, ricciAlong g γ s) ∧
      ∀ δ : ℝ, 0 < δ → ∀ᶠ x in 𝓝 (0 : Space n),
        Manifold.riemannianEDist (𝓡 n) (γ 0)
          (e.symm (variationPoint (chartMetric g.inner e) (e (γ L)) (S x))) ≠ ⊤ ∧
        (Manifold.riemannianEDist (𝓡 n) (γ 0)
          (e.symm (variationPoint (chartMetric g.inner e) (e (γ L)) (S x)))).toReal ≤
          L + chartMetric g.inner e (e (γ L)) (S x) (deriv (e ∘ γ) L) + I x x / 2 +
            δ * ‖x‖ ^ 2 := by
  let _ : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
  obtain ⟨Q, K₁, h₁⟩ := exists_isTransport hr.le (fun s hs => hγ s ⟨hs.1, hs.2.trans hrL⟩)
    (chart_mem_atlas (Space n) (γ 0)) (mem_chart_source (Space n) (γ 0))
    (chart_mem_atlas (Space n) (γ r)) (mem_chart_source (Space n) (γ r))
    (ContinuousLinearMap.id ℝ (Space n))
  obtain ⟨S, K₂, h₂⟩ := exists_isTransport hrL (fun s hs => hγ s ⟨hr.le.trans hs.1, hs.2⟩)
    (chart_mem_atlas (Space n) (γ r)) (mem_chart_source (Space n) (γ r)) he heL Q
  have hG₀ := isMetricOn_chartMetric g (chart_mem_atlas (Space n) (γ 0))
  have hy₀ := (chartAt (Space n) (γ 0)).map_source (mem_chart_source (Space n) (γ 0))
  obtain ⟨B, hB⟩ := hG₀.exists_orthonormal_basis hy₀
  have hu₀ := (hγ 0 ⟨le_rfl, hr.le.trans hrL⟩).2 _ (chart_mem_atlas (Space n) (γ 0))
    (mem_chart_source (Space n) (γ 0))
  have hur := (hγ r ⟨hr.le, hrL⟩).2 _ (chart_mem_atlas (Space n) (γ r))
    (mem_chart_source (Space n) (γ r))
  have hB₁ : ∀ i j, chartMetric g.inner (chartAt (Space n) (γ r)) (chartAt (Space n) (γ r) (γ r))
      (Q (B i)) (Q (B j)) = if i = j then 1 else 0 := fun i j => by
    rw [h₁.apply_eq]
    exact hB i j
  have s₁ := h₁.sum_index hr.le (chart_mem_atlas _ _) (mem_chart_source _ _) hu₀ B hB 0 r⁻¹
  have s₂ := h₂.sum_index hrL (chart_mem_atlas _ _) (mem_chart_source _ _) hur B hB₁ 1 0
  simp only [h₁.apply_eq, h₁.apply_deriv] at s₂
  simp only [ContinuousLinearMap.id_apply] at s₁ s₂
  generalize hG₀e : chartMetric g.inner (chartAt (Space n) (γ 0))
    (chartAt (Space n) (γ 0) (γ 0)) = G₀ at s₁ s₂ hB
  generalize hT₀ : deriv (chartAt (Space n) (γ 0) ∘ γ) 0 = T₀ at s₁ s₂
  set H : Space n →L[ℝ] Space n →L[ℝ] ℝ := (∫ s in (0)..r, (0 + r⁻¹ * s) ^ 2 • K₁ s) +
    ∫ s in r..L, (1 + 0 * s) ^ 2 • K₂ s with hH
  have hHa : ∀ x, H x x = (∫ s in (0)..r, (0 + r⁻¹ * s) ^ 2 * K₁ s x x) +
      ∫ s in r..L, (1 + 0 * s) ^ 2 * K₂ s x x := fun x => by
    rw [hH, add_apply, add_apply,
      intervalIntegral_smul_form_apply h₁.intervalIntegrable (by fun_prop) x x,
      intervalIntegral_smul_form_apply h₂.intervalIntegrable (by fun_prop) x x]
  have hrr : r * r⁻¹ ^ 2 = r⁻¹ := by field_simp
  refine ⟨S, r⁻¹ • (G₀ - (G₀.flip T₀).smulRight (G₀.flip T₀)) + H, B, ?_, fun i j => ?_, ?_, ?_⟩
  · refine (injective_iff_map_eq_zero S).2 fun u hu => by_contra fun h0 => ?_
    have h1 := hG₀.pos _ hy₀ u h0
    have h2 := (h₂.apply_eq u u).trans (h₁.apply_eq u u)
    rw [hu] at h2
    simp only [map_zero, ContinuousLinearMap.id_apply] at h2
    linarith
  · rw [h₂.apply_eq]
    exact hB₁ i j
  · have c₁ : (∫ s in (0)..r, (0 + r⁻¹ * s) ^ 2 * ricciAlong g γ s) =
        ∫ s in (0)..r, (s / r) ^ 2 * ricciAlong g γ s := by
      congr 1
      ext s
      ring
    have c₂ : (∫ s in r..L, (1 + 0 * s) ^ 2 * ricciAlong g γ s) =
        ∫ s in r..L, ricciAlong g γ s := by
      congr 1
      ext s
      ring
    rw [c₁, sub_zero, hrr] at s₁
    rw [c₂] at s₂
    simp only [add_apply, smul_apply, sub_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.flip_apply, smul_eq_mul, hHa, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_sub_distrib, sq] at s₁ s₂ ⊢
    linear_combination s₁ + s₂
  intro δ hδ
  filter_upwards [h₁.edist_le 0 r⁻¹ (δ / 2) (half_pos hδ), h₂.edist_le 1 0 (δ / 2) (half_pos hδ)]
    with x ⟨ht₁, hl₁⟩ ⟨ht₂, hl₂⟩
  have e1 : (0 : ℝ) + r⁻¹ * r = 1 := by rw [zero_add, inv_mul_cancel₀ hr.ne']
  rw [h₂.apply_deriv, h₁.apply_deriv]
  simp only [h₁.apply_eq, h₁.apply_deriv] at hl₂
  simp only [e1, mul_zero, zero_mul, add_zero, zero_smul, variationPoint_zero, one_smul,
    ContinuousLinearMap.id_apply,
    OpenPartialHomeomorph.left_inv _ (mem_chart_source (Space n) (γ 0))] at ht₁ hl₁ ht₂ hl₂ ⊢
  rw [hG₀e, hT₀] at hl₁ hl₂ ⊢
  have htri := Manifold.riemannianEDist_triangle (I := 𝓡 n) (x := γ 0)
    (y := (chartAt (Space n) (γ r)).symm (variationPoint
      (chartMetric g.inner (chartAt (Space n) (γ r))) (chartAt (Space n) (γ r) (γ r)) (Q x)))
    (z := e.symm (variationPoint (chartMetric g.inner e) (e (γ L)) (S x)))
  refine ⟨ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ht₁, ht₂⟩) htri,
    ((ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ht₁, ht₂⟩) htri).trans_eq
      (ENNReal.toReal_add ht₁ ht₂)).trans ?_⟩
  simp only [add_apply, smul_apply, sub_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.flip_apply, smul_eq_mul, hHa, sub_zero, zero_add, add_zero, zero_mul,
    one_pow, one_mul, mul_one, hrr] at hl₁ hl₂ ⊢
  linear_combination hl₁ + hl₂ + G₀ x T₀ * mul_inv_cancel₀ hr.ne'

/-- **An upper barrier of the distance** from the initial point of a unit geodesic, at the other
end. -/
theorem exists_upperBarrier_edist (hr : 0 < r) (hrL : r ≤ L)
    (hγ : ∀ s ∈ Icc 0 L, IsUnitGeodesicAt g γ s) (he : e ∈ atlas (Space n) M)
    (heL : γ L ∈ e.source) {η : ℝ} (hη : 0 < η) :
    letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
    ∃ φ : Space n → ℝ, ContDiff ℝ ∞ φ ∧ φ (e (γ L)) = L ∧
      (∀ᶠ z in 𝓝 (e (γ L)),
        Manifold.riemannianEDist (𝓡 n) (γ 0) (e.symm z) ≤ ENNReal.ofReal (φ z)) ∧
      gradInner (chartMetric g.inner e) φ φ (e (γ L)) = 1 ∧
      lap (chartMetric g.inner e) φ (e (γ L)) ≤ (n - 1) / r -
        ((∫ s in (0)..r, (s / r) ^ 2 * ricciAlong g γ s) + ∫ s in r..L, ricciAlong g γ s) + η := by
  let _ : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
  obtain ⟨S, I, B, hSinj, hw, htr, hvar⟩ := exists_rampVariation hr hrL hγ he heL
  have hG := isMetricOn_chartMetric g he
  have hy : e (γ L) ∈ e.target := e.map_source heL
  set y := e (γ L) with hydef
  set Si : Space n →L[ℝ] Space n := LinearMap.toContinuousLinearMap
    (LinearEquiv.ofInjectiveEndo (S : Space n →ₗ[ℝ] Space n) hSinj).symm.toLinearMap with hSi
  have hSSi : ∀ v, S (Si v) = v := fun v =>
    (LinearEquiv.ofInjectiveEndo (S : Space n →ₗ[ℝ] Space n) hSinj).apply_symm_apply v
  have hSiS : ∀ v, Si (S v) = v := fun v => hSinj (hSSi (S v))
  set ℓ : Space n →L[ℝ] ℝ := (chartMetric g.inner e y).flip (deriv (e ∘ γ) L) with hℓ
  set C := christoffelCLM (chartMetric g.inner e) y with hC
  set η' := η / (2 * n + 1) with hη'
  have hη'0 : 0 < η' := by positivity
  set Φ : Space n →L[ℝ] Space n →L[ℝ] ℝ :=
    (1 / 2 : ℝ) • (ContinuousLinearMap.compL ℝ (Space n) (Space n) ℝ ℓ).comp C +
      (1 / 2 : ℝ) • I.bilinearComp Si Si + η' • chartMetric g.inner e y with hΦ
  refine ⟨fun z => L + ℓ (z - y) + Φ (z - y) (z - y), by fun_prop, by simp, ?_, ?_, ?_⟩
  · -- the barrier
    obtain ⟨a, ha, haG⟩ := LocalModels.exists_pos_mul_sq_le (chartMetric g.inner e y)
      fun u hu => hG.pos y hy u hu
    obtain ⟨Cd, hCd, hd⟩ := exists_edist_symm_le_mul g he hy
    obtain ⟨δ, hδ, herr⟩ :=
      exists_eventually_quadratic_le ℓ C (I.bilinearComp Si Si) Si hCd.le (mul_pos hη'0 ha)
    have hVc : Continuous fun w => w + (1 / 2 : ℝ) • C w w :=
      continuous_id.add ((C.continuous.clm_apply continuous_id).const_smul (1 / 2 : ℝ))
    have hx : Tendsto (fun w => Si (w + (1 / 2 : ℝ) • C w w)) (𝓝 0) (𝓝 0) :=
      (Si.continuous.comp hVc).tendsto' _ _ (by simp)
    have hpts : Tendsto (fun w => (variationPoint (chartMetric g.inner e) y
        (w + (1 / 2 : ℝ) • C w w), y + w)) (𝓝 0) (𝓝 (y, y)) := by
      refine Continuous.tendsto' (Continuous.prodMk ?_ (continuous_const.add continuous_id)) _ _
        (by simp [variationPoint_zero, hydef])
      exact (continuous_const.add hVc).sub
        (((C.continuous.comp hVc).clm_apply hVc).const_smul (1 / 2 : ℝ))
    have hzw : Tendsto (fun z => z - y) (𝓝 y) (𝓝 0) := by
      simpa using (continuous_sub_right y).tendsto y
    have key : ∀ᶠ w in 𝓝 (0 : Space n), Manifold.riemannianEDist (𝓡 n) (γ 0) (e.symm (y + w)) ≤
        ENNReal.ofReal (L + ℓ w + Φ w w) := by
      filter_upwards [hx.eventually (hvar δ hδ), hpts.eventually hd, herr]
        with w ⟨ht, hl⟩ hd₂ hq
      set V := w + (1 / 2 : ℝ) • C w w with hV
      rw [show S (Si V) = V from hSSi V] at ht hl
      have evp : variationPoint (chartMetric g.inner e) y V - (y + w) =
          (1 / 2 : ℝ) • (C w w - C V V) := by
        show y + V - (1 / 2 : ℝ) • C V V - (y + w) = _
        simp only [hV]
        module
      simp only [evp] at hd₂
      have hD0 : 0 ≤ Cd * ‖(1 / 2 : ℝ) • (C w w - C V V)‖ := mul_nonneg hCd.le (norm_nonneg _)
      have htri : Manifold.riemannianEDist (𝓡 n) (γ 0) (e.symm (y + w)) ≤
          Manifold.riemannianEDist (𝓡 n) (γ 0)
            (e.symm (variationPoint (chartMetric g.inner e) y V)) +
              ENNReal.ofReal (Cd * ‖(1 / 2 : ℝ) • (C w w - C V V)‖) :=
        Manifold.riemannianEDist_triangle.trans (add_le_add le_rfl hd₂)
      have hle : (Manifold.riemannianEDist (𝓡 n) (γ 0) (e.symm (y + w))).toReal ≤
          L + ℓ w + Φ w w := by
        refine ((ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ht, ENNReal.ofReal_ne_top⟩) htri)
          ).trans ?_
        rw [ENNReal.toReal_add ht ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hD0]
        have hGw := mul_le_mul_of_nonneg_left (haG w) hη'0.le
        have hlV : ℓ V = chartMetric g.inner e y V (deriv (e ∘ γ) L) := rfl
        simp only [hΦ, add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.compL_apply, ContinuousLinearMap.bilinearComp_apply] at hq ⊢
        linarith
      exact (ENNReal.le_ofReal_iff_toReal_le (ne_top_of_le_ne_top
        (ENNReal.add_ne_top.2 ⟨ht, ENNReal.ofReal_ne_top⟩) htri)
        (ENNReal.toReal_nonneg.trans hle)).2 hle
    filter_upwards [hzw.eventually key] with z hz
    rwa [add_sub_cancel] at hz
  · rw [gradInner_quadratic L ℓ Φ hG hy hℓ]
    exact (hγ L ⟨hr.le.trans hrL, le_rfl⟩).2 e he heL
  · rw [lap_quadratic L ℓ Φ hG hy hw, ← htr]
    have hsum : (∑ a, (2 * Φ (S (B a)) (S (B a)) -
        ℓ (christoffelCLM (chartMetric g.inner e) y (S (B a)) (S (B a))))) =
        (∑ a, I (B a) (B a)) + 2 * η' * n := by
      rw [show (2 * η' * n : ℝ) = ∑ _a : Fin n, 2 * η' by simp [mul_comm], ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [hΦ, add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.compL_apply, ContinuousLinearMap.bilinearComp_apply, hSiS, hw a a,
        ↓reduceIte, ← hC]
      ring
    have e5 : 2 * η' * n ≤ η := by
      rw [hη', mul_comm 2, mul_assoc, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    linarith

end Riemannian
