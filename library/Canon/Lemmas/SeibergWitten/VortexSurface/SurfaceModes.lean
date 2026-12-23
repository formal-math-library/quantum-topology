/-
Variations of thin vortices near a holomorphic curve and their distance from the modes.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.ConcentratedModes
import Canon.Lemmas.SeibergWitten.VortexSurface.NearModes
import Canon.Lemmas.SeibergWitten.VortexSurface.SurfacePart

/-!
# Products with the modes of a surface

Near a holomorphic curve the linearised Seiberg-Witten equations are small only on the variations
that translate the thin vortices along a normal field of the curve, the modes. So the product of a
variation with a given field is small if the field is nearly orthogonal to all modes, in terms of
the variation and of its image under the linearised equations. We prove this for variations without
a condition on their support, where the field has compact support in the region that the curve
fills, and for all fields near the explicit ones.

## Main results

* `SeibergWitten.VortexSurface.IsCurveSetting.exists_norm_sub_mode_le`: variations near the surface
  are near modes.
* `SeibergWitten.VortexSurface.IsCurveSetting.exists_abs_integral_inner_le`: products with fields
  that are nearly orthogonal to the modes.
* `SeibergWitten.VortexSurface.IsCurveSetting.exists_abs_integral_mode_sub_le`: the mode of a spinor
  depends on its values on the curve alone, up to an error that is small for thin vortices.
-/

open Filter Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set
open SeibergWitten.LargeField SeibergWitten.VortexLine
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace Topology

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {Ω : Set (ℝ × Y)}
  {σ P B : ℝ → Y → ℍ[ℝ]} {d κ m₀ : ℝ} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
  {g : ℂ → ℝ} {μ : ℝ → Y → ℝ}

omit [T2Space Y] [CompactSpace Y] in
/-- The norm of a multiple. -/
theorem pathMean_const_smul {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (c : ℝ)
    (f : ℝ → Y → W) : pathMean e (fun t y => c • f t y) = |c| * pathMean e f := by
  simp only [pathMean, norm_smul, mul_pow, integral_const_mul, Real.norm_eq_abs, sq_abs]
  rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

omit [MeasurableSpace Y] [BorelSpace Y] in
/-- Functions with compact support have bounded derivatives. -/
theorem IsTestField.hasBoundedDerivs (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : ℝ → Y → W} (hf : IsTestField Ω f) :
    HasBoundedDerivs e f :=
  ⟨hf.1, exists_norm_pathDerivs_le_of_isCompact (he := he) (f := fun _ _ => 0)
    (hasBoundedDerivs_const he contMDiff_const).exists_norm_le hf.1 hf.2.1.isCompact
      fun _ hp => image_eq_zero_of_notMem_tsupport (f := fun p : ℝ × Y => f p.1 p.2) hp⟩

omit [MeasurableSpace Y] [BorelSpace Y] in
/-- A spinor with bounded derivatives near its values on the curve. -/
private theorem exists_norm_spread_sub_le (h : IsCurveSetting he u v Ω σ P B d foot R)
    (hσ : IsTransverseSection he u v σ) {q : ℝ → Y → ℍ[ℝ]} (hq : HasBoundedDerivs e q) :
    ∃ C, 0 ≤ C ∧ ∀ t y, ‖spread σ d foot q t y - q t y‖ ≤ C * ‖σ t y‖ := by
  have hd0 := h.isRetraction.pos
  choose C hC using fun k : Fin 4 => h.exists_abs_sub_foot_le hσ
    (f := fun t y => ⟪unit k, q t y⟫) (hq.comp he (innerSL ℝ (unit k)).contDiff)
  obtain ⟨M, hM⟩ := hq.exists_norm_le []
  refine ⟨∑ k, |C k| + 3 / d * |M|, by positivity, fun t y => ?_⟩
  have h1 (t : ℝ) (y : Y) : ‖q t y‖ ≤ |M| := (hM t y).trans (le_abs_self M)
  obtain ⟨h2, h3⟩ := tubeCutoff_mem_Icc (σ := σ) (a := d) (t := t) (y := y)
  have h4 : 1 - tubeCutoff σ d t y ≤ 3 / d * ‖σ t y‖ := by
    rcases le_or_gt (d / 3) ‖σ t y‖ with h4 | h4
    · rw [div_mul_eq_mul_div, le_div_iff₀ hd0]
      nlinarith
    · rw [tubeCutoff_eq_one hd0 h4.le, sub_self]
      positivity
  have h5 : (1 - tubeCutoff σ d t y) * |M| ≤ 3 / d * |M| * ‖σ t y‖ :=
    (mul_le_mul_of_nonneg_right h4 (abs_nonneg M)).trans_eq (by ring)
  have h6 : 0 ≤ (∑ k, |C k|) * ‖σ t y‖ := by positivity
  rw [add_mul]
  rcases lt_or_ge ‖σ t y‖ d with hp | hp
  · have h7 : ‖q t y - q (foot (t, y)).1 (foot (t, y)).2‖ ≤ (∑ k, |C k|) * ‖σ t y‖ := by
      rw [← unitBasis.sum_repr' (q t y - q (foot (t, y)).1 (foot (t, y)).2), Finset.sum_mul]
      refine norm_sum_le_of_le _ fun k _ => ?_
      rw [norm_smul, unitBasis.norm_eq_one, mul_one, unitBasis_apply, inner_sub_right]
      exact (hC k t y hp).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))
    have h8 : spread σ d foot q t y - q t y = -(q t y - q (foot (t, y)).1 (foot (t, y)).2) -
        (1 - tubeCutoff σ d t y) • q (foot (t, y)).1 (foot (t, y)).2 := by
      rw [spread]
      module
    rw [h8]
    refine (norm_sub_le _ _).trans (add_le_add ((norm_neg _).trans_le h7) (le_trans ?_ h5))
    rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 h3)]
    exact mul_le_mul_of_nonneg_left (h1 _ _) (sub_nonneg.2 h3)
  · rw [tubeCutoff_eq_zero hd0 (by linarith), sub_zero, one_mul] at h5
    rw [spread, tubeCutoff_eq_zero hd0 (by linarith), zero_smul, zero_sub, norm_neg]
    exact (h1 t y).trans (h5.trans (le_add_of_nonneg_left h6))

omit [MeasurableSpace Y] [BorelSpace Y] in
include he in
/-- A cut-off function for a compact part of a region. -/
private theorem exists_cutoff {S : Set (ℝ × Y)} (hS : IsCompact S) (hSΩ : S ⊆ interior Ω) :
    ∃ (K : Set (ℝ × Y)) (w : ℝ → Y → ℝ), IsCompact K ∧ K ⊆ Ω ∧ HasBoundedDerivs e w ∧
      ∀ t y, 0 ≤ w t y ∧ w t y ≤ 3 ∧ ((t, y) ∈ S → w t y = 3) ∧ (w t y ≠ 0 → (t, y) ∈ K) := by
  obtain ⟨K, hK, hSK, hKΩ⟩ := exists_compact_between hS isOpen_interior hSΩ
  obtain ⟨f, h0, h1, hf⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := (⊤ : ℕ∞))
    (𝓘(ℝ, ℝ).prod (𝓡 3)) (s := (interior K)ᶜ) (t := S) isOpen_interior.isClosed_compl hS.isClosed
    (disjoint_compl_left_iff_subset.2 hSK)
  have h2 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => 3 * f p :=
    contMDiff_const.mul f.contMDiff
  have h3 (p : ℝ × Y) (hp : p ∉ K) : f p = 0 := h0 fun h => hp (interior_subset h)
  refine ⟨K, fun t y => 3 * f (t, y), hK, hKΩ.trans interior_subset, ⟨h2,
    exists_norm_pathDerivs_le_of_isCompact (he := he) (f := fun _ _ => 0)
      (hasBoundedDerivs_const he contMDiff_const).exists_norm_le h2 hK fun p hp => ?_⟩,
    fun t y => ⟨?_, ?_, fun h => ?_, fun h => ?_⟩⟩
  · simp [h3 p hp]
  · linarith [(hf (t, y)).1]
  · linarith [(hf (t, y)).2]
  · have h4 : f (t, y) = 1 := h1 h
    linarith
  · by_contra hp
    exact h (by simp [h3 _ hp])

/-- **Fields that decay away from the curve**, up to a bounded field, are bounded in the mean. -/
theorem IsNormalSection.exists_pathMean_le_of_isCompact {K : Set (ℝ × Y)}
    (hσ : IsNormalSection he u v Ω σ P B) (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
    (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) (hK : IsCompact K) (hKΩ : ∀ p ∈ K, σ p.1 p.2 = 0 → p ∈ Ω)
    {c : ℝ} (hc : 0 < c) {D : ℝ} {W : Type*} [NormedAddCommGroup W] :
    ∃ C, ∀ ρ, 0 < ρ → ∀ f : ℝ → Y → W, (∀ p ∉ K, f p.1 p.2 = 0) →
      (∀ t y, ‖f t y‖ ≤ D * (ρ * Real.exp (-(c * ρ * ‖σ t y‖)) + 1)) → pathMean e f ≤ C := by
  have := isFiniteMeasure_frameVolume he
  obtain ⟨C, hC, h⟩ := hσ.exists_integral_exp_le_of_isCompact hn hn1 hv hv1 hK hKΩ
    (by positivity : 0 < 2 * c)
  refine ⟨√(2 * D ^ 2 * (C + (volume.prod (frameVolume e)).real K)), fun ρ hρ f hf0 hf =>
    Real.sqrt_le_sqrt ?_⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) fun p hp => by
    rw [hf0 p hp, norm_zero, zero_pow two_ne_zero]]
  have h1 : Continuous fun p : ℝ × Y => Real.exp (-(2 * c * ρ * ‖σ p.1 p.2‖)) :=
    (continuous_const.mul hσ.contMDiff.continuous.norm).neg.rexp
  have h2 := (h1.continuousOn.integrableOn_compact hK (μ := volume.prod (frameVolume e))).const_mul
    (ρ ^ 2)
  have h3 : IntegrableOn (fun _ : ℝ × Y => (1 : ℝ)) K (volume.prod (frameVolume e)) :=
    integrableOn_const hK.measure_lt_top.ne
  refine (integral_mono_of_nonneg (.of_forall fun p => sq_nonneg _)
    ((h2.add h3).const_mul (2 * D ^ 2)) (.of_forall fun p => ?_)).trans ?_
  · have h4 : Real.exp (-(2 * c * ρ * ‖σ p.1 p.2‖)) = Real.exp (-(c * ρ * ‖σ p.1 p.2‖)) ^ 2 := by
      rw [← Real.exp_nat_mul]
      push_cast
      ring_nf
    refine (pow_le_pow_left₀ (norm_nonneg _) (hf p.1 p.2) 2).trans ?_
    simp only [Pi.add_apply, h4]
    refine (mul_pow _ _ 2).trans_le
      ((mul_le_mul_of_nonneg_left add_sq_le (sq_nonneg D)).trans_eq ?_)
    ring
  · have h4 := mul_le_mul_of_nonneg_left (h ρ hρ) (sq_nonneg ρ)
    rw [mul_div_cancel₀ _ (pow_pos hρ 2).ne'] at h4
    simp only [Pi.add_apply]
    rw [integral_const_mul, integral_add h2 h3, integral_const_mul, setIntegral_const, smul_eq_mul,
      mul_one]
    exact mul_le_mul_of_nonneg_left (add_le_add_left h4 _) (by positivity)

/-- **The part of a variation near the surface**: two cut-off functions whose sum is one in a
region. With the first one the variation lives near the surface and solves the equations of the
explicit fields as well as before. With the second one it is small. -/
theorem IsCurveSetting.exists_parts (h : IsCurveSetting he u v Ω σ P B d foot R)
    (hσ : IsTransverseSection he u v σ) (hg : IsProfile κ g) (hκ : 0 < κ)
    (hμ : HasBoundedDerivs e μ) (hm : 0 < m₀) (hμm : ∀ t y, m₀ ≤ μ t y)
    (hμσ : ∃ M, ∀ p ∈ Ω, |μ p.1 p.2 - 1| ≤ M * ‖σ p.1 p.2‖ ^ 2) {w : ℝ → Y → ℝ}
    (hw : HasBoundedDerivs e w) (hwΩ : ∀ t y, 0 < w t y → (t, y) ∈ Ω) {s : ℝ}
    (hs : s = 1 ∨ s = -1) :
    ∃ (χ q : ℝ → Y → ℝ) (C ρ₀ : ℝ), HasBoundedDerivs e χ ∧ HasBoundedDerivs e q ∧
      (∀ t y, 3 ≤ w t y → χ t y + q t y = 1) ∧
      ∀ (ρ : ℝ) (A φ : ℝ → Y → ℍ[ℝ]) (V : ℝ → Y → SpinorPair), ρ₀ ≤ ρ →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ p.1 p.2) →
      (∀ p ∈ Ω, ‖A p.1 p.2 - (vortexForm he u v g ρ P σ p.1 p.2 + strengthForm e v μ p.1 p.2)‖ ≤ 1 ∧
        ‖φ p.1 p.2 - √(μ p.1 p.2) • vortexSpinor κ g ρ σ B p.1 p.2‖ ≤ 1) → IsTestField univ V →
      IsTestField (curveRegion σ d foot {p | 1 ≤ w p.1 p.2}) (fun t y => χ t y • V t y) ∧
        pathMean e (pathHessian he u s (vortexForm he u v g ρ P σ) (vortexSpinor κ g ρ σ B)
            fun t y => χ t y • V t y) + pathMean e (fun t y => χ t y • V t y) +
          ρ * pathMean e (fun t y => q t y • V t y) ≤
            C * (pathMean e V + pathMean e (pathHessian he u s A φ V)) := by
  have hv : HasBoundedDerivs e v := ⟨h.contMDiff, h.exists_norm_pathDerivs_le⟩
  have hn := contMDiff_direction he u h.contMDiff_field h.field_ne_zero
  have hn1 (y : Y) := dotProduct_direction_self he u (h.field_ne_zero y)
  have hd0 := h.isRetraction.pos
  have hσs := h.isNormalSection.hasBoundedDerivs.1
  obtain ⟨A₀, hA₀'⟩ := h.exists_abs_sub_foot_le hσ hw
  have hσ₁ : IsNormalSection he u v {p | 1 ≤ w p.1 p.2} σ P B :=
    h.isNormalSection.mono fun p hp => hwΩ _ _ (zero_lt_one.trans_le hp)
  obtain ⟨C₄, hC₄, h4⟩ := hσ₁.exists_pathMean_sub_le h.contMDiff_field h.field_ne_zero hv
    h.dotProduct_self hg hκ hμ hm hμm (h.exists_abs_pathDeriv_le hσ hμ hw hwΩ hμσ)
  -- the cut-off functions
  obtain ⟨a, ha, had, haA, haC⟩ : ∃ a > 0, a ≤ d ∧ |A₀| * a ≤ 1 ∧ C₄ * a ≤ 1 := by
    refine ⟨min d (1 / (|A₀| + C₄)), by positivity, min_le_left _ _, ?_, ?_⟩
    · refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (abs_nonneg A₀)).trans ?_
      rw [mul_one_div, div_le_one (by positivity)]
      exact le_add_of_nonneg_right hC₄.le
    · refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hC₄.le).trans ?_
      rw [mul_one_div, div_le_one (by positivity)]
      exact le_add_of_nonneg_left (abs_nonneg A₀)
  have hθ01 (x : ℝ) : Real.smoothTransition x ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg x, Real.smoothTransition.le_one x⟩
  have hθw (c : ℝ) : HasBoundedDerivs e fun t y => Real.smoothTransition (w t y - c) :=
    hw.comp he (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))
  have hτ : HasBoundedDerivs e (tubeCutoff σ a) := hσs.comp he (contDiff_smoothTransition_norm ha)
  obtain ⟨χ, hχe⟩ : ∃ χ : ℝ → Y → ℝ,
      χ = fun t y => tubeCutoff σ a t y * Real.smoothTransition (w t y - 2) := ⟨_, rfl⟩
  obtain ⟨q, hqe⟩ : ∃ q : ℝ → Y → ℝ,
      q = fun t y => (1 - tubeCutoff σ a t y) * Real.smoothTransition (w t y - 1) := ⟨_, rfl⟩
  have hχ : HasBoundedDerivs e χ := hχe ▸ hτ.bilin he (hθw 2) (ContinuousLinearMap.mul ℝ ℝ)
  have hq : HasBoundedDerivs e q := hqe ▸ HasBoundedDerivs.bilin he
    (hτ.comp he (contDiff_const.sub contDiff_id)) (hθw 1) (ContinuousLinearMap.mul ℝ ℝ)
  have hχ01 (t : ℝ) (y : Y) : χ t y ∈ Icc (0 : ℝ) 1 := by
    rw [hχe]
    exact ⟨mul_nonneg tubeCutoff_mem_Icc.1 (hθ01 _).1,
      mul_le_one₀ tubeCutoff_mem_Icc.2 (hθ01 _).1 (hθ01 _).2⟩
  have hq0 (t : ℝ) (y : Y) (h0 : q t y ≠ 0) : a / 3 ≤ ‖σ t y‖ ∧ 0 < w t y := by
    rw [hqe] at h0
    obtain ⟨h2, h3⟩ := mul_ne_zero_iff.1 h0
    refine ⟨not_lt.1 fun h5 => h2 (by rw [tubeCutoff_eq_one ha h5.le, sub_self]), not_le.1 fun h5 =>
      h3 (Real.smoothTransition.zero_of_nonpos (by linarith))⟩
  have hχs : tsupport (fun p : ℝ × Y => χ p.1 p.2) ⊆ {p | ‖σ p.1 p.2‖ < a ∧ 2 ≤ w p.1 p.2} := by
    refine (closure_minimal (t := {p : ℝ × Y | ‖σ p.1 p.2‖ ≤ 2 * a / 3 ∧ 2 ≤ w p.1 p.2})
      (fun p hp => ?_) ((isClosed_le hσs.contMDiff.continuous.norm continuous_const).inter
        (isClosed_le continuous_const hw.contMDiff.continuous))).trans fun p hp =>
          ⟨hp.1.trans_lt (by linarith), hp.2⟩
    rw [hχe] at hp
    obtain ⟨h2, h3⟩ := mul_ne_zero_iff.1 hp
    exact ⟨not_lt.1 fun h5 => h2 (tubeCutoff_eq_zero ha h5.le),
      not_lt.1 fun h5 => h3 (Real.smoothTransition.zero_of_nonpos (by linarith))⟩
  have hχq (t : ℝ) (y : Y) (h3 : 3 ≤ w t y) : χ t y + q t y = 1 := by
    rw [hχe, hqe]
    beta_reduce
    rw [Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.one_of_one_le (by linarith)]
    ring
  obtain ⟨G, hG⟩ := hχ.exists_norm_pathGradient_le
  obtain ⟨C₅, ρ₅, h5⟩ := h.isNormalSection.exists_pathMean_smul_le_of_strength h.contMDiff_field
    h.field_ne_zero hv h.dotProduct_self hg hκ hμ hm hμm (by positivity : 0 < a / 3) hq
    fun t y h => (hq0 t y h).1
  clear hχe hqe hθw hτ
  refine ⟨χ, q, C₄ * (a + 1) + (1 + C₄ * a) * (1 + |G|) + 1 + |C₅|, max (max 1 (1 / a)) ρ₅, hχ, hq,
    hχq, fun ρ A φ V hρ hA hφ hAφ hV => ?_⟩
  simp only [max_le_iff] at hρ
  obtain ⟨⟨hρ1, hρa⟩, r5⟩ := hρ
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  obtain ⟨hA₀, hφ₀⟩ := contMDiff_vortexForm_vortexSpinor (κ := κ) hg hρ0 hn hn1 h.contMDiff
    h.dotProduct_self h.isNormalSection.contMDiff h.isNormalSection.contMDiff_form
    h.isNormalSection.contMDiff_spinor h.isNormalSection.imQ_mul
  -- the parts of the variation
  have hL {W : ℝ → Y → SpinorPair} (hW : IsTestField univ W) :
      IsTestField univ (pathHessian he u s A φ W) :=
    hW.pathHessian (he := he) h.contMDiff_field h.field_ne_zero hA hφ s
  have hL₀ {W : ℝ → Y → SpinorPair} (hW : IsTestField univ W) : IsTestField univ
      (pathHessian he u s (vortexForm he u v g ρ P σ) (vortexSpinor κ g ρ σ B) W) :=
    hW.pathHessian (he := he) h.contMDiff_field h.field_ne_zero hA₀ hφ₀ s
  have hχV : IsTestField univ fun t y => χ t y • V t y :=
    hV.smul_of_tsupport hχ.contMDiff (subset_univ _)
  have hqV : IsTestField univ fun t y => q t y • V t y :=
    hV.smul_of_tsupport hq.contMDiff (subset_univ _)
  have hVc : IsTestField (curveRegion σ d foot {p | 1 ≤ w p.1 p.2}) fun t y => χ t y • V t y := by
    refine hV.smul_of_tsupport hχ.contMDiff (hχs.trans fun p hp hpd => ?_)
    have h6 := le_of_abs_le (hA₀' p.1 p.2 hpd)
    have h7 := mul_le_mul (le_abs_self A₀) hp.1.le (norm_nonneg _) (abs_nonneg A₀)
    show 1 ≤ w (foot p).1 (foot p).2
    linarith [hp.2]
  have e4 := h4 s a ρ 1 A φ _ hs haC ((div_le_iff₀' ha).1 hρa) ha zero_le_one hA hφ
    (fun p hp _ => hAφ p (hwΩ _ _ (zero_lt_one.trans_le hp)))
    (hV.smul_of_tsupport hχ.contMDiff (hχs.trans fun p hp => ⟨one_le_two.trans hp.2, hp.1⟩))
  have e5 := h5 s ρ A φ V hs r5 hA hφ (fun t y h => hAφ _ (hwΩ _ _ (hq0 t y h).2)) hV
  have hle {b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) (W : SpinorPair) : ‖b • W‖ ≤ ‖W‖ := by
    rw [norm_smul, Real.norm_of_nonneg hb.1]
    exact mul_le_of_le_one_left (norm_nonneg W) hb.2
  have hv' : pathMean e (fun t y => χ t y • V t y) ≤ 1 * pathMean e V :=
    pathMean_le_mul he zero_le_one hV fun t y => by
      rw [one_mul]
      exact hle (hχ01 t y) _
  have hz := (hL hV).pathMean_le_add he hV (F := pathHessian he u s A φ fun t y => χ t y • V t y)
    zero_le_one (abs_nonneg G) fun t y => by
      rw [pathHessian_smul (hχ.contMDiff.mdifferentiableAt (x := (t, y)) (by simp))
        (hV.1.mdifferentiableAt (x := (t, y)) (by simp)), one_mul]
      refine (norm_add_le _ _).trans (add_le_add (hle (hχ01 t y) _) ?_)
      rw [norm_pathSymbol hs]
      exact mul_le_mul_of_nonneg_right ((hG t y).trans (le_abs_self G)) (norm_nonneg _)
  have hD := (hL hχV).pathMean_le_add he ((hL₀ hχV).sub (hL hχV))
    (F := pathHessian he u s (vortexForm he u v g ρ P σ) (vortexSpinor κ g ρ σ B)
      fun t y => χ t y • V t y) zero_le_one zero_le_one fun t y => by
        rw [one_mul, one_mul]
        exact norm_le_norm_add_norm_sub' _ _
  simp only [one_mul] at hv' hz hD
  refine ⟨hVc, ?_⟩
  have hv0 := pathMean_nonneg (e := e) V
  have hl0 := pathMean_nonneg (e := e) (pathHessian he u s A φ V)
  generalize pathMean e (pathHessian he u s (vortexForm he u v g ρ P σ) (vortexSpinor κ g ρ σ B)
    fun t y => χ t y • V t y) = z₀ at *
  generalize pathMean e (pathHessian he u s A φ fun t y => χ t y • V t y) = z at *
  generalize pathMean e (fun t y => χ t y • V t y) = y₀ at *
  generalize pathMean e V = v₀ at *
  generalize pathMean e (pathHessian he u s A φ V) = l at *
  have k1 : z ≤ (1 + |G|) * (v₀ + l) := by linarith [mul_nonneg (abs_nonneg G) hl0]
  have k2 := mul_le_mul_of_nonneg_left k1 (by positivity : 0 ≤ 1 + C₄ * a)
  have k3 := mul_le_mul_of_nonneg_left hv' (by positivity : 0 ≤ C₄ * (a + 1))
  have k4 : 0 ≤ C₄ * (a + 1) * l := by positivity
  linarith [e5.trans (mul_le_mul_of_nonneg_right (le_abs_self C₅) (add_nonneg hv0 hl0))]

/-- **Variations near the surface** are near the variations of thin vortices under translations. -/
theorem IsCurveSetting.exists_norm_sub_mode_le (h : IsCurveSetting he u v Ω σ P B d foot R)
    (hσ : IsTransverseSection he u v σ) (hg : IsProfile κ g) (hκ : 0 < κ)
    (hμ : HasBoundedDerivs e μ) (hm : 0 < m₀) (hμm : ∀ t y, m₀ ≤ μ t y)
    (hμσ : ∃ M, ∀ p ∈ Ω, |μ p.1 p.2 - 1| ≤ M * ‖σ p.1 p.2‖ ^ 2) {w : ℝ → Y → ℝ}
    (hw : HasBoundedDerivs e w) (hwΩ : ∀ t y, 0 < w t y → (t, y) ∈ Ω) :
    ∃ C ρ₀ : ℝ, ∀ (ρ : ℝ) (A φ : ℝ → Y → ℍ[ℝ]) (V : ℝ → Y → SpinorPair), ρ₀ ≤ ρ →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ p.1 p.2) →
      (∀ p ∈ Ω, ‖A p.1 p.2 - (vortexForm he u v g ρ P σ p.1 p.2 + strengthForm e v μ p.1 p.2)‖ ≤ 1 ∧
        ‖φ p.1 p.2 - √(μ p.1 p.2) • vortexSpinor κ g ρ σ B p.1 p.2‖ ≤ 1) → IsTestField univ V →
      ∃ (V' : ℝ → Y → SpinorPair) (x : ℝ → Y → ℍ[ℝ]), IsTestField univ V' ∧ IsTestField univ x ∧
        IsTestField (curveRegion σ d foot {p | 1 ≤ w p.1 p.2}) (spread σ d foot x) ∧
        (∀ t y, 3 ≤ w t y → V' t y = V t y) ∧
        ρ * pathMean e (fun t y =>
            V' t y - mode v e κ g ρ σ (normalField he u v σ d foot x) t y) +
          curveMean e σ d foot x ≤
            C * (pathMean e V + pathMean e (pathHessian he u 1 A φ V)) := by
  have hn := contMDiff_direction he u h.contMDiff_field h.field_ne_zero
  have hn1 (y : Y) := dotProduct_direction_self he u (h.field_ne_zero y)
  obtain ⟨χ, q, C, ρ₀, hχ, hq, hχq, h0⟩ :=
    h.exists_parts hσ hg hκ hμ hm hμm hμσ hw hwΩ (s := 1) (.inl rfl)
  obtain ⟨C₁, ρ₁, h1⟩ := VortexSurface.exists_norm_sub_mode_le h.contMDiff_field h.field_ne_zero
    h.contMDiff h.exists_norm_pathDerivs_le h.dotProduct_self
    (h.isNormalSection_curveRegion hσ hw hwΩ) hg hκ h.isRetraction h.exists_norm_le
    fun p q hp hq hpq h5 _ => hpq ▸ h5 hp
  refine ⟨(|C₁| + 1) * C, max 1 (max ρ₀ ρ₁), fun ρ A φ V hρ hA hφ hAφ hV => ?_⟩
  simp only [max_le_iff] at hρ
  obtain ⟨hρ1, r0, r1⟩ := hρ
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  obtain ⟨hVc, e0⟩ := h0 ρ A φ V r0 hA hφ hAφ hV
  obtain ⟨x, hx, hX, -, e1⟩ := h1 ρ r1 _ hVc
  have hχV : IsTestField univ fun t y => χ t y • V t y := ⟨hVc.1, hVc.2.1, subset_univ _⟩
  have hqV : IsTestField univ fun t y => q t y • V t y :=
    hV.smul_of_tsupport hq.contMDiff (subset_univ _)
  have hM := isTestField_mode hg hρ0 hn hn1 h.contMDiff h.dotProduct_self hσ.contMDiff hσ.imQ_mul
    (isTestField_normalField hn h.contMDiff hX)
  have hM' : IsTestField univ (mode v e κ g ρ σ (normalField he u v σ d foot x)) :=
    ⟨hM.1, hM.2.1, subset_univ _⟩
  have hV' := (hχV.sub hM').pathMean_le_add he hqV (F := fun t y => (χ t y + q t y) • V t y -
    mode v e κ g ρ σ (normalField he u v σ d foot x) t y) zero_le_one zero_le_one fun t y => by
      rw [one_mul, one_mul, add_smul, add_sub_right_comm]
      exact norm_add_le _ _
  rw [one_mul, one_mul] at hV'
  refine ⟨fun t y => (χ t y + q t y) • V t y, x, hV.smul_of_tsupport
    (hχ.contMDiff.add hq.contMDiff) (subset_univ _), hx, hX, fun t y h3 => ?_, ?_⟩
  · show (χ t y + q t y) • V t y = V t y
    rw [hχq t y h3, one_smul]
  have hx1 : curveMean e σ d foot x ≤ curveMeanOne e σ d foot x := le_add_of_nonneg_right
    (Finset.sum_nonneg fun k _ => div_nonneg (pathMean_nonneg _) h.isRetraction.pos.le)
  have k1 := mul_nonneg hρ0.le (pathMean_nonneg (e := e) fun t y => q t y • V t y)
  have k2 := e1.trans (mul_le_mul_of_nonneg_right (le_abs_self C₁)
    (add_nonneg (pathMean_nonneg _) (pathMean_nonneg _)))
  have k3 := mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right k1).trans e0) (abs_nonneg C₁)
  have k4 := mul_le_mul_of_nonneg_left hV' hρ0.le
  have k5 := add_nonneg (pathMean_nonneg (e := e) (pathHessian he u 1 (vortexForm he u v g ρ P σ)
    (vortexSpinor κ g ρ σ B) fun t y => χ t y • V t y)) (pathMean_nonneg (e := e)
      fun t y => χ t y • V t y)
  linarith

/-- **Fields that are nearly orthogonal to the variations of thin vortices** have small products
with variations that nearly solve the linearised equations. -/
theorem IsCurveSetting.exists_abs_integral_inner_le (h : IsCurveSetting he u v Ω σ P B d foot R)
    (hσ : IsTransverseSection he u v σ) (hg : IsProfile κ g) (hκ : 0 < κ)
    (hμ : HasBoundedDerivs e μ) (hm : 0 < m₀) (hμm : ∀ t y, m₀ ≤ μ t y)
    (hμσ : ∃ M, ∀ p ∈ Ω, |μ p.1 p.2 - 1| ≤ M * ‖σ p.1 p.2‖ ^ 2) {S : Set (ℝ × Y)}
    (hS : IsCompact S) (hSΩ : S ⊆ interior Ω) {c : ℝ} (hc : 0 < c) (D : ℝ) :
    ∃ C ρ₀ : ℝ, ∀ (ρ : ℝ) (A φ : ℝ → Y → ℍ[ℝ]) (V F : ℝ → Y → SpinorPair), ρ₀ ≤ ρ →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ p.1 p.2) →
      (∀ p ∈ Ω, ‖A p.1 p.2 - (vortexForm he u v g ρ P σ p.1 p.2 + strengthForm e v μ p.1 p.2)‖ ≤ 1 ∧
        ‖φ p.1 p.2 - √(μ p.1 p.2) • vortexSpinor κ g ρ σ B p.1 p.2‖ ≤ 1) → IsTestField univ V →
      IsTestField univ F → (∀ p ∉ S, F p.1 p.2 = 0) →
      (∀ t y, ‖F t y‖ ≤ D * (ρ * Real.exp (-(c * ρ * ‖σ t y‖)) + 1) ∧ ∀ w : ℍ[ℝ],
        imQ (v t y) * w = w * imQ (direction he u y) →
          |⟪F t y, modeValue κ g ρ ‖σ t y‖ (star (normalVector e σ t y w) * imQ (v t y)) w⟫| ≤
            D * (ρ * Real.exp (-(c * ρ * ‖σ t y‖))) * ‖w‖) →
      |∫ p : ℝ × Y, ⟪F p.1 p.2, V p.1 p.2⟫ ∂(volume.prod (frameVolume e))| ≤
        C / ρ * (pathMean e V + pathMean e (pathHessian he u 1 A φ V)) := by
  have hn := contMDiff_direction he u h.contMDiff_field h.field_ne_zero
  have hn1 (y : Y) := dotProduct_direction_self he u (h.field_ne_zero y)
  obtain ⟨K, w, hK, hKΩ, hw, hw'⟩ := exists_cutoff (he := he) hS hSΩ
  have hwΩ (t : ℝ) (y : Y) (hy : 0 < w t y) : (t, y) ∈ Ω := hKΩ ((hw' t y).2.2.2 hy.ne')
  have hσ' := h.isNormalSection_curveRegion hσ hw hwΩ
  obtain ⟨C₀, ρ₀, h0⟩ := h.exists_norm_sub_mode_le hσ hg hκ hμ hm hμm hμσ hw hwΩ
  obtain ⟨C₁, h1⟩ := h.isNormalSection.exists_pathMean_le_of_isCompact hn hn1 h.contMDiff
    h.dotProduct_self hS (fun p hp _ => interior_subset (hSΩ hp)) hc (D := D) (W := SpinorPair)
  obtain ⟨C₂, h2⟩ := h.isNormalSection.exists_pathMean_le_of_isCompact hn hn1 h.contMDiff
    h.dotProduct_self hK (fun p hp _ => hKΩ hp) (half_pos hc) (D := 3) (W := ℝ)
  obtain ⟨C₃, ρ₃, hC₃, h3⟩ := exists_integral_exp_mul_spread_le hn hn1 h.contMDiff
    h.exists_norm_pathDerivs_le h.dotProduct_self hσ' h.isRetraction h.exists_norm_le hc
  refine ⟨|C₁| * |C₀| + |D| * (|C₂| * (C₃ * |C₀|)), max (max 1 ρ₀) ρ₃,
    fun ρ A φ V F hρ hA hφ hAφ hV hF hFS hFM => ?_⟩
  simp only [max_le_iff] at hρ
  obtain ⟨⟨hρ1, r0⟩, r3⟩ := hρ
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  obtain ⟨V', x, hV', hx, hX, hVV', e0⟩ := h0 ρ A φ V r0 hA hφ hAφ hV
  have hM := isTestField_mode hg hρ0 hn hn1 h.contMDiff h.dotProduct_self hσ.contMDiff hσ.imQ_mul
    (isTestField_normalField hn h.contMDiff hX)
  have hM' : IsTestField univ (mode v e κ g ρ σ (normalField he u v σ d foot x)) :=
    ⟨hM.1, hM.2.1, subset_univ _⟩
  have hx0 : 0 ≤ curveMean e σ d foot x := div_nonneg (pathMean_nonneg _) h.isRetraction.pos.le
  have e1 := h1 ρ hρ0 F hFS fun t y => (hFM t y).1
  -- the products with the modes
  obtain ⟨E, hE⟩ : ∃ E : ℝ → Y → ℝ, E = fun t y => Real.exp (-(c / 2 * ρ * ‖σ t y‖)) := ⟨_, rfl⟩
  have hE0 (t : ℝ) (y : Y) : 0 < E t y := hE ▸ Real.exp_pos _
  have hE2 (t : ℝ) (y : Y) : Real.exp (-(c * ρ * ‖σ t y‖)) = E t y * E t y := by
    rw [hE, ← Real.exp_add]
    ring_nf
  have hEc : Continuous fun p : ℝ × Y => E p.1 p.2 := by
    rw [hE]
    exact (continuous_const.mul hσ.contMDiff.continuous.norm).neg.rexp
  have hf0 (p : ℝ × Y) (hp : p ∉ K) : ρ * (w p.1 p.2 * E p.1 p.2) = 0 := by
    rw [not_imp_comm.1 (hw' p.1 p.2).2.2.2 hp, zero_mul, mul_zero]
  have hf : IsCompactPath fun t y => ρ * (w t y * E t y) :=
    ⟨continuous_const.mul (hw.contMDiff.continuous.mul hEc), .intro hK hf0⟩
  have hG : IsCompactPath fun t y => E t y • spread σ d foot x t y :=
    hX.isCompactPath.of_eq_zero (hEc.smul hX.1.continuous) fun t y h => by rw [h, smul_zero]
  have e2 := h2 ρ hρ0 (fun t y => ρ * (w t y * E t y)) hf0 fun t y => by
    have h4 : E t y = Real.exp (-(c / 2 * ρ * ‖σ t y‖)) := by rw [hE]
    rw [← h4, Real.norm_of_nonneg (mul_nonneg hρ0.le (mul_nonneg (hw' t y).1 (hE0 t y).le))]
    have h5 := mul_le_mul_of_nonneg_right (hw' t y).2.1 (mul_pos hρ0 (hE0 t y)).le
    linarith
  have e3 : pathMean e (fun t y => E t y • spread σ d foot x t y) ≤
      C₃ / ρ * curveMean e σ d foot x := by
    refine (Real.sqrt_le_left (by positivity)).2 (le_trans ?_ (h3 ρ r3 x hx hX))
    have h4 := (hx.isCompactPath_spread_norm_sq hσ' h.isRetraction hX).1
    refine integral_mono_of_nonneg (.of_forall fun p => sq_nonneg _) ?_ (.of_forall fun p => ?_)
    · simp only [hE2]
      exact memLp_one_iff_integrable.1 ((h4.of_eq_zero (g := fun t y => E t y * E t y *
        spread σ d foot (fun t y => ‖x t y‖ ^ 2) t y) ((hEc.mul hEc).mul h4.1) fun t y h => by
          rw [h, mul_zero]).memLp he 1)
    · beta_reduce
      rw [hE2, norm_smul, Real.norm_of_nonneg (hE0 _ _).le, mul_pow, sq (E _ _), spread, norm_smul,
        mul_pow, Real.norm_of_nonneg tubeCutoff_mem_Icc.1]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (pow_le_of_le_one
        tubeCutoff_mem_Icc.1 tubeCutoff_mem_Icc.2 two_ne_zero) (sq_nonneg _))
          (mul_pos (hE0 _ _) (hE0 _ _)).le
  have i1 := hF.isCompactPath.integrable_inner he (hV'.sub hM').isCompactPath
  have i2 := hF.isCompactPath.integrable_inner he hM'.isCompactPath
  have e4 := hF.isCompactPath.abs_integral_inner_le he (hV'.sub hM').isCompactPath
  have e5 : |∫ p : ℝ × Y, ⟪F p.1 p.2, mode v e κ g ρ σ (normalField he u v σ d foot x) p.1 p.2⟫
      ∂(volume.prod (frameVolume e))| ≤ |D| * (pathMean e (fun t y => ρ * (w t y * E t y)) *
        pathMean e fun t y => E t y • spread σ d foot x t y) := by
    refine (abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
      (.of_forall fun p => abs_nonneg _) ((hf.integrable_norm_mul_norm he hG).const_mul |D|)
        (.of_forall fun p => ?_))).trans ((integral_const_mul _ _).trans_le
          (mul_le_mul_of_nonneg_left (hf.integral_norm_mul_norm_le he hG) (abs_nonneg D)))
    beta_reduce
    by_cases hp : p ∈ S
    · have h4 : ‖normalField he u v σ d foot x p.1 p.2‖ ≤ ‖spread σ d foot x p.1 p.2‖ :=
        le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg _)).trans_eq
          (norm_sq_eq (φ := spread σ d foot x p.1 p.2) (h.dotProduct_self _ _) (hn1 _)).symm)
            (norm_nonneg _)
      have h5 := (hFM p.1 p.2).2 (normalField he u v σ d foot x p.1 p.2)
        (imQ_mul_alphaPart (h.dotProduct_self _ _) (hn1 _))
      have h6 := mul_le_mul_of_nonneg_right (le_abs_self D)
        (mul_pos hρ0 (mul_pos (hE0 p.1 p.2) (hE0 p.1 p.2))).le
      rw [hE2] at h5
      refine h5.trans ((mul_le_mul h6 h4 (norm_nonneg _)
        (by have := hE0 p.1 p.2; positivity)).trans ?_)
      rw [norm_smul, Real.norm_of_nonneg (hE0 _ _).le, (hw' p.1 p.2).2.2.1 hp,
        Real.norm_of_nonneg (by have := hE0 p.1 p.2; positivity)]
      have h7 : 0 ≤ |D| * (ρ * (E p.1 p.2 * E p.1 p.2)) * ‖spread σ d foot x p.1 p.2‖ := by
        have := hE0 p.1 p.2
        positivity
      linarith
    · rw [hFS p hp, inner_zero_left, abs_zero]
      positivity
  have e6 : ∫ p : ℝ × Y, ⟪F p.1 p.2, V p.1 p.2⟫ ∂(volume.prod (frameVolume e)) = _ :=
    (integral_congr_ae (.of_forall fun p => by
      rw [← inner_add_right, sub_add_cancel]
      by_cases hp : p ∈ S
      · rw [hVV' _ _ ((hw' p.1 p.2).2.2.1 hp).ge]
      · rw [hFS p hp, inner_zero_left, inner_zero_left])).trans (integral_add i1 i2)
  rw [e6]
  refine (abs_add_le _ _).trans ((add_le_add e4 e5).trans ?_)
  have hN : 0 ≤ pathMean e V + pathMean e (pathHessian he u 1 A φ V) :=
    add_nonneg (pathMean_nonneg _) (pathMean_nonneg _)
  replace e0 := e0.trans (mul_le_mul_of_nonneg_right (le_abs_self C₀) hN)
  have ha0 := pathMean_nonneg (e := e) fun t y =>
    V' t y - mode v e κ g ρ σ (normalField he u v σ d foot x) t y
  generalize pathMean e (fun t y =>
    V' t y - mode v e κ g ρ σ (normalField he u v σ d foot x) t y) = a at *
  generalize curveMean e σ d foot x = m at *
  generalize pathMean e V + pathMean e (pathHessian he u 1 A φ V) = N at *
  have k1 : a ≤ |C₀| * N / ρ := (le_div_iff₀' hρ0).2 (by linarith)
  have k2 : C₃ / ρ * m ≤ C₃ / ρ * (|C₀| * N) :=
    mul_le_mul_of_nonneg_left (by linarith [mul_nonneg hρ0.le ha0]) (by positivity)
  calc _ ≤ |C₁| * (|C₀| * N / ρ) + |D| * (|C₂| * (C₃ / ρ * (|C₀| * N))) := by
        refine add_le_add (mul_le_mul (e1.trans (le_abs_self C₁)) k1 ha0 (abs_nonneg _))
          (mul_le_mul_of_nonneg_left (mul_le_mul (e2.trans (le_abs_self C₂)) (e3.trans k2)
            (pathMean_nonneg _) (abs_nonneg _)) (abs_nonneg D))
    _ = _ := by ring

/-- **The mode of a spinor** depends on its values on the curve alone, up to an error that is small
for thin vortices. -/
theorem IsCurveSetting.exists_abs_integral_mode_sub_le (h : IsCurveSetting he u v Ω σ P B d foot R)
    (hσ : IsTransverseSection he u v σ) (hg : IsProfile κ g) (hκ : 0 < κ) {q : ℝ → Y → ℍ[ℝ]}
    (hq : IsTestField Ω q) (hqv : ∀ t y, imQ (v t y) * q t y = q t y * imQ (direction he u y)) :
    ∃ C : ℝ, ∀ (ρ : ℝ) (V : ℝ → Y → SpinorPair), 1 ≤ ρ → IsTestField univ V →
      |(∫ p : ℝ × Y, ⟪mode v e κ g ρ σ (normalField he u v σ d foot q) p.1 p.2, V p.1 p.2⟫
          ∂(volume.prod (frameVolume e))) -
        ∫ p : ℝ × Y, ⟪mode v e κ g ρ σ q p.1 p.2, V p.1 p.2⟫ ∂(volume.prod (frameVolume e))| ≤
          C / ρ * pathMean e V := by
  have hn := contMDiff_direction he u h.contMDiff_field h.field_ne_zero
  have hn1 (y : Y) := dotProduct_direction_self he u (h.field_ne_zero y)
  obtain ⟨C₁, hC₁, h1⟩ := exists_norm_spread_sub_le h hσ (hq.hasBoundedDerivs he)
  obtain ⟨b, C₂, hb, hC₂, h2⟩ := exists_norm_modeValue_le hg hκ
  obtain ⟨K, hK⟩ :=
    h.isNormalSection.exists_fieldBounds hn hn1 h.contMDiff h.exists_norm_pathDerivs_le
  have hQ : IsTestField (curveRegion σ d foot (tsupport fun p : ℝ × Y => q p.1 p.2))
      (spread σ d foot q) :=
    isTestField_spread_of_mem hn hn1 h.contMDiff h.dotProduct_self h.isNormalSection h.isRetraction
      h.exists_norm_le isClosed_closure hq.2.2 ⟨hq.1, hq.2.1, subset_univ _⟩
        fun t y _ h => subset_tsupport _ h
  obtain ⟨C, hC⟩ := h.isNormalSection.exists_pathMean_le_of_isCompact hn hn1 h.contMDiff
    h.dotProduct_self (hq.2.1.isCompact.union hQ.2.1.isCompact) (fun p hp h0 => by
      rcases hp with hp | hp
      · exact hq.2.2 hp
      · have h3 := hQ.2.2 hp (by rw [h0, norm_zero]; exact h.isRetraction.pos)
        rw [h.isRetraction.eq_self p h0] at h3
        exact hq.2.2 h3) (half_pos hb) (D := C₂ * (4 * K + 1) * C₁ * (2 / b)) (W := SpinorPair)
  refine ⟨C, fun ρ V hρ hV => ?_⟩
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  have m1 := (isTestField_mode hg hρ0 hn hn1 h.contMDiff h.dotProduct_self hσ.contMDiff hσ.imQ_mul
    (isTestField_normalField hn h.contMDiff hQ)).isCompactPath
  have m2 := (isTestField_mode hg hρ0 hn hn1 h.contMDiff h.dotProduct_self hσ.contMDiff hσ.imQ_mul
    hq).isCompactPath
  rw [← integral_sub (m1.integrable_inner he hV.isCompactPath)
    (m2.integrable_inner he hV.isCompactPath)]
  simp only [← inner_sub_left]
  refine ((m1.sub m2).abs_integral_inner_le he hV.isCompactPath).trans
    (mul_le_mul_of_nonneg_right ((le_div_iff₀' hρ0).2 ?_) (pathMean_nonneg V))
  refine le_of_eq_of_le ?_ (hC ρ hρ0 (fun t y => ρ • (mode v e κ g ρ σ
    (normalField he u v σ d foot q) t y - mode v e κ g ρ σ q t y)) (fun p hp => ?_) fun t y => ?_)
  · rw [pathMean_const_smul, abs_of_pos hρ0]
  · have h3 : q p.1 p.2 = 0 := image_eq_zero_of_notMem_tsupport (f := fun p : ℝ × Y => q p.1 p.2)
      fun h => hp (.inl h)
    have h4 : spread σ d foot q p.1 p.2 = 0 := image_eq_zero_of_notMem_tsupport
      (f := fun p : ℝ × Y => spread σ d foot q p.1 p.2) fun h => hp (.inr h)
    simp [mode, normalField, h3, h4, alphaPart, normalVector]
  · have h3 : normalField he u v σ d foot q t y - q t y =
        alphaPart (v t y) (direction he u y) (spread σ d foot q t y - q t y) := by
      have h4 : alphaMap (v t y) (direction he u y) (q t y) = q t y :=
        (isProj_alphaMap (h.dotProduct_self t y) (hn1 y)).map_id _ (hqv t y)
      rw [← alphaMap_apply, map_sub, h4]
      rfl
    have h4 : ‖normalField he u v σ d foot q t y - q t y‖ ≤ C₁ * ‖σ t y‖ := by
      rw [h3]
      exact (le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg _)).trans_eq
        (norm_sq_eq (h.dotProduct_self t y) (hn1 y)).symm) (norm_nonneg _)).trans (h1 t y)
    have h5 (a c : ℍ[ℝ]) : star (normalVector e σ t y a) * imQ (v t y) -
        star (normalVector e σ t y c) * imQ (v t y) =
          star (normalVector e σ t y (a - c)) * imQ (v t y) := by
      simp only [normalVector_eq_adjoint (t, y), map_sub, star_sub, sub_mul]
    have h6 := h2 ρ ‖σ t y‖ (star (normalVector e σ t y (normalField he u v σ d foot q t y -
      q t y)) * imQ (v t y)) (normalField he u v σ d foot q t y - q t y) hρ0.le (norm_nonneg _)
    rw [norm_mul, norm_star, norm_imQ (h.dotProduct_self t y), mul_one] at h6
    have h7 := (add_le_add_left (hK.norm_normalVector_le t y
      (normalField he u v σ d foot q t y - q t y)) _).trans_eq (add_one_mul _ _).symm
    have hK0 : 0 ≤ K := zero_le_one.trans hK.one_le
    rw [mode, mode, modeValue_sub, h5, norm_smul, Real.norm_of_nonneg hρ0.le, mul_assoc (b / 2)]
    calc _ ≤ ρ * (C₂ * ρ * Real.exp (-(b * (ρ * ‖σ t y‖))) * ((4 * K + 1) * (C₁ * ‖σ t y‖))) :=
          mul_le_mul_of_nonneg_left (h6.trans (mul_le_mul_of_nonneg_left (h7.trans
            (mul_le_mul_of_nonneg_left h4 (by positivity))) (by positivity))) hρ0.le
      _ = C₂ * (4 * K + 1) * C₁ * ρ * (ρ * ‖σ t y‖ * Real.exp (-(b * (ρ * ‖σ t y‖)))) := by ring
      _ ≤ C₂ * (4 * K + 1) * C₁ * ρ * (2 / b * Real.exp (-(b / 2 * (ρ * ‖σ t y‖)))) :=
          mul_le_mul_of_nonneg_left (mul_exp_neg_le hb _) (by positivity)
      _ = C₂ * (4 * K + 1) * C₁ * (2 / b) * (ρ * Real.exp (-(b / 2 * (ρ * ‖σ t y‖)))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity)

end SeibergWitten.VortexSurface
