/-
Integrals over late slices of functions that decay away from the zeros of a section.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.CompactMean
import Canon.Lemmas.SeibergWitten.VortexSurface.TransverseSection
import Canon.Lemmas.SeibergWitten.VortexSurface.UniformZeros

/-!
# A vortex is thin at late times

A section `σ` over `ℝ × Y` comes to rest at both ends, and its zeros are uniformly transverse. So at
late times they are near closed curves in `Y`, and a function that decays like `exp (-c ρ |σ|)` has
an integral of the size `ρ⁻²` over `Y`.

## Main result

* `SeibergWitten.VortexSurface.IsTransverseSection.exists_integral_exp_le`
-/

open Filter Manifold MeasureTheory Module MonopoleFloer FurtherProofs.MonopoleKnot Set
open SeibergWitten.LargeField
open scoped ContDiff ENNReal Manifold Matrix Quaternion RealInnerProductSpace Topology

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {σ : ℝ → Y → ℍ[ℝ]}
  {v₁ : Y → Fin 3 → ℝ} {x : Y → ℍ[ℝ]}

omit [T2Space Y] in
/-- The zeros of the limit of a section are transverse, if those of the section are uniformly so. -/
private theorem HasEnd.eq_zero_of_normalVector (hx : HasEnd e x σ)
    (hσ : IsTransverseSection he u v σ) {y : Y}
    (hn : direction he u y ⬝ᵥ direction he u y = 1) (hv1 : ∀ t, v t y ⬝ᵥ v t y = 1)
    (hv : Tendsto (fun t => v t y) atTop (𝓝 (v₁ y))) (h0 : x y = 0) {w : ℍ[ℝ]}
    (hw : imQ (v₁ y) * w = w * imQ (direction he u y))
    (h : normalVector e (fun _ => x) 0 y w = 0) : w = 0 := by
  obtain ⟨c, hc, h1⟩ := hσ.exists_le
  have hx' := hx.contMDiff (he := he) hσ.contMDiff
  have hv' : v₁ y ⬝ᵥ v₁ y = 1 := tendsto_nhds_unique
    (((continuous_id.dotProduct continuous_id).tendsto (v₁ y)).comp hv)
      (tendsto_const_nhds.congr fun t => (hv1 t).symm)
  have h2 : Tendsto (fun t => alphaPart (v t y) (direction he u y) w) atTop (𝓝 w) := by
    have h3 : Continuous fun a : Fin 3 → ℝ => alphaPart a (direction he u y) w := by
      have h4 : Continuous imQ := imQCLM.continuous
      unfold alphaPart
      fun_prop
    have h4 := (h3.tendsto (v₁ y)).comp hv
    rwa [show alphaPart (v₁ y) (direction he u y) w = w from
      (isProj_alphaMap hv' hn).map_id w hw] at h4
  have h3 := (hx.tendsto_normalVector (he := he) hσ.contMDiff hx' tendsto_id
    tendsto_const_nhds h2 (y := fun _ => y)).norm
  rw [h, norm_zero] at h3
  have h4 := (hx.tendsto y).norm
  rw [h0, norm_zero] at h4
  have h5 := le_of_tendsto_of_tendsto (h2.norm.const_mul c) h3 (by
    filter_upwards [h4.eventually_lt_const hc] with t ht
    exact h1 t y ht _ (imQ_mul_alphaPart (hv1 t) hn))
  rw [← norm_le_zero_iff]
  exact nonpos_of_mul_nonpos_right h5 hc

variable [MeasurableSpace Y] [BorelSpace Y]

/-- The volume near the zeros of the limit of a section. -/
private theorem HasEnd.exists_measureReal_le (hx : HasEnd e x σ)
    (hσ : IsTransverseSection he u v σ) (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) (hv : ∀ y, Tendsto (fun t => v t y) atTop (𝓝 (v₁ y))) :
    ∃ C, 0 ≤ C ∧ ∀ r, 0 ≤ r → (frameVolume e).real {y | ‖x y‖ ≤ r} ≤ C * r ^ 2 := by
  have := isFiniteMeasure_frameVolume he
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) Y
  have hx' := hx.contMDiff (he := he) hσ.contMDiff
  have h1 := exists_measureReal_le_of_isCompact (μ := frameVolume e) (s := fun y => ‖x y‖)
    isCompact_univ fun y _ => ?_
  · simpa using h1
  by_cases h0 : x y = 0
  · have hv' : v₁ y ⬝ᵥ v₁ y = 1 := tendsto_nhds_unique
      (((continuous_id.dotProduct continuous_id).tendsto (v₁ y)).comp (hv y))
        (tendsto_const_nhds.congr fun t => (hv1 t y).symm)
    set L : ℍ[ℝ] →L[ℝ] lineSpace (v₁ y) (direction he u y) :=
      (alphaMap (v₁ y) (direction he u y)).codRestrict _ (isProj_alphaMap hv' (hn1 y)).map_mem
    have h2 : ContMDiff (𝓡 3) 𝓘(ℝ, lineSpace (v₁ y) (direction he u y)) ∞ fun z => L (x z) :=
      L.contMDiff.comp hx'
    let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] lineSpace (v₁ y) (direction he u y) :=
      mfderiv (𝓡 3) 𝓘(ℝ, lineSpace (v₁ y) (direction he u y)) (fun z => L (x z)) y
    have hs : Function.Surjective D := by
      have h3 : LinearMap.range (D : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ]
          lineSpace (v₁ y) (direction he u y)) = ⊤ := by
        rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
        intro a ha
        have h3 (k : Fin 3) : ⟪frameDeriv e k x y, (a : ℍ[ℝ])⟫ = 0 := by
          have h4 : D (e k y) = L (frameDeriv e k x y) :=
            congrArg (fun D : EuclideanSpace ℝ (Fin 3) →L[ℝ] lineSpace (v₁ y) (direction he u y) =>
              D (e k y)) (L.hasMFDerivAt.comp y
                (hx'.mdifferentiableAt (by simp) (x := y)).hasMFDerivAt).mfderiv
          have h5 : ⟪D (e k y), a⟫ = 0 := (Submodule.mem_orthogonal _ _).1 ha _ ⟨e k y, rfl⟩
          have h6 := inner_alphaMap (v₁ y) (direction he u y) (frameDeriv e k x y) a
          rw [show alphaMap (v₁ y) (direction he u y) (a : ℍ[ℝ]) = a from
            (isProj_alphaMap hv' (hn1 y)).map_id _ a.2] at h6
          rw [h4] at h5
          exact h6.symm.trans h5
        refine Subtype.ext (hx.eq_zero_of_normalVector (w := (a : ℍ[ℝ])) hσ (hn1 y)
          (fun t => hv1 t y) (hv y) h0 a.2 ?_)
        simp [normalVector, Fin.sum_univ_succ (n := 3), pathDeriv_unit_zero, pathDeriv_unit_succ,
          h3]
      exact LinearMap.range_eq_top.1 h3
    obtain ⟨U, hU, C, r₀, hr₀, h3⟩ := exists_frameVolume_tube_le he h2 (by rw [h0, map_zero])
      (p := y) hs
    refine ⟨U, hU, C, r₀, C.coe_nonneg, hr₀, fun r hr hrr => ?_⟩
    have h4 := h3 r hr hrr
    rw [finrank_lineSpace hv' (hn1 y)] at h4
    rw [ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal]
    refine (measure_mono ?_).trans h4
    refine fun q hq => ⟨hq.1, le_trans ?_ hq.2⟩
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [norm_sq_eq (φ := x q) hv' (hn1 y)]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · have h2 := norm_pos_iff.2 h0
    refine ⟨_, (hx'.continuous.norm.tendsto y).eventually_const_lt (half_lt_self h2), 0,
      ‖x y‖ / 2, le_rfl, half_pos h2, fun r _ hr => ?_⟩
    rw [zero_mul, ENNReal.ofReal_zero, nonpos_iff_eq_zero]
    refine measure_mono_null (t := ∅) (fun q hq => ?_) measure_empty
    exact absurd hq.1 (not_lt.2 (hq.2.trans hr))

/-- Integrals over late slices at one end. -/
private theorem HasEnd.exists_integral_exp_le (hx : HasEnd e x σ)
    (hσ : IsTransverseSection he u v σ) (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) {q : Y → ℍ[ℝ]} (hv : HasEnd e q fun t y => imQ (v t y))
    {c : ℝ} (hc : 0 < c) : ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ ∀ ρ t, 0 < ρ → 0 ≤ t →
      ρ ≤ Real.exp (δ * t) → ∫ y, Real.exp (-(c * ρ * ‖σ t y‖)) ∂frameVolume e ≤ C / ρ ^ 2 := by
  have := isFiniteMeasure_frameVolume he
  obtain ⟨C, hC0, hC⟩ := hx.exists_measureReal_le hσ hn1 hv1
    (v₁ := fun y => ![(q y).imI, (q y).imJ, (q y).imK]) fun y => tendsto_pi_nhds.2 fun k => by
      have h := hv.tendsto y
      fin_cases k
      · exact (Quaternion.continuous_imI.tendsto _).comp h
      · exact (Quaternion.continuous_imJ.tendsto _).comp h
      · exact (Quaternion.continuous_imK.tendsto _).comp h
  have hx' := (hx.contMDiff (he := he) hσ.contMDiff).continuous
  obtain ⟨δ, hδ, h⟩ := hx
  obtain ⟨D, hD⟩ := h []
  refine ⟨Real.exp (c * |D|) * (2 * C / c ^ 2), δ, by positivity, hδ, fun ρ t hρ ht hρt => ?_⟩
  have h1 (y : Y) : Real.exp (-(c * ρ * ‖σ t y‖)) ≤
      Real.exp (c * |D|) * Real.exp (-(c * ρ * ‖x y‖)) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    have h2 : ρ * ‖σ t y - x y‖ ≤ |D| := by
      have h3 := mul_le_mul_of_nonneg_left ((hD t ht y).trans (mul_le_mul_of_nonneg_right
        (le_abs_self D) (Real.exp_pos _).le)) hρ.le
      refine h3.trans ?_
      rw [mul_left_comm]
      refine mul_le_of_le_one_right (abs_nonneg D) ?_
      refine (mul_le_mul_of_nonneg_right hρt (Real.exp_pos _).le).trans_eq ?_
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h3 := norm_sub_norm_le (x y) (σ t y)
    rw [norm_sub_rev] at h3
    have h4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hρ.le) hc.le
    have h5 := mul_le_mul_of_nonneg_left h2 hc.le
    linarith
  have h2 := integral_exp_neg_le (μ := frameVolume e) (s := fun y => ‖x y‖) hx'.norm.measurable
    (fun _ => norm_nonneg _) (mul_pos hc hρ) (C := C) fun r hr =>
      (measureReal_mono (fun y (hy : ‖x y‖ < r) => hy.le) (measure_ne_top _ _)).trans (hC r hr.le)
  refine (integral_mono_of_nonneg (.of_forall fun _ => (Real.exp_pos _).le) ?_
    (.of_forall h1)).trans ?_
  · exact .const_mul (Continuous.integrable_of_hasCompactSupport (by fun_prop)
      (.of_compactSpace _)) _
  · rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le).trans_eq ?_
    field_simp

/-- **The integral over a late slice** of a function that decays away from the zeros. -/
theorem IsTransverseSection.exists_integral_exp_le (hσ : IsTransverseSection he u v σ)
    (hs : IsSteady e σ) (hv : IsSteady e v) (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) {c : ℝ} (hc : 0 < c) : ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ ∀ ρ t,
      0 < ρ → ρ ≤ Real.exp (δ * |t|) →
        ∫ y, Real.exp (-(c * ρ * ‖σ t y‖)) ∂frameVolume e ≤ C / ρ ^ 2 := by
  obtain ⟨x, x', hx, hx'⟩ := hs.exists_hasEnd he
  obtain ⟨q, q', hq, hq'⟩ := (hv.clm he imQCLM).exists_hasEnd he
  have hσ' : IsTransverseSection he u (fun t => v (-t)) fun t => σ (-t) := by
    refine ⟨hσ.contMDiff.comp (contMDiff_fst.neg.prodMk contMDiff_snd), fun l => ?_,
      fun t => hσ.imQ_mul (-t), ?_⟩
    · obtain ⟨C, hC⟩ := hσ.exists_norm_le l
      exact ⟨C, fun t y => (norm_pathDerivs_neg_time he hσ.contMDiff l t y).trans_le (hC (-t) y)⟩
    · obtain ⟨c, hc, h⟩ := hσ.exists_le
      exact ⟨c, hc, fun t y hy w hw => by
        rw [norm_normalVector_neg_time]
        exact h (-t) y hy w hw⟩
  obtain ⟨C, δ, hC, hδ, h⟩ := hx.exists_integral_exp_le hσ' hn1 (fun t => hv1 (-t)) hq hc
  obtain ⟨C', δ', hC', hδ', h'⟩ := hx'.exists_integral_exp_le hσ hn1 hv1 hq' hc
  refine ⟨max C C', min δ δ', le_max_of_le_left hC, lt_min hδ hδ', fun ρ t hρ hρt => ?_⟩
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht] at hρt
    refine (h' ρ t hρ ht (hρt.trans (by gcongr; exact min_le_right _ _))).trans ?_
    gcongr
    exact le_max_right _ _
  · rw [abs_of_nonpos ht] at hρt
    have h1 := h ρ (-t) hρ (neg_nonneg.2 ht) (hρt.trans (by
      have := neg_nonneg.2 ht
      gcongr
      exact min_le_left _ _))
    rw [neg_neg] at h1
    refine h1.trans ?_
    gcongr
    exact le_max_left _ _

end SeibergWitten.VortexSurface
