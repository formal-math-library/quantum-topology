/-
Limits of normal sections of holomorphic curves at the ends of the product with the line.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.Ambient
import Canon.Lemmas.SeibergWitten.VortexSurface.FlowLine
import Canon.Lemmas.SeibergWitten.VortexSurface.SectionOfSpinor

/-!
# Limits of normal sections

A normal section of a holomorphic curve tends to a smooth section on the three-manifold at the ends
of the product. About the simple orbits at the end this limit has the length of the distance to the
orbit, up to terms of second order.

## Main results

* `SeibergWitten.VortexSurface.HasEnd.contMDiff`: the limit is smooth.
* `SeibergWitten.VortexSurface.IsNormalSection.exists_abs_norm_sub_le`: its length near an orbit.
-/

open Complex Filter Manifold MonopoleFloer SeibergWitten.VortexLine Set Topology
open scoped ContDiff Manifold Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}

section Limit

variable {x : Y → ℍ[ℝ]} {σ : ℝ → Y → ℍ[ℝ]}

omit [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] in
/-- The limit of a section with an end. -/
theorem HasEnd.tendsto (h : HasEnd e x σ) (y : Y) : Tendsto (fun s => σ s y) atTop (𝓝 (x y)) := by
  obtain ⟨δ, hδ, h⟩ := h
  obtain ⟨C, hC⟩ := h []
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => norm_nonneg _)
    ((eventually_ge_atTop 0).mono fun t ht => hC t ht y) ?_)
  simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_id.const_mul_atTop hδ)).const_mul C

include he in
/-- **The limit of a smooth section** with an end is smooth. -/
theorem HasEnd.contMDiff (h : HasEnd e x σ)
    (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ p.1 p.2) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ x := by
  have h' := h
  obtain ⟨δ, hδ, h⟩ := h
  obtain ⟨g, hg, hgσ⟩ := exists_tendsSmoothly he (f := σ) hσ hδ fun w => by
    obtain ⟨C, hC⟩ := h (w.map Fin.succ ++ [0])
    refine ⟨C, fun t ht y => ?_⟩
    have h1 := hC t ht y
    rw [pathDerivs_append, pathDerivs_map_succ] at h1
    simpa only [pathDerivs, pathDeriv_unit_zero, deriv_sub_const_fun] using h1
  convert hg using 1
  refine funext fun y => tendsto_nhds_unique (h'.tendsto y) (Metric.tendsto_nhds.2 fun ε hε => ?_)
  filter_upwards [hgσ [] ε hε] with t ht
  rw [dist_eq_norm]
  exact ht y

end Limit

variable {u : (y : Y) → TangentSpace (𝓡 3) y} {v b : Y → Fin 3 → ℝ} {Ω : Set (ℝ × Y)}
  {σ P B : ℝ → Y → ℍ[ℝ]} {x : Y → ℍ[ℝ]} {ς : ℝ}

/-- At the zeros of the limit the adjoint of the derivative is an isometry. -/
private theorem IsNormalSection.sum_inner_frameDeriv_sq
    (hσ : IsNormalSection he u (fun _ => v) Ω σ P B) (hς : ς ≠ 0)
    (hx : HasEnd e x fun s => σ (ς * s)) {y : Y} (hy : ∀ᶠ s in atTop, (ς * s, y) ∈ Ω)
    (h0 : x y = 0) {a : ℍ[ℝ]} (ha : imQ (v y) * a = a * imQ (direction he u y)) :
    ∑ j, ⟪frameDeriv e j x y, a⟫ ^ 2 = ‖a‖ ^ 2 := by
  have hσ' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ (ς * p.1) p.2 :=
    hσ.contMDiff.comp ((contMDiff_const.mul contMDiff_fst).prodMk contMDiff_snd)
  have hlim := hx.tendsSmoothly he (fun t => hσ'.comp (contMDiff_const.prodMk contMDiff_id))
    (hx.contMDiff (he := he) hσ')
  have h1 (j : Fin 3) : Tendsto (fun s => frameDeriv e j (σ (ς * s)) y) atTop
      (𝓝 (frameDeriv e j x y)) := Metric.tendsto_nhds.2 fun ε hε => by
    filter_upwards [hlim [j] ε hε] with t ht
    rw [dist_eq_norm]
    exact ht y
  have h2 : Tendsto (fun s => deriv (fun t => σ t y) (ς * s)) atTop (𝓝 0) := by
    obtain ⟨δ, hδ, h⟩ := hx
    obtain ⟨C, hC⟩ := h [0]
    have h3 : Tendsto (fun s => |ς|⁻¹ * (C * Real.exp (-(δ * s)))) atTop (𝓝 0) := by
      simpa using ((Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop hδ)).const_mul C).const_mul |ς|⁻¹
    refine squeeze_zero_norm' ((eventually_ge_atTop 0).mono fun t ht => ?_) h3
    have h4 : ‖deriv (fun s => σ (ς * s) y) t‖ ≤ C * Real.exp (-(δ * t)) := by
      simpa only [pathDerivs, pathDeriv_unit_zero, deriv_sub_const_fun] using hC t ht y
    rw [deriv_comp_mul_left ς (fun s => σ s y) t, norm_smul, Real.norm_eq_abs] at h4
    rwa [le_inv_mul_iff₀ (abs_pos.2 hς)]
  have h3 (t : ℝ) : ‖normalVector e σ t y a‖ ^ 2 = ⟪deriv (fun s => σ s y) t, a⟫ ^ 2 +
      ∑ j, ⟪frameDeriv e j (σ t) y, a⟫ ^ 2 := by
    have h4 := unitBasis.orthonormal.inner_sum (fun k => ⟪pathDeriv e σ t y (unit k), a⟫)
      (fun k => ⟪pathDeriv e σ t y (unit k), a⟫) Finset.univ
    simp only [unitBasis_apply] at h4
    rw [← real_inner_self_eq_norm_sq, normalVector, h4, Fin.sum_univ_succ]
    simp only [pathDeriv_unit_zero, pathDeriv_unit_succ, conj_trivial, ← sq]
  obtain ⟨C, hC⟩ := hσ.exists_normalVector_le
  have h4 : Tendsto (fun s => C * ‖σ (ς * s) y‖ ^ 2 * ‖a‖ ^ 2) atTop (𝓝 0) := by
    have h5 := (hx.tendsto y).norm
    rw [h0, norm_zero] at h5
    simpa using ((h5.pow 2).const_mul C).mul_const (‖a‖ ^ 2)
  have h5 : Tendsto (fun s => ‖normalVector e σ (ς * s) y a‖ ^ 2) atTop (𝓝 (‖a‖ ^ 2)) :=
    tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => norm_nonneg _)
      (hy.mono fun s hs => hC _ _ hs a ha) h4)
  simp only [h3] at h5
  refine tendsto_nhds_unique ?_ h5
  simpa using ((h2.inner (𝕜 := ℝ) (tendsto_const_nhds (x := a))).pow 2).add
    (tendsto_finsetSum _ fun j _ => ((h1 j).inner (𝕜 := ℝ) (tendsto_const_nhds (x := a))).pow 2)

/-- If the adjoint of a map of the plane is an isometry, then so is the map. -/
private theorem norm_smul_add_smul_eq {a b : ℂ} (h : ∀ w : ℂ, ⟪a, w⟫ ^ 2 + ⟪b, w⟫ ^ 2 = ‖w‖ ^ 2)
    (z : ℂ) : ‖z.re • a + z.im • b‖ = ‖z‖ := by
  have h1 := h 1
  have h2 := h I
  have h3 := h (1 + I)
  simp only [Complex.inner, Complex.sq_norm, normSq_apply, mul_re, conj_re, conj_im, one_re, one_im,
    I_re, I_im, add_re, add_im] at h1 h2 h3
  have h4 : a.re * a.im + b.re * b.im = 0 := by linear_combination (h3 - h1 - h2) / 2
  have h5 : a.im ^ 2 - b.re ^ 2 = 0 := by
    linear_combination -a.im ^ 2 * h1 + b.re ^ 2 * h2 + (a.re * a.im - b.re * b.im) * h4
  have h6 : (a.re * b.re + a.im * b.im) ^ 2 = 0 := by
    linear_combination -(a.re ^ 2 - b.im ^ 2) * h5 + (a.re * a.im + b.re * b.im) * h4
  have h7 := pow_eq_zero_iff two_ne_zero |>.1 h6
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  simp only [Complex.sq_norm, normSq_apply, add_re, add_im, real_smul, mul_re, mul_im, ofReal_re,
    ofReal_im]
  linear_combination z.re ^ 2 * (h1 + h5) + z.im ^ 2 * (h2 - h5) + 2 * z.re * z.im * h7

/-- **The limit of a normal section near a simple orbit** has the length of the distance to the
orbit. -/
theorem IsNormalSection.exists_abs_norm_sub_le {T : LinearTube e} (hT : T.IsAdapted he u v b)
    (hσ : IsNormalSection he u (fun _ => v) Ω σ P B) (hς : ς ≠ 0)
    (hx : HasEnd e x fun s => σ (ς * s)) (hΩ : ∀ t, ∀ᶠ s in atTop, (ς * s, T (t, 0)) ∈ Ω)
    (h0 : ∀ t, x (T (t, 0)) = 0) {η : ℝ} (hη : 0 < η) :
    ∃ d > 0, ∀ p : ℝ × ℂ, ‖p.2‖ < d → |‖x (T p)‖ - ‖p.2‖| ≤ η * ‖p.2‖ := by
  have hσ' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ (ς * p.1) p.2 :=
    hσ.contMDiff.comp ((contMDiff_const.mul contMDiff_fst).prodMk contMDiff_snd)
  have hxs := hx.contMDiff (he := he) hσ'
  have hr (t : ℝ) : ‖((t, 0) : ℝ × ℂ).2‖ < T.radius := by simpa using T.radius_pos
  have hV {p : ℝ × ℂ} (hp : ‖p.2‖ < T.radius) : ‖firstValue (x (T p))‖ = ‖x (T p)‖ := by
    have h1 : imQ (v (T p)) * x (T p) = x (T p) * imQ (direction he u (T p)) :=
      tendsto_nhds_unique ((hx.tendsto (T p)).const_mul _) (by
        simpa only [hσ.imQ_mul] using (hx.tendsto (T p)).mul_const (imQ (direction he u (T p))))
    rw [hT.field_eq p hp, hT.direction_eq p hp] at h1
    rw [← norm_orbitSpinor, orbitSpinor_firstValue h1]
  -- near a point of the orbit
  have key (t : ℝ) : ∀ᶠ p in 𝓝 (t, (0 : ℂ)), |‖firstValue (x (T p))‖ - ‖p.2‖| ≤ η * ‖p.2‖ := by
    have h1 : ContDiffAt ℝ ∞ (fun p => firstValue (x (T p))) (t, 0) :=
      firstValue.contDiff.contDiffAt.comp (t, (0 : ℂ))
        ((hxs.contMDiffAt.comp (t, (0 : ℂ)) (LinearTube.contMDiffAt (hr t))).contDiffAt)
    have h2 := h1.hasStrictFDerivAt (by simp)
    set M := fderiv ℝ (fun p => firstValue (x (T p))) (t, (0 : ℂ)) with hM
    have h3 (j : Fin 3) (w : ℂ) :
        ⟪frameDeriv e j x (T (t, 0)), orbitSpinor w⟫ = ⟪M (T.field j (t, 0)), w⟫ := by
      have h4 := (hxs.contMDiffAt.comp (t, (0 : ℂ))
        (LinearTube.contMDiffAt (hr t))).contDiffAt.differentiableAt (by simp)
      have h5 : M = firstValue ∘L fderiv ℝ (fun p => x (T p)) (t, (0 : ℂ)) :=
        (firstValue.hasFDerivAt.comp (t, (0 : ℂ)) h4.hasFDerivAt).fderiv
      rw [LinearTube.frameDeriv_apply (hxs.mdifferentiableAt (by simp)) (hr t), h5,
        ContinuousLinearMap.comp_apply, Quaternion.inner_def, Complex.inner, firstValue_apply]
      have h6 : (orbitSpinor w).re = 0 ∧ (orbitSpinor w).imI = 0 ∧ (orbitSpinor w).imJ = w.re ∧
        (orbitSpinor w).imK = -w.im := ⟨rfl, rfl, rfl, rfl⟩
      simp [h6]
      ring
    have h4 : M (1, 0) = 0 := by
      have h5 := h2.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk
        (hasDerivAt_const t (0 : ℂ)))
      refine h5.unique ((hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq (.of_forall fun s => ?_))
      simp [h0]
    have h5 (w : ℂ) : ⟪M (0, 1), w⟫ ^ 2 + ⟪M (0, I), w⟫ ^ 2 = ‖w‖ ^ 2 := by
      have h6 := hσ.sum_inner_frameDeriv_sq hς hx (hΩ t) (h0 t) (a := orbitSpinor w) (by
        rw [hT.field_eq _ (hr t), hT.direction_eq _ (hr t), imQ_mul_orbitSpinor])
      rw [Fin.sum_univ_three, h3, h3, h3, norm_orbitSpinor] at h6
      simpa [LinearTube.field, flow, h4] using h6
    have h6 (z : ℂ) : ‖M (0, z)‖ = ‖z‖ := by
      rw [← norm_smul_add_smul_eq h5 z, ← map_smul, ← map_smul, ← map_add]
      congr 2
      simp [re_add_im]
    have h7 : Tendsto (fun p : ℝ × ℂ => (p, (p.1, (0 : ℂ)))) (𝓝 (t, 0)) (𝓝 ((t, 0), (t, 0))) :=
      (show Continuous fun p : ℝ × ℂ => (p, (p.1, (0 : ℂ))) by fun_prop).tendsto' _ _ rfl
    filter_upwards [h7.eventually (h2.isLittleO.def hη)] with p hp
    have h8 : p - (p.1, 0) = (0, p.2) := by ext <;> simp
    simp only [h0, map_zero, sub_zero, h8, Prod.norm_mk, norm_zero, norm_nonneg,
      sup_of_le_right] at hp
    rw [← h6 p.2] at hp ⊢
    exact (abs_norm_sub_norm_le _ _).trans hp
  have h1 := (isCompact_Icc (a := 0) (b := T.period)).eventually_forall_of_forall_eventually
    (P := fun z t => |‖firstValue (x (T (t, z)))‖ - ‖z‖| ≤ η * ‖z‖) fun t _ =>
      (continuous_swap.tendsto ((0 : ℂ), t)).eventually (key t)
  obtain ⟨d, hd, h2⟩ := Metric.eventually_nhds_iff.1 h1
  refine ⟨min d T.radius, lt_min hd T.radius_pos, fun p hp => ?_⟩
  obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ico T.period_pos p.1 0
  have hp' := hp.trans_le (min_le_right _ _)
  have h3 : T (p.1 + k • T.period, p.2) = T p :=
    (T.eq_iff (p.1 + k • T.period, p.2) p hp' hp').2 ⟨rfl, -k, by simp⟩
  rw [← hV hp', ← h3]
  exact h2 (by simpa using hp.trans_le (min_le_left _ _)) _ ⟨hk.1, by simpa using hk.2.le⟩

end SeibergWitten.VortexSurface
