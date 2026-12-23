/-
Zeros of functions and sections near the zeros of their limits.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.EndSection
import Canon.Lemmas.SeibergWitten.VortexSurface.SteadyEnds

/-!
# Zeros persist

If functions on a closed three-manifold are small at a point and their norm has a large derivative
where they are small, then they have zeros near this point. This is used for sections that come to
rest, near the transverse zeros of their limits.

## Main results

* `SeibergWitten.VortexSurface.eventually_exists_eq_zero`: the zeros.
* `SeibergWitten.VortexSurface.IsSteady.exists_hasEnd_mul`: the limits of sections that come to
  rest.
-/

open Filter Manifold MonopoleFloer FurtherProofs.MonopoleKnot Set Topology
open scoped ContDiff Manifold Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {σ : ℝ → Y → ℍ[ℝ]} {s : Y → ℍ[ℝ]} {ς : ℝ}

/-- Sections tend to their limits uniformly. -/
theorem HasEnd.tendstoUniformly (hs : HasEnd e s σ) : TendstoUniformly σ s atTop := by
  obtain ⟨δ, hδ, h⟩ := hs
  obtain ⟨C, hC⟩ := h []
  have h1 : Tendsto (fun t => C * Real.exp (-(δ * t))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop hδ)).const_mul C
  refine Metric.tendstoUniformly_iff.2 fun ε hε => ?_
  filter_upwards [h1.eventually_lt_const hε, eventually_ge_atTop 0] with t ht ht' y
  rw [dist_comm, dist_eq_norm]
  exact (hC t ht' y).trans_lt ht

variable [IsManifold (𝓡 3) ∞ Y] {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}

include he

/-- Sections that come to rest have limits at both ends. -/
theorem IsSteady.exists_hasEnd_mul [CompactSpace Y] (h : IsSteady e σ) (hς : ς = 1 ∨ ς = -1) :
    ∃ s, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ s ∧ HasEnd e s fun t => σ (ς * t) := by
  obtain ⟨x, x', hx, hx'⟩ := h.exists_hasEnd he
  suffices H : ∃ s, HasEnd e s fun t => σ (ς * t) by
    obtain ⟨s, hs⟩ := H
    exact ⟨s, hs.contMDiff (he := he) (h.contMDiff.comp
      ((contMDiff_const.mul contMDiff_fst).prodMk contMDiff_snd)), hs⟩
  rcases hς with rfl | rfl
  · exact ⟨x', by simpa using hx'⟩
  · exact ⟨x, by simpa using hx⟩

/-- At a minimum of the norm and a function `ψ` their derivatives are opposite. -/
private theorem inner_frameDeriv_eq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {f : Y → V} {ψ : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ f) (hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ ψ)
    {y : Y} (hy : ∀ z, ‖f y‖ + ψ y ≤ ‖f z‖ + ψ z) (h0 : f y ≠ 0) (j : Fin 3) :
    ⟪frameDeriv e j f y, f y⟫ = -(‖f y‖ * frameDeriv e j ψ y) := by
  let a : Y → ℝ := fun z => ‖f y‖ + ψ y + -ψ z
  have hay : a y = ‖f y‖ := by simp [a]
  have ha : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ a := contMDiff_const.add hψ.neg
  have hB (v w : V) : (-innerSL ℝ) v w = -⟪v, w⟫ := rfl
  have h1 : IsLocalMax (fun z => a z * a z + (-innerSL ℝ) (f z) (f z)) y := by
    filter_upwards [ha.continuous.continuousAt.eventually_const_lt
      (hay.symm ▸ norm_pos_iff.2 h0 : (0 : ℝ) < a y)] with z hz
    have h2 : a z ≤ ‖f z‖ := by
      simp only [a]
      linarith [hy z]
    simp only [hay, hB, real_inner_self_eq_norm_mul_norm]
    nlinarith
  have hd := hf.mdifferentiableAt (by simp) (x := y)
  have h2 : frameDeriv e j (fun z => a z * a z + (-innerSL ℝ) (f z) (f z)) y = 0 :=
    (frameDeriv_frameDeriv_nonpos (contMDiff_totalSpace_of_isLocalFrameOn he j y)
      ((ha.mul ha).add (contMDiff_bilin (-innerSL ℝ) hf hf) y) h1).1
  have h3 : frameDeriv e j a y = -frameDeriv e j ψ y := by
    refine (frameDeriv_fun_add e j mdifferentiableAt_const
      (hψ.neg.mdifferentiableAt (by simp))).trans ?_
    rw [frameDeriv_fun_const, zero_add]
    exact frameDeriv_clm_apply e j (-ContinuousLinearMap.id ℝ ℝ) (hψ.mdifferentiableAt (by simp))
  rw [frameDeriv_fun_add e j (f := fun z => a z * a z) ((ha.mul ha).mdifferentiableAt (by simp))
    ((contMDiff_bilin (-innerSL ℝ) hf hf).mdifferentiableAt (by simp)),
    frameDeriv_fun_mul e j (ha.mdifferentiableAt (by simp)) (ha.mdifferentiableAt (by simp)),
    frameDeriv_fun_bilin e j _ hd hd, h3, hay, hB, hB, real_inner_comm (frameDeriv e j f y)] at h2
  linarith

/-- **Functions that are small at a point have zeros near it** if their norm has a large derivative
where they are small. -/
theorem eventually_exists_eq_zero [CompactSpace Y] [T2Space Y] {ι V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {l : Filter ι} {f : ι → Y → V} {y₀ : Y} {O : Set Y} {c : ℝ}
    (hf : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ (f i)) (h0 : Tendsto (f · y₀) l (𝓝 0)) (hO : O ∈ 𝓝 y₀)
    (hc : 0 < c) (h : ∀ᶠ i in l, ∀ y ∈ O, ‖f i y‖ < c →
      c * ‖f i y‖ ≤ ∑ j, |⟪frameDeriv e j (f i) y, f i y⟫|) : ∀ᶠ i in l, ∃ y ∈ O, f i y = 0 := by
  -- a smooth function that vanishes at the point and is one away from it
  obtain ⟨ψ, hψ0, hψ1, hψI⟩ := exists_contMDiffMap_zero_one_of_isClosed (𝓡 3) (n := ⊤)
    (isClosed_singleton (x := y₀)) (isOpen_interior (s := O)).isClosed_compl
      (disjoint_singleton_left.2 (not_not.2 (mem_interior_iff_mem_nhds.2 hO)))
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn (f := fun y =>
    ∑ j, |frameDeriv e j ψ y|) (continuous_finsetSum _ fun j _ => (contMDiff_frameDeriv
      (contMDiff_totalSpace_of_isLocalFrameOn he j) ψ.contMDiff).continuous.abs).continuousOn
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB y₀ trivial)
  set ε : ℝ := c / (B + 1)
  have hε : 0 < ε := by positivity
  have hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => ε * ψ y := contMDiff_const.mul ψ.contMDiff
  have h0' := h0.norm
  rw [norm_zero] at h0'
  filter_upwards [h, h0'.eventually_lt_const (lt_min hc hε)] with i hi h1
  obtain ⟨h1, h2⟩ := lt_min_iff.1 h1
  -- the minimum of the norm and a small multiple of this function
  obtain ⟨y, -, hy⟩ := isCompact_univ.exists_isMinOn ⟨y₀, trivial⟩
    (((hf i).continuous.norm.add hψ.continuous).continuousOn (s := univ))
  have h3 : ‖f i y‖ + ε * ψ y ≤ ‖f i y₀‖ := by simpa [hψ0 rfl] using hy (mem_univ y₀)
  have hyO : y ∈ O := by
    by_contra hyO
    have h4 : ψ y = 1 := hψ1 fun h => hyO (interior_subset h)
    rw [h4, mul_one] at h3
    linarith [norm_nonneg (f i y)]
  refine ⟨y, hyO, by_contra fun hne => ?_⟩
  have h4 (j : Fin 3) : |⟪frameDeriv e j (f i) y, f i y⟫| =
      ‖f i y‖ * ε * |frameDeriv e j ψ y| := by
    rw [inner_frameDeriv_eq (he := he) (hf i) hψ (fun z => hy (mem_univ z)) hne, abs_neg, abs_mul,
      abs_norm, mul_assoc, ← abs_of_pos hε, ← abs_mul, abs_of_pos hε]
    exact congrArg (fun r => ‖f i y‖ * |r|) (frameDeriv_clm_apply e j
      (ε • ContinuousLinearMap.id ℝ ℝ) (ψ.contMDiff.mdifferentiableAt (by simp)))
  have h5 := hi y hyO (by nlinarith [(hψI y).1])
  simp only [h4, ← Finset.mul_sum] at h5
  have h6 : ∑ j, |frameDeriv e j ψ y| ≤ B := (le_abs_self _).trans (hB y trivial)
  have h7 : ε * (B + 1) = c := div_mul_cancel₀ _ (by positivity)
  have h8 := mul_pos (norm_pos_iff.2 hne) hε
  nlinarith [mul_le_mul_of_nonneg_left h6 h8.le]

end SeibergWitten.VortexSurface
