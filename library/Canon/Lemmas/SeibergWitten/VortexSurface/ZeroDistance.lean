/-
The distance of a point from the zeros of a section.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.FieldBounds
import Canon.Lemmas.SeibergWitten.VortexSurface.NormalDiscs
import Canon.Lemmas.SeibergWitten.VortexSurface.PathDeriv
import Canon.Lemmas.SeibergWitten.VortexSurface.PathDerivs
import Canon.Lemmas.SeibergWitten.VortexSurface.PathIntegral

/-!
# The distance from the zeros

Consider a section over the product of the line with a closed three-manifold. If its norm changes
fast where it is small, then the points where it is small are near its zeros.

## Main result

* `SeibergWitten.VortexSurface.exists_dist_le_mul_norm`
-/

open Filter Manifold Set Topology
open scoped ContDiff Manifold Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {σ : ℝ → Y → ℍ[ℝ]}

omit [IsManifold (𝓡 3) ∞ Y] in
/-- A curve with a given velocity. -/
private theorem exists_curve {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : ℝ → Y → W}
    {p : ℝ × Y} (hf : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) (fun q : ℝ × Y => f q.1 q.2) p)
    (h : ℍ[ℝ]) : ∃ γ : ℝ → ℝ × Y, Tendsto γ (𝓝 0) (𝓝 p) ∧ γ 0 = p ∧
      HasDerivAt (fun s => f (γ s).1 (γ s).2) (pathDeriv e f p.1 p.2 h) 0 := by
  let v : ℝ × EuclideanSpace ℝ (Fin 3) := tangentVector e p h
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = extChartAt (𝓘(ℝ, ℝ).prod (𝓡 3)) p := ⟨_, rfl⟩
  have h0 : φ.symm (φ p) = p := hφ ▸ extChartAt_to_inv p
  have h1 : Tendsto (fun s : ℝ => φ p + s • v) (𝓝 0) (𝓝 (φ p)) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  refine ⟨fun s => φ.symm (φ p + s • v), ?_, by simpa using h0, ?_⟩
  · have h2 : ContinuousAt φ.symm (φ p) := hφ ▸ continuousAt_extChartAt_symm p
    rw [ContinuousAt, h0] at h2
    exact h2.comp h1
  · obtain ⟨L, hL⟩ : ∃ L : ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] W,
        HasMFDerivAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) (fun q : ℝ × Y => f q.1 q.2) p L :=
      ⟨_, hf.hasMFDerivAt⟩
    have h2 : HasFDerivWithinAt (fun x => f (φ.symm x).1 (φ.symm x).2) L
        (range (𝓘(ℝ, ℝ).prod (𝓡 3))) (φ p) := by
      rw [hφ]
      exact hL.2
    rw [ModelWithCorners.Boundaryless.range_eq_univ, hasFDerivWithinAt_univ] at h2
    have h3 := HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => φ p + s • v) (0 : ℝ)
      (by simpa using h2) (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (φ p))
    exact h3.congr_deriv (by rw [pathDeriv_eq_mfderiv hL, one_smul])

omit [IsManifold (𝓡 3) ∞ Y] in
/-- **A step towards the zeros** along which the norm of `f` falls faster than `g` changes. -/
private theorem frequently_norm_lt {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {f : ℝ → Y → V} {g : ℝ → Y → W} {p : ℝ × Y}
    (hf : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, V) (fun q : ℝ × Y => f q.1 q.2) p)
    (hg : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) (fun q : ℝ × Y => g q.1 q.2) p)
    (h0 : f p.1 p.2 ≠ 0) {h : ℍ[ℝ]} {C : ℝ} (hC : 0 < C)
    (hlt : ‖pathDeriv e g p.1 p.2 h‖ * ‖f p.1 p.2‖ <
      -(C * ⟪f p.1 p.2, pathDeriv e f p.1 p.2 h⟫)) :
    ∃ᶠ q in 𝓝 p, ‖f q.1 q.2‖ < ‖f p.1 p.2‖ ∧
      ‖g q.1 q.2 - g p.1 p.2‖ ≤ C * (‖f p.1 p.2‖ - ‖f q.1 q.2‖) := by
  obtain ⟨γ, hγ, rfl, h1⟩ := exists_curve (e := e) (f := fun t y => (f t y, g t y))
    (hf.prodMk_space hg) h
  rw [pathDeriv_prodMk hf hg] at h1
  have h2 : HasDerivAt (fun s => f (γ s).1 (γ s).2) (pathDeriv e f (γ 0).1 (γ 0).2 h) 0 :=
    (ContinuousLinearMap.fst ℝ V W).hasFDerivAt.comp_hasDerivAt 0 h1
  have h3 : HasDerivAt (fun s => g (γ s).1 (γ s).2) (pathDeriv e g (γ 0).1 (γ 0).2 h) 0 :=
    (ContinuousLinearMap.snd ℝ V W).hasFDerivAt.comp_hasDerivAt 0 h1
  have hf0 := norm_pos_iff.2 h0
  have h4 := (h2.norm_sq.sqrt (pow_ne_zero 2 hf0.ne')).tendsto_slope_zero_right.const_mul (-C)
  simp only [Real.sqrt_sq (norm_nonneg _), zero_add, smul_eq_mul] at h4
  have h5 := h3.tendsto_slope_zero_right.norm
  simp only [zero_add] at h5
  have h6 := h5.eventually_lt h4 (by
    rw [← lt_div_iff₀ hf0] at hlt
    refine hlt.trans_eq ?_
    field_simp)
  refine (hγ.mono_left (nhdsWithin_le_nhds (s := Ioi 0))).frequently
    ((h6.and self_mem_nhdsWithin).frequently.mono fun s hs => ?_)
  obtain ⟨h7, hs0⟩ := hs
  replace hs0 : 0 < s := hs0
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hs0.le, mul_left_comm, inv_mul_eq_div,
    inv_mul_eq_div, div_lt_div_iff_of_pos_right hs0] at h7
  constructor
  · by_contra! h8
    nlinarith [norm_nonneg (g (γ s).1 (γ s).2 - g (γ 0).1 (γ 0).2),
      mul_nonneg hC.le (sub_nonneg.2 h8)]
  · linarith

include he in
/-- **The distance from the zeros** of a section is bounded by its norm, if this changes fast where
the section is small. -/
theorem exists_dist_le_mul_norm [T2Space Y] [CompactSpace Y]
    (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ p.1 p.2)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {κ : Y → E}
    (hκ : ContMDiff (𝓡 3) 𝓘(ℝ, E) ∞ κ) {A K : Set Y} (hA : IsClosed A) (hAK : A ⊆ interior K)
    {c : ℝ} (hc : 0 < c) (h : ∀ t, ∀ y ∈ K, ‖σ t y‖ < c →
      c * ‖σ t y‖ ≤ ‖normalVector e σ t y (σ t y)‖) : ∃ C : ℝ, 1 ≤ C ∧ ∀ t, ∀ y ∈ A,
        C * ‖σ t y‖ < 1 → ∃ q : ℝ × Y, q.2 ∈ K ∧ σ q.1 q.2 = 0 ∧
          dist (t, κ y) (q.1, κ q.2) ≤ C * ‖σ t y‖ := by
  -- a function that is one on `A` and zero off `K`
  obtain ⟨θ, hθ0, hθ1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed (𝓡 3) (n := ⊤)
    (isOpen_interior (s := K)).isClosed_compl hA (disjoint_left.2 fun y hy hy' => hy (hAK hy'))
  let G (t : ℝ) (y : Y) : ℝ × E × ℝ := (t, κ y, θ y)
  have hG0 : ContMDiff (𝓡 3) 𝓘(ℝ, E × ℝ) ∞ fun y => (κ y, θ y) := hκ.prodMk_space θ.contMDiff
  have hG : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ × E × ℝ) ∞ fun p : ℝ × Y => G p.1 p.2 :=
    contMDiff_fst.prodMk_space (hG0.comp contMDiff_snd)
  obtain ⟨B, hB0, hB⟩ := exists_norm_pathDeriv_le (he := he) hG0
  obtain ⟨L, hL⟩ : ∃ L, L = 4 * B + 1 := ⟨_, rfl⟩
  have hL0 : 0 < L := by linarith
  have hGL (t : ℝ) (y : Y) (h : ℍ[ℝ]) : ‖pathDeriv e G t y h‖ ≤ L * ‖h‖ := by
    have h1 := norm_pathDeriv_le (h := h) fun k => hB k t y
    have h2 : pathDeriv e (fun t (_ : Y) => t) t y h = h.re := by
      simp [pathDeriv, frameDeriv_fun_const]
    rw [pathDeriv_prodMk mdifferentiableAt_fst ((hG0.comp contMDiff_snd).mdifferentiable
      (by simp) (t, y)), h2, hL]
    refine max_le ?_ (h1.trans ?_)
    · rw [← (inner_unit_left h).1]
      refine (norm_inner_le_norm _ _).trans ?_
      rw [norm_unit]
      gcongr
      linarith
    · linarith [norm_nonneg h]
  obtain ⟨C, hC⟩ : ∃ C, C = 2 * L / c + 1 := ⟨_, rfl⟩
  have hCc : C * c = 2 * L + c := by
    rw [hC]
    field_simp
  have hC0 : 1 ≤ C := by
    rw [hC]
    exact le_add_of_nonneg_left (by positivity)
  refine ⟨C, hC0, fun t y hy hyC => ?_⟩
  let S : Set (ℝ × Y) := Icc (t - 1) (t + 1) ×ˢ univ ∩
    {q | ‖G q.1 q.2 - G t y‖ ≤ C * (‖σ t y‖ - ‖σ q.1 q.2‖)}
  have hS : IsCompact S := (isCompact_Icc.prod isCompact_univ).inter_right (isClosed_le
    (hG.continuous.sub continuous_const).norm
    (continuous_const.mul (continuous_const.sub hσ.continuous.norm)))
  obtain ⟨q, hq, hm⟩ := hS.exists_isMinOn ⟨(t, y), by simp [S]⟩ hσ.continuous.norm.continuousOn
  have hq1 : ‖G q.1 q.2 - G t y‖ ≤ C * (‖σ t y‖ - ‖σ q.1 q.2‖) := hq.2
  have hq2 : ‖G q.1 q.2 - G t y‖ ≤ C * ‖σ t y‖ :=
    hq1.trans (mul_le_mul_of_nonneg_left (sub_le_self _ (norm_nonneg _)) (by linarith))
  have hq3 : ‖(q.1 - t, κ q.2 - κ y)‖ ≤ C * ‖σ t y‖ := by
    refine le_trans ?_ hq2
    exact max_le (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))
  have hqK : q.2 ∈ interior K := by
    by_contra hqK
    have h1 : ‖θ q.2 - θ y‖ ≤ C * ‖σ t y‖ :=
      (((le_max_right _ _).trans (le_max_right _ _)).trans hq2)
    have h2 : θ q.2 = 0 := hθ0 hqK
    have h3 : θ y = 1 := hθ1 hy
    rw [h2, h3] at h1
    norm_num at h1
    linarith
  refine ⟨q, interior_subset hqK, by_contra fun h0 => ?_, ?_⟩
  · have hσq : ‖σ q.1 q.2‖ ≤ ‖σ t y‖ :=
      sub_nonneg.1 (nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hq1) (by linarith))
    have h1 : ‖σ q.1 q.2‖ < c := by
      by_contra! h1
      have h2 := mul_le_mul_of_nonneg_left (h1.trans hσq) (by linarith : 0 ≤ C)
      linarith
    have h2 := h q.1 q.2 (interior_subset hqK) h1
    obtain ⟨ν, hν⟩ : ∃ ν, ν = normalVector e σ q.1 q.2 (σ q.1 q.2) := ⟨_, rfl⟩
    rw [← hν] at h2
    have h3 : ⟪σ q.1 q.2, pathDeriv e σ q.1 q.2 (-ν)⟫ = -‖ν‖ ^ 2 := by
      have h4 := inner_normalVector (e := e) (σ := σ) q (σ q.1 q.2) (-ν)
      rw [← hν, inner_neg_right, real_inner_self_eq_norm_sq, derivMap_apply] at h4
      exact h4.symm
    have h4 : Icc (t - 1) (t + 1) ∈ 𝓝 q.1 := by
      have h5 := abs_lt.1 (((le_max_left _ _).trans hq3).trans_lt hyC : |q.1 - t| < 1)
      exact Icc_mem_nhds (by linarith) (by linarith)
    have h5 := frequently_norm_lt (e := e) (f := σ) (g := G) (C := C) (h := -ν)
      (hσ.mdifferentiable (by simp) q) (hG.mdifferentiable (by simp) q) h0 (by linarith) (by
        have h5 := norm_pos_iff.2 h0
        have h6 : 0 < ‖ν‖ := (mul_pos hc h5).trans_le h2
        have h7 := mul_le_mul_of_nonneg_right (hGL q.1 q.2 (-ν)) h5.le
        have h8 := mul_le_mul_of_nonneg_left h2 (mul_nonneg (by linarith : 0 ≤ C) h6.le)
        have h9 : C * ‖ν‖ * (c * ‖σ q.1 q.2‖) = (2 * L + c) * (‖ν‖ * ‖σ q.1 q.2‖) := by
          rw [← hCc]
          ring
        have h10 : 0 < (L + c) * (‖ν‖ * ‖σ q.1 q.2‖) := by positivity
        rw [norm_neg] at h7
        rw [h3]
        linarith)
    obtain ⟨x, ⟨hx1, hx2⟩, hx3⟩ := (h5.and_eventually (continuousAt_fst.eventually h4)).exists
    refine (hm ⟨⟨hx3, trivial⟩, ?_⟩ : ‖σ q.1 q.2‖ ≤ ‖σ x.1 x.2‖).not_gt hx1
    show ‖G x.1 x.2 - G t y‖ ≤ C * (‖σ t y‖ - ‖σ x.1 x.2‖)
    have h6 := norm_sub_le_norm_sub_add_norm_sub (G x.1 x.2) (G q.1 q.2) (G t y)
    linarith
  · rw [dist_comm, dist_eq_norm]
    exact hq3

end SeibergWitten.VortexSurface
