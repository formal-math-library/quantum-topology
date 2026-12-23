/-
The normal section near a line of zeros of the field.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.SurfaceStart
import Canon.Lemmas.SeibergWitten.VortexSurface.DiracTerm
import Canon.Lemmas.SeibergWitten.VortexSurface.FlatCalculus
import Canon.Lemmas.SeibergWitten.VortexSurface.SeamUnion

/-!
# The normal section of a line

Near a line on which the component of a field across the line vanishes there are flat coordinates.
In these coordinates the part of a constant spinor in the line bundle of the field is a section with
zeros on the line. A multiple of it is a normal coordinate of the line, up to terms of third order.

## Main results

* `SeibergWitten.VortexEnd.FlatChart.eq_zero_of_alphaPart_eq_zero`: the zeros of the section.
* `SeibergWitten.VortexEnd.FlatChart.isNormalSection`: the section is normal.
-/

open Complex Filter Manifold MonopoleFloer FurtherProofs.MonopoleKnot Set Topology
open SeibergWitten.LargeField SeibergWitten.VortexLine SeibergWitten.VortexSurface
open SeibergWitten.ZeroLine
open scoped ComplexConjugate ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

/-- The inverse length of a field that grows across a line. -/
private def invLength (μ : ℂ) (q : ℝ × ℂ) : ℝ := (√(1 + 4 * ‖μ‖ ^ 2 * ‖q.2‖ ^ 2))⁻¹

/-- The size of the inverse length. -/
private theorem invLength_rules (μ : ℂ) (q : ℝ × ℂ) : 0 < invLength μ q ∧ invLength μ q ≤ 1 ∧
    invLength μ q ^ 2 * (1 + 4 * ‖μ‖ ^ 2 * ‖q.2‖ ^ 2) = 1 := by
  have h1 : 0 ≤ 4 * ‖μ‖ ^ 2 * ‖q.2‖ ^ 2 := by positivity
  have h2 : 0 < 1 + 4 * ‖μ‖ ^ 2 * ‖q.2‖ ^ 2 := by positivity
  refine ⟨inv_pos.2 (Real.sqrt_pos.2 h2), inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by linarith)),
    ?_⟩
  rw [invLength, inv_pow, Real.sq_sqrt h2.le, inv_mul_cancel₀ h2.ne']

/-- The derivative of the inverse length. -/
private theorem hasFDerivAt_invLength (μ : ℂ) (p : ℝ × ℂ) : HasFDerivAt (invLength μ)
    (-(4 * ‖μ‖ ^ 2 * invLength μ p ^ 3) • (innerSL ℝ p.2 ∘L .snd ℝ ℝ ℂ)) p := by
  have h1 : 0 < 1 + 4 * ‖μ‖ ^ 2 * ‖p.2‖ ^ 2 := by positivity
  have h2 : HasFDerivAt (fun q : ℝ × ℂ => ‖q.2‖ ^ 2) ((2 • innerSL ℝ p.2) ∘L .snd ℝ ℝ ℂ) p :=
    (hasStrictFDerivAt_norm_sq p.2).hasFDerivAt.comp p hasFDerivAt_snd
  have h3 : HasDerivAt (fun r : ℝ => (√(1 + 4 * ‖μ‖ ^ 2 * r))⁻¹)
      (-(2 * ‖μ‖ ^ 2 * invLength μ p ^ 3)) (‖p.2‖ ^ 2) := by
    have h4 : HasDerivAt (fun r : ℝ => 1 + 4 * ‖μ‖ ^ 2 * r) (4 * ‖μ‖ ^ 2) (‖p.2‖ ^ 2) := by
      simpa using ((hasDerivAt_id (‖p.2‖ ^ 2)).const_mul (4 * ‖μ‖ ^ 2)).const_add 1
    have h5 := Real.sqrt_ne_zero'.2 h1
    refine ((h4.sqrt h1.ne').fun_inv h5).congr_deriv ?_
    rw [invLength]
    field_simp
    ring
  refine (h3.comp_hasFDerivAt p h2).congr_fderiv ?_
  ext
  · simp
  · simp
    ring

/-- The component of a field across a line. -/
private def across (m c : ℍ[ℝ]) (μ : ℂ) : ℂ →L[ℝ] ℍ[ℝ] :=
  reCLM.smulRight ((-(2 * μ.im)) • m + (2 * μ.re) • c) +
    imCLM.smulRight ((2 * μ.re) • m + (2 * μ.im) • c)

/-- The component across the line in complex coordinates. -/
private theorem across_apply (m c : ℍ[ℝ]) (μ z : ℂ) : across m c μ z =
    (2 * I * (μ * conj z)).re • m + (2 * I * (μ * conj z)).im • c := by
  simp [across]
  module

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {v m : Fin 3 → ℝ} {D : Set (ℝ × ℂ)} {f : ℝ × ℂ → Y}
  (hf : IsFlatRegion e v m D f)

include hf

/-- Products in the frame. -/
private theorem frame_rules : imQ m * imQ m = -1 ∧
    imQ (v ⨯₃ m) * imQ (v ⨯₃ m) = -1 ∧ imQ m * imQ (v ⨯₃ m) = imQ v ∧
      imQ (v ⨯₃ m) * imQ m = -imQ v := by
  have hab := hf.imQ_mul_imQ
  have haa := imQ_mul_self_of_dotProduct_self hf.dotProduct_line
  have hbb := imQ_mul_self_of_dotProduct_self hf.dotProduct_plane
  have hba : imQ m * imQ v = -imQ (v ⨯₃ m) := by
    rw [imQ_mul_imQ_eq, dotProduct_comm, hf.dotProduct_eq_zero, ← cross_anticomm v m]
    ext <;> simp [-cross_anticomm, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  have hcb : imQ (v ⨯₃ m) * imQ m = -imQ v := by rw [← hab, mul_assoc, hbb, mul_neg_one]
  have hbc : imQ m * imQ (v ⨯₃ m) = imQ v := by rw [← hab, ← mul_assoc, hba, neg_mul, hcb, neg_neg]
  refine ⟨hbb, ?_, hbc, hcb⟩
  rw [← hab, mul_assoc, hab, hbc, haa]

/-- The length of a quaternion in the frame. -/
private theorem norm_sq_eq_sum (q : ℍ[ℝ]) : ‖q‖ ^ 2 =
    ⟪1, q⟫ ^ 2 + ⟪imQ v, q⟫ ^ 2 + ⟪imQ m, q⟫ ^ 2 + ⟪imQ (v ⨯₃ m), q⟫ ^ 2 := by
  have h (i j : Fin 3) := hf.sum_mul_eq i j
  rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
  simp only [Quaternion.inner_def, Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star,
    Quaternion.imJ_star, Quaternion.imK_star, imQ_re, imQ_imI, imQ_imJ, imQ_imK,
    Quaternion.re_one, Quaternion.imI_one, Quaternion.imJ_one, Quaternion.imK_one]
  have h00 := h 0 0
  have h01 := h 0 1
  have h02 := h 0 2
  have h11 := h 1 1
  have h12 := h 1 2
  have h22 := h 2 2
  simp only [if_true, Fin.reduceEq, if_false] at h00 h01 h02 h11 h12 h22
  linear_combination -q.imI ^ 2 * h00 - q.imJ ^ 2 * h11 - q.imK ^ 2 * h22 -
    2 * q.imI * q.imJ * h01 - 2 * q.imI * q.imK * h02 - 2 * q.imJ * q.imK * h12

/-- The length of an imaginary quaternion in the frame. -/
private theorem norm_sq_smul_add (r₁ r₂ r₃ : ℝ) :
    ‖r₁ • imQ v + r₂ • imQ m + r₃ • imQ (v ⨯₃ m)‖ ^ 2 = r₁ ^ 2 + r₂ ^ 2 + r₃ ^ 2 := by
  have h1 (x y : Fin 3 → ℝ) : ⟪imQ x, imQ y⟫ = x ⬝ᵥ y := by
    simp [Quaternion.inner_def, imQ_re, imQ_imI, imQ_imJ, imQ_imK, dotProduct, Fin.sum_univ_three]
  have h2 := hf.dotProduct_line
  have h3 := hf.dotProduct_plane
  have h4 := hf.dotProduct_eq_zero
  have h5 : m ⬝ᵥ v = 0 := by rw [dotProduct_comm, h4]
  have h6 : (v ⨯₃ m) ⬝ᵥ (v ⨯₃ m) = 1 := by
    rw [cross_dot_cross, h2, h3, h4, h5]
    norm_num
  rw [norm_sq_eq_sum hf]
  have h7 (x : Fin 3 → ℝ) : ⟪1, imQ x⟫ = 0 := by simp [Quaternion.inner_def, imQ_re]
  simp only [inner_add_right, real_inner_smul_right, h1, h2, h3, h4, h5, h6, h7, dot_self_cross,
    dot_cross_self, dotProduct_comm (v ⨯₃ m)]
  ring

/-- The length of the field. -/
private theorem norm_sq_across (μ z : ℂ) (r s : ℝ) :
    ‖r • imQ v + s • across (imQ m) (imQ (v ⨯₃ m)) μ z‖ ^ 2 =
      r ^ 2 + s ^ 2 * (4 * ‖μ‖ ^ 2 * ‖z‖ ^ 2) := by
  have h2 : r • imQ v + s • across (imQ m) (imQ (v ⨯₃ m)) μ z = r • imQ v +
      (s * (2 * I * (μ * conj z)).re) • imQ m +
        (s * (2 * I * (μ * conj z)).im) • imQ (v ⨯₃ m) := by
    rw [across_apply]
    module
  have h3 : ‖2 * I * (μ * conj z)‖ ^ 2 = 4 * ‖μ‖ ^ 2 * ‖z‖ ^ 2 := by
    simp only [norm_mul, norm_I, Complex.norm_conj, mul_pow]
    norm_num
    ring
  rw [h2, norm_sq_smul_add hf, ← h3, ← normSq_eq_norm_sq, normSq_apply]
  ring

/-- Normal vectors in flat coordinates. -/
private theorem normalVector_apply {p : ℝ × ℂ} (hp : p ∈ D) {σ : ℝ → Y → ℍ[ℝ]}
    (hσ : HasBoundedDerivs e σ) {X : ℝ × ℂ → ℍ[ℝ]} {L : ℝ × ℂ →L[ℝ] ℍ[ℝ]} (hL : HasFDerivAt X L p)
    (h : ∀ᶠ q in 𝓝 p, ∀ s, σ s (f q) = X q) (t : ℝ) (w : ℍ[ℝ]) :
    normalVector e σ t (f p) w = ⟪L (1, 0), w⟫ • imQ v +
      ⟪L (0, 1), w⟫ • imQ m + ⟪L (0, I), w⟫ • imQ (v ⨯₃ m) := by
  have h1 : normalVector e σ t (f p) w = pathGradient e (fun s y => ⟪w, σ s y⟫) t (f p) := by
    have h2 (x : ℍ[ℝ]) : pathDeriv e (fun s y => ⟪w, σ s y⟫) t (f p) x =
        ⟪w, pathDeriv e σ t (f p) x⟫ := hσ.pathDeriv_clm (innerSL ℝ w) x
    simp only [normalVector, pathGradient, h2, real_inner_comm]
  have h2 : HasFDerivAt (fun q => ⟪w, σ t (f q)⟫) (innerSL ℝ w ∘L L) p :=
    ((innerSL ℝ w).hasFDerivAt.comp p hL).congr_of_eventuallyEq
      (h.mono fun q hq => congrArg (innerSL ℝ w) (hq t))
  have h3 := hσ.contMDiff.comp (contMDiff_const (c := t).prodMk contMDiff_id)
  rw [h1, hf.pathGradient_apply hp, h2.fderiv, hf.imQ_mul_imQ]
  · simp [h.self_of_nhds, real_inner_comm w]
  · exact (innerSL ℝ w).differentiableAt.mdifferentiableAt.comp (f p)
      (h3.mdifferentiableAt (by simp))

variable [IsManifold (𝓡 3) ∞ Y] {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {n : Fin 3 → ℝ} {p : ℝ × ℂ} (hp : p ∈ D)
  (hn : ∀ q ∈ D, direction he u (f q) = n) {μ : ℂ} (hμ : μ ≠ 0) {x : ℍ[ℝ]} (hx : ‖x‖ = 1)
  {w : ℝ → Y → Fin 3 → ℝ} (hw : ∀ t y, w t y ⬝ᵥ w t y = 1)
  (h : ∀ᶠ q in 𝓝 p, ∀ t, ∃ l > (0 : ℝ),
    l • imQ (w t (f q)) = imQ v + across (imQ m) (imQ (v ⨯₃ m)) μ q.2)
  {σ : ℝ → Y → ℍ[ℝ]} (hσ : HasBoundedDerivs e σ)
  (hσw : ∀ᶠ q in 𝓝 p, ∀ t, σ t (f q) = (2 * ‖μ‖)⁻¹ • ((imQ v - imQ (w t (f q))) * x))
  {Q : ℂ →L[ℝ] ℍ[ℝ]} (hQ : Q = across (imQ m) (imQ (v ⨯₃ m)) μ) {s d₁ d₂ : ℝ}
  (hs : s = invLength μ p) (hd₁ : d₁ = -(4 * ‖μ‖ ^ 2 * s ^ 3) * p.2.re)
  (hd₂ : d₂ = -(4 * ‖μ‖ ^ 2 * s ^ 3) * p.2.im)

include hp hn hμ hx hw h hσ hσw hQ hs hd₁ hd₂

/-- The normal section near a line and its derivatives in flat coordinates. -/
private theorem line_rules (t : ℝ) :
    imQ (w t (f p)) = s • (imQ v + Q p.2) ∧ ‖σ t (f p)‖ ^ 2 = (2 * ‖μ‖ ^ 2)⁻¹ * (1 - s) ∧
    pathDirac he u 0 σ t (f p) =
      (2 * ‖μ‖)⁻¹ • ((d₁ • imQ m + d₂ • imQ (v ⨯₃ m)) * (imQ v + Q p.2) * x) ∧
    pathGradient e (fun s y => ‖σ s y‖ ^ 2) t (f p) =
      -(2 * ‖μ‖ ^ 2)⁻¹ • (d₁ • imQ m + d₂ • imQ (v ⨯₃ m)) ∧
    ∀ y, normalVector e σ t (f p) y = -(2 * ‖μ‖)⁻¹ •
      (⟪(s • Q 1 + d₁ • (imQ v + Q p.2)) * x, y⟫ • imQ m +
        ⟪(s • Q I + d₂ • (imQ v + Q p.2)) * x, y⟫ • imQ (v ⨯₃ m)) := by
  have hμ' : 0 < ‖μ‖ := norm_pos_iff.2 hμ
  have hQN (z : ℂ) (r s : ℝ) := norm_sq_across hf μ z r s
  rw [← hQ] at h hQN
  obtain ⟨hbb, hcc, hbc, hcb⟩ := frame_rules hf
  have h1 : ∀ᶠ q in 𝓝 p, ∀ t, imQ (w t (f q)) = invLength μ q • (imQ v + Q q.2) := by
    filter_upwards [h] with q hq t
    obtain ⟨l, hl, h2⟩ := hq t
    have h3 : ‖imQ v + Q q.2‖ = √(1 + 4 * ‖μ‖ ^ 2 * ‖q.2‖ ^ 2) := by
      have h4 := hQN q.2 1 1
      simp only [one_smul, one_pow, one_mul] at h4
      rw [← h4, Real.sqrt_sq (norm_nonneg _)]
    have h4 : l = ‖imQ v + Q q.2‖ := by
      rw [← h2, norm_smul, Real.norm_of_nonneg hl.le, norm_imQ (hw _ _), mul_one]
    rw [invLength, ← h3, ← h4, ← h2, inv_smul_smul₀ hl.ne']
  have h2 : ∀ᶠ q in 𝓝 p, ∀ t, σ t (f q) =
      (2 * ‖μ‖)⁻¹ • ((imQ v - invLength μ q • (imQ v + Q q.2)) * x) := by
    filter_upwards [h1, hσw] with q hq hq' t
    rw [hq', hq]
  have h3 : ∀ᶠ q in 𝓝 p, ∀ t, ‖σ t (f q)‖ ^ 2 = (2 * ‖μ‖ ^ 2)⁻¹ * (1 - invLength μ q) := by
    filter_upwards [h2] with q hq t
    have h4 : imQ v - invLength μ q • (imQ v + Q q.2) =
      (1 - invLength μ q) • imQ v + (-invLength μ q) • Q q.2 := by module
    rw [hq, norm_smul, norm_mul, hx, mul_one, mul_pow, h4, hQN, Real.norm_of_nonneg (by positivity)]
    field_simp
    linear_combination (invLength_rules μ q).2.2
  -- the derivatives
  have h4 := hasFDerivAt_invLength μ p
  rw [← hs] at h4
  let R : ℍ[ℝ] →L[ℝ] ℍ[ℝ] := (2 * ‖μ‖)⁻¹ • (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip x
  obtain ⟨L, hL, hL0, hL1, hL2⟩ : ∃ L : ℝ × ℂ →L[ℝ] ℍ[ℝ], HasFDerivAt (fun q =>
      (2 * ‖μ‖)⁻¹ • ((imQ v - invLength μ q • (imQ v + Q q.2)) * x)) L p ∧ L (1, 0) = 0 ∧
      L (0, 1) = -(2 * ‖μ‖)⁻¹ • ((s • Q 1 + d₁ • (imQ v + Q p.2)) * x) ∧
      L (0, I) = -(2 * ‖μ‖)⁻¹ • ((s • Q I + d₂ • (imQ v + Q p.2)) * x) := by
    have h5 := R.hasFDerivAt.comp p
      ((h4.smul ((Q.hasFDerivAt.comp p hasFDerivAt_snd).const_add (imQ v))).const_sub (imQ v))
    refine ⟨_, h5, ?_, ?_, ?_⟩
    · simp
    · simp only [hd₁, R, ← hs]
      simp [add_mul]
      module
    · simp only [hd₂, R, ← hs]
      simp [add_mul]
      module
  have hσL : HasFDerivAt (fun q => σ t (f q)) L p :=
    hL.congr_of_eventuallyEq (h2.mono fun q hq => hq t)
  have hσt : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (σ t) (f p) :=
    (hσ.contMDiff.comp (contMDiff_const (c := t).prodMk contMDiff_id)).mdifferentiableAt (by simp)
  refine ⟨by rw [h1.self_of_nhds, hs], by rw [h3.self_of_nhds, hs], ?_, ?_, fun y => ?_⟩
  · have h6 : deriv (fun s => σ s (f p)) t = 0 := by
      simp [h2.self_of_nhds]
    have h7 : imQ m * Q 1 + imQ (v ⨯₃ m) * Q I = 0 := by
      rw [hQ, across_apply, across_apply]
      simp only [mul_add, mul_smul_comm, hbb, hbc, hcb, hcc]
      simp
    have h8 := congrArg (· * x) h7
    simp only [add_mul, mul_assoc, zero_mul] at h8
    rw [hf.pathDirac_apply hp hn hσt, hσL.fderiv, h6, hL0, hL1, hL2, hf.imQ_mul_imQ]
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_zero]
    linear_combination (norm := module) ((2 * ‖μ‖)⁻¹ * s) • h8
  · have h7 := ((h4.const_sub 1).const_mul (2 * ‖μ‖ ^ 2)⁻¹).congr_of_eventuallyEq
      (h3.mono fun q hq => hq t)
    have h8 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => ‖σ t y‖ ^ 2) (f p) :=
      (contDiff_norm_sq ℝ (n := ∞)).contMDiff.mdifferentiableAt (by simp) |>.comp (f p) hσt
    have h9 : deriv (fun s => ‖σ s (f p)‖ ^ 2) t = 0 := by
      simp [h3.self_of_nhds]
    rw [hf.pathGradient_apply hp h8, h7.fderiv, h9, hf.imQ_mul_imQ, hd₁, hd₂]
    simp
    module
  · rw [normalVector_apply hf hp hσ hL h2, hL0, hL1, hL2]
    simp only [inner_zero_left, zero_smul, zero_add, real_inner_smul_left]
    module

/-- The Dirac operator of the normal section near a line. -/
private theorem norm_pathDirac_line_le (t : ℝ) :
    ‖pathDirac he u 0 σ t (f p) - (1 / 2 : ℝ) • (star (pathGradient e (fun s y => ‖σ s y‖ ^ 2) t
      (f p)) * (‖μ‖ • ((imQ v + imQ (w t (f p))) * x)))‖ ≤ 5 * ‖μ‖ ^ 2 * ‖σ t (f p)‖ ^ 2 := by
  obtain ⟨h1, h2, h3, h4, -⟩ := line_rules hf hp hn hμ hx hw h hσ hσw hQ hs hd₁ hd₂ t
  obtain ⟨hs0, hs1, hs2⟩ := invLength_rules μ p
  rw [← hs] at hs0 hs1 hs2
  have hμ' : 0 < ‖μ‖ := norm_pos_iff.2 hμ
  have hz : ‖p.2‖ ^ 2 = p.2.re ^ 2 + p.2.im ^ 2 := by
    rw [← normSq_eq_norm_sq, normSq_apply]
    ring
  have h7 : star (d₁ • imQ m + d₂ • imQ (v ⨯₃ m)) = -(d₁ • imQ m + d₂ • imQ (v ⨯₃ m)) := by
    rw [star_add, Quaternion.star_smul, Quaternion.star_smul, star_imQ, star_imQ]
    module
  have h8 : (2 * ‖μ‖)⁻¹ • ((d₁ • imQ m + d₂ • imQ (v ⨯₃ m)) * (imQ v + Q p.2) * x) -
      (1 / 2 : ℝ) • (star (-(2 * ‖μ‖ ^ 2)⁻¹ • (d₁ • imQ m + d₂ • imQ (v ⨯₃ m))) *
        ‖μ‖ • ((imQ v + s • (imQ v + Q p.2)) * x)) = (4 * ‖μ‖)⁻¹ •
          ((d₁ • imQ m + d₂ • imQ (v ⨯₃ m)) * ((1 - s) • imQ v + (2 - s) • Q p.2) * x) := by
    rw [Quaternion.star_smul, h7]
    generalize d₁ • imQ m + d₂ • imQ (v ⨯₃ m) = g
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, neg_mul, mul_assoc]
    match_scalars <;> field_simp <;> ring
  have h9 : ‖d₁ • imQ m + d₂ • imQ (v ⨯₃ m)‖ = 4 * ‖μ‖ ^ 2 * s ^ 3 * ‖p.2‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), mul_pow _ ‖p.2‖, hz]
    have h10 := norm_sq_smul_add hf 0 d₁ d₂
    rw [zero_smul, zero_add] at h10
    rw [h10, hd₁, hd₂]
    ring
  obtain ⟨K, hK⟩ : ∃ K, K = 2 * ‖μ‖ * ‖p.2‖ := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  have h10 : ‖(1 - s) • imQ v + (2 - s) • Q p.2‖ ≤ (1 - s) + (2 - s) * K := by
    have h11 : 0 ≤ (1 - s) * ((2 - s) * K) :=
      mul_nonneg (by linarith) (mul_nonneg (by linarith) hK0)
    have h12 : 0 ≤ (1 - s) + (2 - s) * K :=
      add_nonneg (by linarith) (mul_nonneg (by linarith) hK0)
    rw [← sq_le_sq₀ (norm_nonneg _) h12, hQ, norm_sq_across hf]
    have h13 : K ^ 2 = 4 * ‖μ‖ ^ 2 * ‖p.2‖ ^ 2 := by rw [hK]; ring
    rw [← h13]
    linarith
  have h11 : s ^ 2 * (1 + K ^ 2) = 1 := by
    rw [hK]
    linear_combination hs2
  have h12 : s * K ≤ 1 := by
    nlinarith [mul_nonneg hs0.le hK0]
  have h13 : s ^ 3 * K * ((1 - s) + (2 - s) * K) ≤ 5 * (1 - s) := by
    have h14 : s ^ 3 * K * ((1 - s) + (2 - s) * K) =
        (1 - s) * (s ^ 2 * (s * K) + s * (2 - s) * (1 + s)) := by
      linear_combination s * (2 - s) * h11
    rw [h14, mul_comm 5]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    have h15 : s ^ 2 * (s * K) ≤ 1 * 1 :=
      mul_le_mul (pow_le_one₀ hs0.le hs1) h12 (mul_nonneg hs0.le hK0) zero_le_one
    have h16 : s * (2 - s) ≤ 1 := by nlinarith [sq_nonneg (1 - s)]
    have h17 : s * (2 - s) * (1 + s) ≤ 1 * 2 :=
      mul_le_mul h16 (by linarith) (by linarith) zero_le_one
    linarith
  rw [h3, h4, h1, h8, norm_smul, norm_mul, norm_mul, hx, h9, h2,
    Real.norm_of_nonneg (by positivity)]
  calc _ = s ^ 3 * K * ‖(1 - s) • imQ v + (2 - s) • Q p.2‖ / 2 := by
        rw [hK]
        field_simp
    _ ≤ s ^ 3 * K * ((1 - s) + (2 - s) * K) / 2 := by gcongr
    _ ≤ 5 * (1 - s) / 2 := by gcongr
    _ = _ := by
        field_simp

/-- The length of the normal vectors of the normal section near a line. -/
private theorem norm_normalVector_line_sq (hn1 : n ⬝ᵥ n = 1) (hxn : imQ v * x = -(x * imQ n))
    (t : ℝ) {y : ℍ[ℝ]} (hy : imQ (w t (f p)) * y = y * imQ n) :
    ‖normalVector e σ t (f p) y‖ ^ 2 = ‖y‖ ^ 2 - ((1 - s ^ 2) * ‖y‖ ^ 2 + s ^ 2 *
      ((‖μ‖ * ⟪σ t (f p), y⟫) ^ 2 + (‖μ‖ * ⟪σ t (f p) * imQ n, y⟫) ^ 2) +
        (s * (1 + s)) ^ 2 * (‖μ‖ * ⟪σ t (f p), y⟫) ^ 2) := by
  obtain ⟨h1, -, -, -, h3⟩ := line_rules hf hp hn hμ hx hw h hσ hσw hQ hs hd₁ hd₂ t
  obtain ⟨hs0, hs1, hs2⟩ := invLength_rules μ p
  rw [← hs] at hs0 hs1 hs2
  have hμ' : 0 < ‖μ‖ := norm_pos_iff.2 hμ
  have i1 (q : ℍ[ℝ]) : ⟪imQ (w t (f p)) * q, y⟫ = ⟪q * imQ n, y⟫ := by
    rw [inner_imQ_mul, hy, inner_mul_imQ]
  have i2 : x * imQ n = -(imQ v * x) := by rw [hxn, neg_neg]
  obtain ⟨α, hα⟩ : ∃ r, r = ⟪imQ v * x, y⟫ := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ r, r = ⟪x, y⟫ := ⟨_, rfl⟩
  obtain ⟨γ, hγ⟩ : ∃ r, r = ⟪imQ m * x, y⟫ := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ r, r = ⟪imQ (v ⨯₃ m) * x, y⟫ := ⟨_, rfl⟩
  have i3 : ‖y‖ ^ 2 = β ^ 2 + α ^ 2 + γ ^ 2 + δ ^ 2 := by
    have h4 := norm_sq_eq_sum hf (y * star x)
    have h5 (q : ℍ[ℝ]) : ⟪q, y * star x⟫ = ⟪q * x, y⟫ := by
      rw [Quaternion.inner_def, Quaternion.inner_def, star_mul, star_star, mul_assoc]
    rw [norm_mul, norm_star, hx, mul_one] at h4
    rw [h4, h5, h5, h5, h5, one_mul, hα, hβ, hγ, hδ]
  have i4 : (2 * ‖μ‖) • σ t (f p) = (imQ v - imQ (w t (f p))) * x := by
    rw [hσw.self_of_nhds, smul_inv_smul₀ (by positivity)]
  have i5 : ‖μ‖ * ⟪σ t (f p), y⟫ = α := by
    have h4 : ⟪(2 * ‖μ‖) • σ t (f p), y⟫ = 2 * α := by
      rw [i4, sub_mul, inner_sub_left, i1, i2, inner_neg_left, ← hα]
      ring
    rw [real_inner_smul_left] at h4
    linarith
  have i6 : ‖μ‖ * ⟪σ t (f p) * imQ n, y⟫ = β := by
    have h4 : ⟪(2 * ‖μ‖) • σ t (f p) * imQ n, y⟫ = 2 * β := by
      have h5 : x * imQ n * imQ n = -x := by
        rw [mul_assoc, imQ_mul_self_of_dotProduct_self hn1, mul_neg_one]
      rw [i4, mul_assoc, sub_mul, inner_sub_left, i1, h5, ← mul_assoc, hxn, neg_mul, h5, neg_neg,
        inner_neg_left, ← hβ]
      ring
    rw [smul_mul_assoc, real_inner_smul_left] at h4
    linarith
  obtain ⟨q₁, hq₁⟩ : ∃ r, r = ⟪Q 1 * x, y⟫ := ⟨_, rfl⟩
  obtain ⟨q₂, hq₂⟩ : ∃ r, r = ⟪Q I * x, y⟫ := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ r, r = ⟪(imQ v + Q p.2) * x, y⟫ := ⟨_, rfl⟩
  have j1 : q₁ = 2 * (μ.re * δ - μ.im * γ) := by
    rw [hq₁, hQ, across_apply, hγ, hδ]
    simp [add_mul, inner_add_left, real_inner_smul_left]
    ring
  have j2 : q₂ = 2 * (μ.re * γ + μ.im * δ) := by
    rw [hq₂, hQ, across_apply, hγ, hδ]
    simp [add_mul, inner_add_left, real_inner_smul_left]
    ring
  have j3 : T = α + p.2.re * q₁ + p.2.im * q₂ := by
    have h5 : Q p.2 = p.2.re • Q 1 + p.2.im • Q I := by
      rw [← map_smul, ← map_smul, ← map_add]
      congr 1
      apply Complex.ext <;> simp
    rw [hT, h5, hq₁, hq₂, hα]
    simp only [add_mul, inner_add_left, smul_mul_assoc, real_inner_smul_left]
    ring
  have j4 : s * T = -α := by
    rw [hT, hα, ← real_inner_smul_left, ← smul_mul_assoc, ← h1, i1, i2, inner_neg_left]
  have j5 : ‖normalVector e σ t (f p) y‖ ^ 2 = (4 * ‖μ‖ ^ 2)⁻¹ *
      ((s * q₁ + d₁ * T) ^ 2 + (s * q₂ + d₂ * T) ^ 2) := by
    have h5 := norm_sq_smul_add hf 0 (s * q₁ + d₁ * T) (s * q₂ + d₂ * T)
    rw [zero_smul, zero_add] at h5
    have h6 : normalVector e σ t (f p) y = -(2 * ‖μ‖)⁻¹ • ((s * q₁ + d₁ * T) • imQ m +
        (s * q₂ + d₂ * T) • imQ (v ⨯₃ m)) := by
      rw [h3, hq₁, hq₂, hT]
      simp only [add_mul _ _ x, inner_add_left, smul_mul_assoc, real_inner_smul_left]
    rw [h6, norm_smul, mul_pow, h5, norm_neg, norm_inv, Real.norm_of_nonneg (by positivity)]
    field_simp
    ring
  have j6 : (s * q₁ + d₁ * T) ^ 2 + (s * q₂ + d₂ * T) ^ 2 = 4 * ‖μ‖ ^ 2 * (‖y‖ ^ 2 -
      ((1 - s ^ 2) * ‖y‖ ^ 2 + s ^ 2 * (α ^ 2 + β ^ 2) + (s * (1 + s)) ^ 2 * α ^ 2)) := by
    have h5 : q₁ ^ 2 + q₂ ^ 2 = 4 * ‖μ‖ ^ 2 * (γ ^ 2 + δ ^ 2) := by
      rw [← normSq_eq_norm_sq, normSq_apply, j1, j2]
      ring
    have h6 : s * (p.2.re * q₁ + p.2.im * q₂) = -α - s * α := by
      linear_combination j4 - s * j3
    have h7 : d₁ * T = 4 * ‖μ‖ ^ 2 * s ^ 2 * p.2.re * α := by
      rw [hd₁]
      linear_combination -(4 * ‖μ‖ ^ 2 * s ^ 2 * p.2.re) * j4
    have h8 : d₂ * T = 4 * ‖μ‖ ^ 2 * s ^ 2 * p.2.im * α := by
      rw [hd₂]
      linear_combination -(4 * ‖μ‖ ^ 2 * s ^ 2 * p.2.im) * j4
    rw [← normSq_eq_norm_sq p.2, normSq_apply] at hs2
    rw [h7, h8]
    linear_combination s ^ 2 * h5 + 8 * ‖μ‖ ^ 2 * s ^ 2 * α * h6 +
      4 * ‖μ‖ ^ 2 * s ^ 2 * α ^ 2 * hs2 - 4 * ‖μ‖ ^ 2 * s ^ 2 * i3
  rw [j5, j6, inv_mul_cancel_left₀ (by positivity), i5, i6]

/-- The normal vectors of the normal section near a line. -/
private theorem abs_normalVector_line_le (hn1 : n ⬝ᵥ n = 1) (hxn : imQ v * x = -(x * imQ n))
    (t : ℝ) {y : ℍ[ℝ]} (hy : imQ (w t (f p)) * y = y * imQ n) :
    |‖normalVector e σ t (f p) y‖ ^ 2 - ‖y‖ ^ 2| ≤
      10 * ‖μ‖ ^ 2 * ‖σ t (f p)‖ ^ 2 * ‖y‖ ^ 2 := by
  obtain ⟨-, h2, -, -, -⟩ := line_rules hf hp hn hμ hx hw h hσ hσw hQ hs hd₁ hd₂ t
  obtain ⟨hs0, hs1, hs2⟩ := invLength_rules μ p
  rw [← hs] at hs0 hs1 hs2
  have hμ' : 0 < ‖μ‖ := norm_pos_iff.2 hμ
  have h3 {q : ℍ[ℝ]} (hq : ‖q‖ = ‖σ t (f p)‖) :
      (‖μ‖ * ⟪q, y⟫) ^ 2 ≤ ‖μ‖ ^ 2 * ‖σ t (f p)‖ ^ 2 * ‖y‖ ^ 2 := by
    obtain ⟨h5, h6⟩ := abs_le.1 (abs_real_inner_le_norm q y)
    rw [mul_pow, ← hq, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((sq_le_sq' h5 h6).trans_eq (mul_pow _ _ _)) (sq_nonneg _)
  have h4 := h3 rfl
  have h5 := h3 (q := σ t (f p) * imQ n) (by rw [norm_mul, norm_imQ hn1, mul_one])
  have h6 : 1 - s ^ 2 ≤ 4 * ‖μ‖ ^ 2 * ‖σ t (f p)‖ ^ 2 := by
    have h7 : 4 * ‖μ‖ ^ 2 * ((2 * ‖μ‖ ^ 2)⁻¹ * (1 - s)) = 2 * (1 - s) := by
      field_simp
      ring
    rw [h2, h7]
    linarith [mul_self_nonneg (1 - s)]
  have h7 : s ^ 2 ≤ 1 := pow_le_one₀ hs0.le hs1
  have h8 : (s * (1 + s)) ^ 2 ≤ 4 := by
    rw [mul_pow]
    nlinarith
  rw [norm_normalVector_line_sq hf hp hn hμ hx hw h hσ hσw hQ hs hd₁ hd₂ hn1 hxn t hy,
    sub_sub_cancel_left, abs_neg, abs_of_nonneg]
  · have h9 := mul_le_mul_of_nonneg_right h6 (sq_nonneg ‖y‖)
    have h10 := mul_le_mul h7 (add_le_add h4 h5) (by positivity) zero_le_one
    have h11 := mul_le_mul h8 h4 (by positivity) (by norm_num)
    linarith
  · have h9 : 0 ≤ 1 - s ^ 2 := sub_nonneg.2 h7
    positivity

end SeibergWitten.VortexSurface

namespace SeibergWitten.VortexEnd

section Spinor

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {F : Y → Fin 3 → ℝ} (Z : FlatChart he u F)

/-- The spinor of a line has length one. -/
theorem FlatChart.norm_spinor : ‖Z.spinor‖ = 1 := by
  have h := Z.isFlatLine.isFlatFrame
  have h1 : ‖Z.turn * lineValue Z.spin (Z.rate / ‖Z.rate‖)‖ = 1 := by
    have h2 := (h.rules'.2.1 (Z.rate / ‖Z.rate‖) 1)
    rw [mul_one, mul_one] at h2
    have h3 := h.norm_lineValue_sub_sq (Z.rate / ‖Z.rate‖) 0
    have h4 : lineValue Z.line 0 = 0 := by simp [lineValue]
    rw [h4, mul_zero, sub_zero, norm_div, norm_real, norm_norm,
      div_self (norm_ne_zero_iff.2 Z.isFlatLine.rate_ne_zero)] at h3
    rw [← h2, norm_mul, h.norm_spinor, mul_one, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, h3]
    simp
  rw [FlatChart.spinor, norm_neg, mul_assoc, norm_mul, h1, h.norm_normal, one_mul]

/-- The spinor of a line is in the other line bundle. -/
theorem FlatChart.imQ_mul_spinor : imQ Z.line * Z.spinor = -(Z.spinor * imQ Z.spin) := by
  have h := Z.isFlatLine.isFlatFrame
  obtain ⟨-, -, -, h4, h5, -⟩ := h.rules
  simp only [star_one, mul_one] at h4
  rw [FlatChart.spinor, mul_neg, neg_mul, mul_assoc, h4, h5, mul_assoc _ _ (imQ Z.spin),
    mul_assoc Z.turn, lineValue_mul_imQ]

/-- The part of the spinor in the line bundle has its zeros on the line. -/
theorem FlatChart.eq_zero_of_alphaPart_eq_zero {p : ℝ × ℂ} (hp : p ∈ Z.source)
    (hZ : |deriv Z.length p.1| ≤ ‖Z.rate‖) {v : Fin 3 → ℝ} {l : ℝ} (hF : F (Z.toFun p) = l • v)
    (h : alphaPart v Z.spin Z.spinor = 0) : v = Z.line ∧ p.2 = 0 := by
  have hf := Z.isFlatLine.isFlatRegion
  have hnn : imQ Z.spin * imQ Z.spin = -1 :=
    imQ_mul_self_of_dotProduct_self Z.isFlatLine.isFlatFrame.spinorDirection
  have h1 : v = Z.line := by
    have h2 : Z.spinor = imQ v * Z.spinor * imQ Z.spin := by
      rw [alphaPart, smul_eq_zero_iff_right (by norm_num), sub_eq_zero] at h
      exact h
    have h3 : imQ v * Z.spinor = imQ Z.line * Z.spinor := by
      rw [Z.imQ_mul_spinor]
      nth_rw 2 [h2]
      rw [mul_assoc (imQ v * Z.spinor), hnn]
      simp
    have h4 : Z.spinor ≠ 0 := norm_ne_zero_iff.1 (by rw [Z.norm_spinor]; exact one_ne_zero)
    have h5 := mul_right_cancel₀ h4 h3
    refine funext fun k => ?_
    fin_cases k
    exacts [congrArg (·.imI) h5, congrArg (·.imJ) h5, congrArg (·.imK) h5]
  refine ⟨h1, ?_⟩
  rw [Z.isFlatLine.field_apply p hp, h1] at hF
  have h2 : acrossField Z.length Z.rate p = 0 := by
    have h3 := congrArg (· ⬝ᵥ Z.side) hF
    have h4 := congrArg (· ⬝ᵥ (Z.line ⨯₃ Z.side)) hF
    have h5 : Z.side ⬝ᵥ Z.line = 0 := by rw [dotProduct_comm, hf.dotProduct_eq_zero]
    have h6 : (Z.line ⨯₃ Z.side) ⬝ᵥ (Z.line ⨯₃ Z.side) = 1 := by
      rw [cross_dot_cross, hf.dotProduct_line, hf.dotProduct_plane, hf.dotProduct_eq_zero, h5]
      norm_num
    simp only [add_dotProduct, smul_dotProduct, hf.dotProduct_eq_zero, hf.dotProduct_plane, h6,
      dot_self_cross, dot_cross_self, dotProduct_comm (Z.line ⨯₃ Z.side) Z.side, smul_eq_mul,
      mul_zero, mul_one, zero_add, add_zero] at h3 h4
    have h7 : 2 * I * acrossField Z.length Z.rate p = 0 := Complex.ext h3 h4
    simpa using h7
  have h3 : ‖Z.rate‖ * ‖p.2‖ ≤ ‖Z.rate‖ * ‖p.2‖ / 2 := by
    rw [acrossField, add_eq_zero_iff_eq_neg] at h2
    have h4 := congrArg norm h2
    have h5 : |deriv Z.length p.1| * |p.2.re| ≤ ‖Z.rate‖ * ‖p.2‖ :=
      mul_le_mul hZ (abs_re_le_norm _) (abs_nonneg _) (norm_nonneg _)
    rw [norm_mul, Complex.norm_conj, norm_neg, norm_mul, norm_real, norm_div, norm_I, norm_mul,
      Real.norm_eq_abs, Real.norm_eq_abs, norm_ofNat] at h4
    linarith
  have h4 : 0 < ‖Z.rate‖ := norm_pos_iff.2 Z.isFlatLine.rate_ne_zero
  have h5 : ‖p.2‖ ≤ 0 := by nlinarith
  exact norm_le_zero_iff.1 h5

end Spinor

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ}
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : IsSteady e v) (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1)

include hn in
/-- The conditions on normal sections hold where the section has no zeros and does not move. -/
private theorem exists_le_of_ne_zero {σ B : ℝ → Y → ℍ[ℝ]} (hσ : IsSteady e σ) (hB : IsSteady e B)
    {y₀ : Y} (h0 : σ 0 y₀ ≠ 0) (h : ∀ᶠ y in 𝓝 y₀, ∀ t, σ t y = σ 0 y) :
    ∃ C, ∀ᶠ y in 𝓝 y₀, ∀ t, ‖pathDirac he u 0 σ t y - (1 / 2 : ℝ) •
      (star (pathGradient e (fun s z => ‖σ s z‖ ^ 2) t y) * B t y)‖ ≤ C * ‖σ t y‖ ^ 2 ∧
        ∀ w, |‖normalVector e σ t y w‖ ^ 2 - ‖w‖ ^ 2| ≤ C * ‖σ t y‖ ^ 2 * ‖w‖ ^ 2 := by
  have h1 : IsSteady e fun t y => ‖σ t y‖ ^ 2 := by
    simpa only [real_inner_self_eq_norm_sq] using hσ.inner he hσ
  have h2 : IsSteady e (pathGradient e fun s z => ‖σ s z‖ ^ 2) :=
    .sum he Finset.univ fun k => (h1.pathDeriv he k).smul he
      (.const he (contMDiff_const (c := unit k)))
  obtain ⟨K, hK⟩ := ((hσ.pathDirac hn).sub he (((h2.clm he starQuaternionCLM).mul he hB).clm he
    ((1 / 2 : ℝ) • .id ℝ ℍ[ℝ]))).exists_norm_le []
  choose M hM using fun k => hσ.exists_norm_le [k]
  obtain ⟨N, hN⟩ : ∃ N, N = 4 * ∑ k, |M k| := ⟨_, rfl⟩
  have h3 : 0 < ‖σ 0 y₀‖ / 2 := half_pos (norm_pos_iff.2 h0)
  have h4 : Continuous (σ 0) := hσ.contMDiff.continuous.comp (Continuous.prodMk_right 0)
  refine ⟨max |K| (N ^ 2 + 1) / (‖σ 0 y₀‖ / 2) ^ 2, ?_⟩
  filter_upwards [h, h4.norm.continuousAt.eventually (lt_mem_nhds (half_lt_self
    (norm_pos_iff.2 h0)))] with y hy hy' t
  have h5 : max |K| (N ^ 2 + 1) ≤ max |K| (N ^ 2 + 1) / (‖σ 0 y₀‖ / 2) ^ 2 * ‖σ t y‖ ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), hy]
    gcongr
  refine ⟨(hK t y).trans ((le_abs_self K).trans ((le_max_left _ _).trans h5)), fun w =>
    le_trans ?_ (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans h5) (sq_nonneg _))⟩
  have h6 : ‖normalVector e σ t y w‖ ≤ N * ‖w‖ := by
    rw [hN]
    exact norm_normalVector_le (fun k => (hM k t y).trans ((le_abs_self _).trans
      (Finset.single_le_sum (fun k _ => abs_nonneg (M k)) (Finset.mem_univ k)))) w
  have h7 := pow_le_pow_left₀ (norm_nonneg _) h6 2
  rw [mul_pow] at h7
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg ‖w‖, sq_nonneg ‖normalVector e σ t y w‖,
    mul_nonneg (sq_nonneg N) (sq_nonneg ‖w‖)]

include hn hn1 hv hv1

/-- **The normal section of a line** in flat coordinates. -/
theorem FlatChart.isNormalSection {F : Y → Fin 3 → ℝ} (Z : FlatChart he u F)
    (hZ : ∀ t, |deriv Z.length t| ≤ ‖Z.rate‖) {L : Set (ℝ × ℂ)} (hL : IsCompact L)
    (hLZ : L ⊆ Z.source)
    (hL1 : ∀ p ∈ L, p.2 = 0 → 0 < Z.length p.1 → ∀ᶠ t in 𝓝 p.1, Z.length t = 1)
    (hF : ∀ p ∈ L, ∀ᶠ y in 𝓝 (Z.toFun p), ∀ t, ∃ l > (0 : ℝ), F y = l • v t y) :
    let σ (t : ℝ) (y : Y) := ‖Z.rate‖⁻¹ • alphaPart (v t y) (direction he u y) Z.spinor
    let B (t : ℝ) (y : Y) := (2 * ‖Z.rate‖) • betaPart (v t y) (direction he u y) Z.spinor
    (∀ j, IsSteady e (![σ, fun _ _ => 0, B] j)) ∧
      IsNormalSection he u v {p | p.2 ∈ Z.toFun '' L} σ (fun _ _ => 0) B ∧
      ∀ t, ∀ p ∈ L, σ t (Z.toFun p) = 0 → p.2 = 0 := by
  intro σ B
  have hf := Z.isFlatLine.isFlatRegion
  have hN : 0 < ‖Z.rate‖ := norm_pos_iff.2 Z.isFlatLine.rate_ne_zero
  have hα : IsSteady e fun t y => alphaPart (v t y) (direction he u y) Z.spinor := by
    have h1 := (isSteady_alphaCLM he hn hv).apply he (.const he (contMDiff_const (c := Z.spinor)))
    simpa only [alphaCLM_apply] using h1
  have hσ : IsSteady e σ := hα.clm he (‖Z.rate‖⁻¹ • .id ℝ ℍ[ℝ])
  have hB : IsSteady e B := by
    have h1 := ((IsSteady.const he (contMDiff_const (c := Z.spinor))).sub he hα).clm he
      ((2 * ‖Z.rate‖) • .id ℝ ℍ[ℝ])
    exact (congrArg (IsSteady e) (funext₂ fun t y => congrArg ((2 * ‖Z.rate‖) • ·)
      (sub_eq_of_eq_add' (alphaPart_add_betaPart _ _ _).symm))).mp h1
  have h0 : IsSteady e fun (_ : ℝ) (_ : Y) => (0 : ℍ[ℝ]) := .const he contMDiff_const
  have hz (t : ℝ) (p : ℝ × ℂ) (hp : p ∈ L) (h : σ t (Z.toFun p) = 0) :
      p.2 = 0 ∧ 0 < Z.length p.1 := by
    obtain ⟨l, hl, h1⟩ := (hF p hp).self_of_nhds t
    have h2 : ‖Z.rate‖⁻¹ • alphaPart (v t (Z.toFun p)) (direction he u (Z.toFun p)) Z.spinor = 0 :=
      h
    rw [Z.isFlatLine.direction_eq p (hLZ hp)] at h2
    obtain ⟨h3, h4⟩ := Z.eq_zero_of_alphaPart_eq_zero (hLZ hp) (hZ _) h1
      ((smul_eq_zero_iff_right (inv_ne_zero hN.ne')).1 h2)
    have h5 := congrArg (· ⬝ᵥ Z.line) (h1.symm.trans (Z.isFlatLine.field_apply p (hLZ hp)))
    simp [h3, h4, acrossField, hf.dotProduct_line] at h5
    exact ⟨h4, h5 ▸ hl⟩
  refine ⟨fun j => ?_, ?_, fun t p hp h => (hz t p hp h).1⟩
  · fin_cases j
    exacts [hσ, h0, hB]
  let E (C : ℝ) (p : ℝ × ℂ) : Prop := ∀ t, ‖pathDirac he u 0 σ t (Z.toFun p) -
      (1 / 2 : ℝ) • (star (pathGradient e (fun s z => ‖σ s z‖ ^ 2) t (Z.toFun p)) *
        B t (Z.toFun p))‖ ≤ C * ‖σ t (Z.toFun p)‖ ^ 2 ∧ ∀ w : ℍ[ℝ],
    imQ (v t (Z.toFun p)) * w = w * imQ (direction he u (Z.toFun p)) →
      |‖normalVector e σ t (Z.toFun p) w‖ ^ 2 - ‖w‖ ^ 2| ≤ C * ‖σ t (Z.toFun p)‖ ^ 2 * ‖w‖ ^ 2
  have hnn := Z.isFlatLine.isFlatFrame.spinorDirection
  have hnn' := imQ_mul_self_of_dotProduct_self hnn
  have hx : ‖Z.spinor * imQ Z.spin‖ = 1 := by rw [norm_mul, Z.norm_spinor, norm_imQ hnn, mul_one]
  have hvx : imQ Z.line * (Z.spinor * imQ Z.spin) = Z.spinor := by
    rw [← mul_assoc, Z.imQ_mul_spinor, neg_mul, mul_assoc, hnn', mul_neg_one, neg_neg]
  have hxn : imQ Z.line * (Z.spinor * imQ Z.spin) = -(Z.spinor * imQ Z.spin * imQ Z.spin) := by
    rw [hvx, mul_assoc, hnn', mul_neg_one, neg_neg]
  have hσw (t : ℝ) (q : ℝ × ℂ) (hq : q ∈ Z.source) : σ t (Z.toFun q) = (2 * ‖Z.rate‖)⁻¹ •
      ((imQ Z.line - imQ (v t (Z.toFun q))) * (Z.spinor * imQ Z.spin)) ∧ B t (Z.toFun q) =
        ‖Z.rate‖ • ((imQ Z.line + imQ (v t (Z.toFun q))) * (Z.spinor * imQ Z.spin)) := by
    have h1 := Z.isFlatLine.direction_eq q hq
    constructor
    · change ‖Z.rate‖⁻¹ • alphaPart (v t (Z.toFun q)) (direction he u (Z.toFun q)) Z.spinor = _
      rw [h1, alphaPart, sub_mul, hvx, smul_smul, mul_assoc, mul_inv, mul_comm (2 : ℝ)⁻¹, one_div]
    · change (2 * ‖Z.rate‖) • betaPart (v t (Z.toFun q)) (direction he u (Z.toFun q)) Z.spinor = _
      have h2 : 2 * ‖Z.rate‖ * (1 / 2) = ‖Z.rate‖ := by ring
      rw [h1, betaPart, add_mul, hvx, smul_smul, h2, mul_assoc]
  have hEC {C C' : ℝ} (h : C ≤ C') {p : ℝ × ℂ} (hp : E C p) : E C' p := fun t =>
    ⟨(hp t).1.trans (by gcongr), fun w hw => ((hp t).2 w hw).trans (by gcongr)⟩
  have hE : ∃ C, ∀ p ∈ L, E C p := by
    refine hL.induction_on (p := fun S => ∃ C, ∀ p ∈ S, E C p) ⟨0, by simp⟩
      (fun S T hST ⟨C, hC⟩ => ⟨C, fun p hp => hC p (hST hp)⟩)
      (fun S T ⟨C, hC⟩ ⟨C', hC'⟩ => ⟨max C C', fun p hp => hp.elim
        (fun hp => hEC (le_max_left _ _) (hC p hp)) fun hp => hEC (le_max_right _ _) (hC' p hp)⟩)
      fun p hp => ?_
    suffices h : ∃ C, ∀ᶠ q in 𝓝 p, E C q by
      obtain ⟨C, hC⟩ := h
      exact ⟨{q | E C q}, mem_nhdsWithin_of_mem_nhds hC, C, fun q hq => hq⟩
    have hfp : ContinuousAt Z.toFun p := (hf.contMDiffAt (hLZ hp)).continuousAt
    have h1 : ∀ᶠ q in 𝓝 p, q ∈ Z.source := hf.isOpen.mem_nhds (hLZ hp)
    by_cases hp0 : σ 0 (Z.toFun p) = 0
    · have h2 : ∀ᶠ q in 𝓝 p, ∀ᶠ t in 𝓝 q.1, Z.length t = 1 := continuousAt_fst.eventually
        (eventually_eventually_nhds.2 (hL1 p hp (hz 0 p hp hp0).1 (hz 0 p hp hp0).2))
      have h4 : ∀ᶠ q in 𝓝 p, ∀ t, ∃ l > (0 : ℝ), l • imQ (v t (Z.toFun q)) =
          imQ Z.line + across (imQ Z.side) (imQ (Z.line ⨯₃ Z.side)) Z.rate q.2 := by
        filter_upwards [h1, h2, hfp.eventually (hF p hp)] with q hq hq' hq'' t
        obtain ⟨l, hl, h5⟩ := hq'' t
        have h6 : acrossField Z.length Z.rate q = Z.rate * conj q.2 := by
          have h7 : deriv Z.length q.1 = 0 := by
            rw [EventuallyEq.deriv_eq (f := fun _ => 1) hq', deriv_const]
          simp [acrossField, h7]
        refine ⟨l, hl, ?_⟩
        have h7 := congrArg imQCLM (h5.symm.trans (Z.isFlatLine.field_apply q hq))
        simp only [map_add, map_smul] at h7
        rw [hq'.self_of_nhds, one_smul, add_assoc, h6, ← across_apply] at h7
        exact h7
      refine ⟨10 * ‖Z.rate‖ ^ 2, ?_⟩
      filter_upwards [h1, eventually_eventually_nhds.2 h4] with q hq hq' t
      have h5 : ∀ᶠ r in 𝓝 q, ∀ t, σ t (Z.toFun r) = (2 * ‖Z.rate‖)⁻¹ •
          ((imQ Z.line - imQ (v t (Z.toFun r))) * (Z.spinor * imQ Z.spin)) :=
        eventually_of_mem (hf.isOpen.mem_nhds hq) fun r hr t => (hσw t r hr).1
      constructor
      · rw [(hσw t q hq).2]
        refine (norm_pathDirac_line_le hf hq Z.isFlatLine.direction_eq Z.isFlatLine.rate_ne_zero
          hx hv1 hq' hσ.1 h5 rfl rfl rfl rfl t).trans ?_
        gcongr
        norm_num
      · rw [Z.isFlatLine.direction_eq q hq]
        exact fun w hw => abs_normalVector_line_le hf hq Z.isFlatLine.direction_eq
          Z.isFlatLine.rate_ne_zero hx hv1 hq' hσ.1 h5 rfl rfl rfl rfl hnn hxn t hw
    · have h2 : ∀ᶠ y in 𝓝 (Z.toFun p), ∀ t, v t y = v 0 y := by
        refine (hF p hp).mono fun y hy t => ?_
        obtain ⟨l, hl, h3⟩ := hy t
        obtain ⟨l', hl', h4⟩ := hy 0
        have h5 : l = l' := by
          rw [← sq_eq_sq₀ hl.le hl'.le]
          have h6 := congrArg (fun w : Fin 3 → ℝ => w ⬝ᵥ w) (h3.symm.trans h4)
          simp only [smul_dotProduct, dotProduct_smul, hv1, smul_eq_mul, mul_one] at h6
          rw [sq, sq, h6]
        rw [h3, h5] at h4
        exact smul_right_injective _ hl'.ne' h4
      obtain ⟨C, hC⟩ := exists_le_of_ne_zero hn hσ hB hp0
        (h2.mono fun y hy t => congrArg (‖Z.rate‖⁻¹ • alphaPart · _ _) (hy t))
      exact ⟨C, (hfp.eventually hC).mono fun q hq t => ⟨(hq t).1, fun w _ => (hq t).2 w⟩⟩
  obtain ⟨C, hC⟩ := hE
  exact
    { contMDiff := hσ.contMDiff
      contMDiff_form := h0.contMDiff
      contMDiff_spinor := hB.contMDiff
      exists_norm_le := fun l => by
        obtain ⟨C₁, h1⟩ := hσ.exists_norm_le l
        obtain ⟨C₂, h2⟩ := h0.exists_norm_le l
        obtain ⟨C₃, h3⟩ := hB.exists_norm_le l
        exact ⟨max C₁ (max C₂ C₃), fun t y => ⟨(h1 t y).trans (le_max_left _ _), (h2 t y).trans
          ((le_max_left _ _).trans (le_max_right _ _)), (h3 t y).trans
            ((le_max_right _ _).trans (le_max_right _ _))⟩⟩
      imQ_mul := fun t y => by
        rw [mul_smul_comm, imQ_mul_alphaPart (hv1 t y) (hn1 y), smul_mul_assoc]
      imQ_mul_spinor := fun t y => by
        rw [mul_smul_comm, imQ_mul_betaPart (hv1 t y) (hn1 y), smul_mul_assoc, smul_neg]
      exists_pathDirac_le := ⟨C, fun t y ⟨p, hp, hpy⟩ => by
        obtain rfl : Z.toFun p = y := hpy
        exact (hC p hp t).1⟩
      exists_normalVector_le := ⟨C, fun t y ⟨p, hp, hpy⟩ => by
        obtain rfl : Z.toFun p = y := hpy
        exact (hC p hp t).2⟩ }

end SeibergWitten.VortexEnd
