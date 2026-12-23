/-
Solutions of the Seiberg-Witten equations with the same squares are the same up to a phase.
-/
import Canon.Lemmas.Analysis.HybridBand
import Canon.Lemmas.Analysis.LaplacianGradient
import Canon.Lemmas.SeibergWitten.MovingField.CurvatureLaplacian
import Canon.Lemmas.Analysis.HybridBand.Basic
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Phases from squares

For a solution of the Seiberg-Witten equations with the parts `α` and `β` of the spinor the
functions `|β|²` and `ᾱ β` do not depend on the gauge. Where `β` has no zero, they determine the
solution up to a phase. So two solutions whose squares are near each other differ by a phase, up to
a small error.

## Main results

* `SeibergWitten.MovingField.norm_fderiv_axis_le_of_flatLaplacian`: the derivative at the centre of
  a ball.
* `SeibergWitten.MovingField.flatLaplacian_conj_mul`: the Laplacian of the product of two sections.
* `SeibergWitten.MovingField.exists_phase_of_squares`: the phase.
-/

open Complex EmbeddedContact Filter Metric SeibergWitten.ZeroLine Set Topology
open scoped ComplexConjugate ContDiff Laplacian

noncomputable section

namespace SeibergWitten.MovingField

/-- **The derivative at the centre of a ball** is bounded by the function and its Laplacian. -/
theorem norm_fderiv_axis_le_of_flatLaplacian {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℂ × ℂ → F} {U : Set (ℂ × ℂ)} {p : ℂ × ℂ} {r M N : ℝ} (hr : 0 < r) (hU : IsOpen U)
    (hp : closedBall p r ⊆ U) (hf : ContDiffOn ℝ 2 f U) (hM : ∀ q ∈ closedBall p r, ‖f q‖ ≤ M)
    (hN : ∀ q ∈ closedBall p r, ‖flatLaplacian f q‖ ≤ N) (i : Fin 4) :
    ‖fderiv ℝ f p (axis i)‖ ≤ 4 * M / r + N * r / 2 := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℂ
  let b := orthonormalBasisOneI.prod orthonormalBasisOneI
  have hb : Module.finrank ℝ (WithLp 2 (ℂ × ℂ)) = 4 := by
    rw [Module.finrank_eq_card_basis b.toBasis]
    rfl
  have h1 : fderiv ℝ (f ∘ e) = fun y => (fderiv ℝ f (e y)).comp (e : WithLp 2 (ℂ × ℂ) →L[ℝ] _) :=
    funext fun y => e.comp_right_fderiv
  have h2 {y} (hy : e y ∈ U) : Δ (f ∘ e) y = flatLaplacian f (e y) := by
    have h3 := (((hf.contDiffAt (hU.mem_nhds hy)).fderiv_right (m := 1)
      (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt.comp y e.hasFDerivAt
    have h4 : HasFDerivAt (fun y => (fderiv ℝ f (e y)).comp (e : WithLp 2 (ℂ × ℂ) →L[ℝ] _)) _ y :=
      h3.clm_comp (hasFDerivAt_const _ y)
    rw [LaplacianDecay.laplacian_eq_sum b, h1, h4.fderiv, flatLaplacian]
    simp [b, e, Fin.sum_univ_four, axis, add_assoc]
  have h3 (y) (hy : y ∈ closedBall (e.symm p) r) : e y ∈ closedBall p r := by
    have h := (WithLp.prod_lipschitzWith_ofLp 2 ℂ ℂ).dist_le_mul y (e.symm p)
    rw [NNReal.coe_one, one_mul] at h
    exact h.trans hy
  have h4 := LaplacianDecay.norm_fderiv_le_of_contDiffOn (f := f ∘ e) (x := e.symm p) (M := M)
    (N := N) hr (hU.preimage e.continuous) (fun y hy => hp (h3 y hy))
    (hf.comp e.contDiff.contDiffOn fun _ h => h) (fun y hy => hM _ (h3 y hy)) fun y hy => by
      rw [h2 (hp (h3 y hy))]
      exact hN _ (h3 y hy)
  have h5 : ‖e.symm (axis i)‖ = 1 := by
    fin_cases i <;> simp [e, axis]
  rw [hb] at h4
  have h6 := ContinuousLinearMap.le_of_opNorm_le _ h4 (e.symm (axis i))
  rw [h1, h5, mul_one] at h6
  simpa using h6

section Products

variable {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {u v : ℂ × ℂ → ℂ} {p : ℂ × ℂ}

/-- **The Laplacian of the product** of two sections. -/
theorem flatLaplacian_conj_mul (hA : ContDiffAt ℝ ∞ A p) (hu : ContDiffAt ℝ ∞ u p)
    (hv : ContDiffAt ℝ ∞ v p) : flatLaplacian (fun q => conj (u q) * v q) p =
      conj (connectionLaplacian A u p) * v p + conj (u p) * connectionLaplacian A v p +
        2 * ∑ i, conj (covariantDeriv A u p (axis i)) * covariantDeriv A v p (axis i) := by
  have h2 : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top
  have h0 : ContDiffAt ℝ 2 (fun q => conj (u q) * v q) p :=
    ((conjCLE.contDiff.contDiffAt.comp p hu).mul hv).of_le h2
  have h1 {u v : ℂ × ℂ → ℂ} {p : ℂ × ℂ} (hu : DifferentiableAt ℝ u p)
      (hv : DifferentiableAt ℝ v p) (z : ℂ × ℂ) : fderiv ℝ (fun q => conj (u q) * v q) p z =
        conj (covariantDeriv A u p z) * v p + conj (u p) * covariantDeriv A v p z := by
    obtain ⟨L, hL, h⟩ := hasFDerivAt_conj_mul (A := A) hu hv
    rw [hL.fderiv, h]
  have hd {u : ℂ × ℂ → ℂ} (hu : ContDiffAt ℝ ∞ u p) (z : ℂ × ℂ) :=
    (contDiffAt_covariantDeriv hA hu z).differentiableAt (by simp)
  have h3 (z : ℂ × ℂ) : (fun q => fderiv ℝ (fun q => conj (u q) * v q) q z) =ᶠ[𝓝 p] fun q =>
      conj (covariantDeriv A u q z) * v q + conj (u q) * covariantDeriv A v q z := by
    filter_upwards [eventually_differentiableAt (hu.of_le h2),
      eventually_differentiableAt (hv.of_le h2)] with q hq hq' using h1 hq hq' z
  have hu' := hu.differentiableAt (by simp)
  have hv' := hv.differentiableAt (by simp)
  have h4 {u v : ℂ × ℂ → ℂ} (hu : DifferentiableAt ℝ u p) (hv : DifferentiableAt ℝ v p) :
      DifferentiableAt ℝ (fun q => conj (u q) * v q) p :=
    (conjCLE.differentiableAt.comp p hu).mul hv
  simp only [flatLaplacian, ← fderiv_fderiv_apply h0, (h3 _).fderiv_eq,
    fderiv_fun_add (h4 (hd hu _) hv') (h4 hu' (hd hv _)), add_apply, h1 (hd hu _) hv',
    h1 hu' (hd hv _), connectionLaplacian, map_sum, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

end Products

/-- The values of the two parts of a spinor and of their derivatives at a point. -/
private abbrev Jet := ℂ × ℂ × (Fin 4 → ℂ) × (Fin 4 → ℂ)

/-- The bounded values of solutions whose second part is not small. -/
private def jets (C : ℝ) : Set Jet :=
  {x | ‖x‖ ≤ C ∧ 1 ≤ C * ‖x.2.1‖ ∧ x.2.2.1 0 + I * x.2.2.1 1 = x.2.2.2 2 - I * x.2.2.2 3 ∧
    x.2.2.1 2 + I * x.2.2.1 3 = -(x.2.2.2 0 - I * x.2.2.2 1)}

/-- The squares `|β|²` and `ᾱ β` and their derivatives. -/
private def squares (x : Jet) : Jet :=
  (conj x.2.1 * x.2.1, conj x.1 * x.2.1,
    fun i => conj (x.2.2.2 i) * x.2.1 + conj x.2.1 * x.2.2.2 i,
    fun i => conj (x.2.2.1 i) * x.2.1 + conj x.1 * x.2.2.2 i)

/-- The phase between two values of the second part. -/
private def phase (x y : ℂ) : ℂ := (‖y‖ * ‖x‖)⁻¹ • (y * conj x)

/-- The difference of two solutions at a point, up to the phase. -/
private def difference (z : Jet × Jet) : ℂ × ℂ × (Fin 4 → ℝ) :=
  (phase z.1.2.1 z.2.2.1 * z.1.1 - z.2.1, phase z.1.2.1 z.2.2.1 * z.1.2.1 - z.2.2.1,
    fun i => (conj z.1.2.1 * z.1.2.2.2 i).im / ‖z.1.2.1‖ ^ 2 -
      (conj z.2.2.1 * z.2.2.2.2 i).im / ‖z.2.2.1‖ ^ 2)

/-- The squares determine a solution up to a phase. -/
private theorem difference_eq_zero {x y : Jet} (hx : x.2.1 ≠ 0) (hy : y.2.1 ≠ 0)
    (hx1 : x.2.2.1 0 + I * x.2.2.1 1 = x.2.2.2 2 - I * x.2.2.2 3)
    (hx2 : x.2.2.1 2 + I * x.2.2.1 3 = -(x.2.2.2 0 - I * x.2.2.2 1))
    (hy1 : y.2.2.1 0 + I * y.2.2.1 1 = y.2.2.2 2 - I * y.2.2.2 3)
    (hy2 : y.2.2.1 2 + I * y.2.2.1 3 = -(y.2.2.2 0 - I * y.2.2.2 1))
    (h : squares x = squares y) : difference (x, y) = 0 := by
  obtain ⟨α, β, α', β'⟩ := x
  obtain ⟨a, b, a', b'⟩ := y
  simp only [squares, Prod.mk.injEq, funext_iff] at h hx hy hx1 hx2 hy1 hy2
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = ‖β‖ ^ 2 := ⟨_, rfl⟩
  have hN0 : 0 < N := by
    rw [hN]
    have := norm_pos_iff.2 hx
    positivity
  have hβ : conj β * β = N := by rw [conj_mul', hN, ofReal_pow]
  have hb : conj b * b = N := h1.symm.trans hβ
  have hn : ‖b‖ ^ 2 = N := by
    rw [conj_mul', ← ofReal_pow] at hb
    exact ofReal_injective hb
  have h5 : conj β * α = conj b * a := by
    have h := congrArg conj h2
    simp only [map_mul, conj_conj] at h
    linear_combination h
  obtain ⟨t, ht⟩ : ∃ t : Fin 4 → ℝ, ∀ i, conj β * β' i - conj b * b' i = I * t i := by
    refine ⟨fun i => (conj β * β' i - conj b * b' i).im, fun i => ?_⟩
    have h := congrArg re (h3 i)
    apply Complex.ext
    · simp at h ⊢
      linarith
    · simp
  have hA (i : Fin 4) : N * (conj β * α' i - conj b * a' i) = I * (conj β * α) * t i := by
    have h6 := congrArg conj (h4 i)
    have h7 := congrArg conj (ht i)
    simp only [map_mul, map_add, map_sub, conj_conj, conj_I, conj_ofReal] at h6 h7
    linear_combination (N : ℂ) * h6 - a * conj (b' i) * hb + α * conj (β' i) * hβ -
      conj β * α * h7 - b * conj (b' i) * h5
  obtain ⟨x, y, hQ⟩ : ∃ x y : ℝ, conj β * α = x + y * I :=
    ⟨_, _, (re_add_im (conj β * α)).symm⟩
  have h6 : N * (I * t 2 + t 3) = I * (x + y * I) * (t 0 + I * t 1) := by
    linear_combination hA 0 + I * hA 1 - N * conj β * hx1 + N * conj b * hy1 - N * ht 2 +
      N * I * ht 3 + I * (t 0 + I * t 1) * hQ + N * t 3 * I_sq
  have h7 : N * (I * t 0 + t 1) = -(I * (x + y * I) * (t 2 + I * t 3)) := by
    linear_combination -(hA 2 + I * hA 3) + N * conj β * hx2 - N * conj b * hy2 - N * ht 0 +
      N * I * ht 1 - I * (t 2 + I * t 3) * hQ + N * t 1 * I_sq
  have h8 := congrArg re h6
  have h9 := congrArg im h6
  have h10 := congrArg re h7
  have h11 := congrArg im h7
  simp at h8 h9 h10 h11
  have ht0 (i : Fin 4) : t i = 0 := by
    have h12 : (N ^ 2 + x ^ 2 + y ^ 2) * t i = 0 := by
      fin_cases i
      · show _ * t 0 = 0
        linear_combination N * h11 - x * h9 + y * h8
      · show _ * t 1 = 0
        linear_combination N * h10 + y * h9 + x * h8
      · show _ * t 2 = 0
        linear_combination N * h9 + x * h11 - y * h10
      · show _ * t 3 = 0
        linear_combination N * h8 - y * h11 - x * h10
    exact (mul_eq_zero.1 h12).resolve_left (by positivity)
  have h12 : phase β b * N = b * conj β := by
    have h13 : ‖b‖ = ‖β‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), hn, hN]
    rw [phase, h13, ← sq, ← hN, mul_comm, ← real_smul, smul_inv_smul₀ hN0.ne']
  have hN' := ofReal_ne_zero.2 hN0.ne'
  refine Prod.ext ?_ (Prod.ext ?_ (funext fun i => ?_))
  · refine mul_left_cancel₀ hN' ?_
    show N * (phase β b * α - a) = N * 0
    linear_combination α * h12 + b * h5 + a * hb
  · refine mul_left_cancel₀ hN' ?_
    show N * (phase β b * β - b) = N * 0
    linear_combination β * h12 + b * hβ
  · have h13 := congrArg im (ht i)
    rw [ht0 i, ofReal_zero, mul_zero, sub_im, zero_im] at h13
    show (conj β * β' i).im / ‖β‖ ^ 2 - (conj b * b' i).im / ‖b‖ ^ 2 = 0
    rw [hn, ← hN, ← sub_div, h13, zero_div]

private theorem isCompact_jets (C : ℝ) : IsCompact (jets C) := by
  refine (isCompact_closedBall (0 : Jet) C).of_isClosed_subset ?_ fun x hx =>
    mem_closedBall_zero_iff.2 hx.1
  simp only [jets, ofPred_and]
  exact (isClosed_le (by fun_prop) (by fun_prop)).inter ((isClosed_le (by fun_prop)
    (by fun_prop)).inter ((isClosed_eq (by fun_prop) (by fun_prop)).inter
      (isClosed_eq (by fun_prop) (by fun_prop))))

/-- Solutions whose squares are near each other at a point are near each other up to a phase. -/
private theorem exists_norm_difference_le (C : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧
    ∀ x ∈ jets C, ∀ y ∈ jets C, ‖squares x - squares y‖ ≤ δ → ‖difference (x, y)‖ ≤ ε := by
  have h0 {x : Jet} (hx : x ∈ jets C) : x.2.1 ≠ 0 := fun h => by
    have := hx.2.1
    rw [h, norm_zero, mul_zero] at this
    exact this.not_gt zero_lt_one
  have hc : ContinuousOn difference (jets C ×ˢ jets C) := by
    have h1 : ContinuousOn (fun z : Jet × Jet => phase z.1.2.1 z.2.2.1) (jets C ×ˢ jets C) := by
      refine ContinuousOn.smul (f := fun z : Jet × Jet => (‖z.2.2.1‖ * ‖z.1.2.1‖)⁻¹)
        (ContinuousOn.inv₀ (by fun_prop) fun z hz => ?_) (by fun_prop)
      simpa using ⟨h0 hz.2, h0 hz.1⟩
    refine ((h1.mul (by fun_prop)).sub (by fun_prop)).prodMk
      (((h1.mul (by fun_prop)).sub (by fun_prop)).prodMk (continuousOn_pi.2 fun i => ?_))
    exact (ContinuousOn.div (by fun_prop) (by fun_prop) fun z hz => by simpa using h0 hz.1).sub
      (ContinuousOn.div (by fun_prop) (by fun_prop) fun z hz => by simpa using h0 hz.2)
  have hs : Continuous squares := by
    unfold squares
    fun_prop
  have hK := (isCompact_jets C).prod (isCompact_jets C)
  obtain ⟨d, hd, h1⟩ := HybridBand.exists_pos_forall_le
    (hK.of_isClosed_subset (hc.norm.preimage_isClosed_of_isClosed hK.isClosed
      (isClosed_Ici (a := ε))) inter_subset_left)
    (f := fun z : Jet × Jet => ‖squares z.1 - squares z.2‖) (by fun_prop) fun z hz =>
      norm_pos_iff.2 fun h => by
        have h2 := difference_eq_zero (h0 hz.1.1) (h0 hz.1.2) hz.1.1.2.2.1 hz.1.1.2.2.2
          hz.1.2.2.2.1 hz.1.2.2.2.2 (sub_eq_zero.1 h)
        have h3 : ε ≤ ‖difference z‖ := hz.2
        rw [h2, norm_zero] at h3
        exact h3.not_gt hε
  refine ⟨d / 2, by positivity, fun x hx y hy h => ?_⟩
  by_contra! h2
  exact (h1 (x, y) ⟨⟨hx, hy⟩, h2.le⟩).not_gt (h.trans_lt (half_lt_self hd))

private theorem smul_phase (x y : ℂ) : (‖y‖ * ‖x‖) • phase x y = y * conj x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  exact smul_inv_smul₀ (by simp [hx, hy]) _

private theorem norm_phase {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) : ‖phase x y‖ = 1 := by
  rw [phase, norm_smul, norm_mul, norm_conj, norm_inv, norm_mul, norm_norm, norm_norm,
    inv_mul_cancel₀ (by simp [hx, hy])]

/-- The derivative of the angle of a section. -/
private theorem im_conj_mul_covariantDeriv {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {η : ℂ × ℂ → ℂ} {p : ℂ × ℂ}
    (h : η p ≠ 0) (x : ℂ × ℂ) : (conj (η p) * covariantDeriv A η p x).im / ‖η p‖ ^ 2 =
      (conj (η p) * fderiv ℝ η p x).im / ‖η p‖ ^ 2 + A p x := by
  have h1 : conj (η p) * covariantDeriv A η p x =
      conj (η p) * fderiv ℝ η p x + (‖η p‖ ^ 2 * A p x : ℝ) * I := by
    have h2 : conj (η p) * η p = (‖η p‖ ^ 2 : ℝ) := by rw [conj_mul', ofReal_pow]
    rw [covariantDeriv, ofReal_mul, ← h2]
    ring
  rw [h1, add_im, mul_I_im, ofReal_re, add_div, mul_div_cancel_left₀ _ (by simpa using h)]

/-- The derivative of the phase. -/
private theorem im_conj_phase_mul_fderiv {u v : ℂ × ℂ → ℂ} {p : ℂ × ℂ} (hu : DifferentiableAt ℝ u p)
    (hv : DifferentiableAt ℝ v p) (hu0 : u p ≠ 0) (hv0 : v p ≠ 0) (x : ℂ × ℂ) :
    (conj (phase (u p) (v p)) * fderiv ℝ (fun q => phase (u q) (v q)) p x).im =
      (conj (v p) * fderiv ℝ v p x).im / ‖v p‖ ^ 2 -
        (conj (u p) * fderiv ℝ u p x).im / ‖u p‖ ^ 2 := by
  have hu' : HasFDerivAt (fun q => conj (u q)) ((conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ u p)) p :=
    conjCLE.hasFDerivAt.comp p hu.hasFDerivAt
  have h0 : ‖v p‖ * ‖u p‖ ≠ 0 := by simp [hu0, hv0]
  have hn : DifferentiableAt ℝ (fun q => ‖v q‖ * ‖u q‖) p := (hv.norm ℝ hv0).mul (hu.norm ℝ hu0)
  have hg : DifferentiableAt ℝ (fun q => phase (u q) (v q)) p :=
    (hn.inv h0).smul (hv.mul hu'.differentiableAt)
  have h1 := hn.hasFDerivAt.smul hg.hasFDerivAt
  simp only [Pi.smul_def', smul_phase] at h1
  have h2 : v p * conj (fderiv ℝ u p x) + conj (u p) * fderiv ℝ v p x = _ :=
    congrArg (fun L : ℂ × ℂ →L[ℝ] ℂ => L x) ((hv.hasFDerivAt.mul hu').unique h1)
  have h3 := smul_phase (u p) (v p)
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, real_smul] at h2 h3
  set φ := phase (u p) (v p)
  set D := fderiv ℝ (fun q => phase (u q) (v q)) p x
  set n := ‖v p‖ * ‖u p‖ with hn'
  set m := fderiv ℝ (fun q => ‖v q‖ * ‖u q‖) p x
  have h4 : (n ^ 2 : ℝ) * (conj φ * D) + (n * m * ‖φ‖ ^ 2 : ℝ) =
      (‖u p‖ ^ 2 : ℝ) * (conj (v p) * fderiv ℝ v p x) +
        (‖v p‖ ^ 2 : ℝ) * conj (conj (u p) * fderiv ℝ u p x) := by
    have h5 := congrArg conj h3
    have h6 (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = conj z * z := by rw [conj_mul', ofReal_pow]
    rw [ofReal_mul, h6, h6, h6]
    simp only [map_mul, conj_ofReal, conj_conj] at h5 ⊢
    push_cast
    linear_combination -(n * conj φ) * h2 +
      (v p * conj (fderiv ℝ u p x) + conj (u p) * fderiv ℝ v p x) * h5
  have h5 := congrArg im h4
  rw [add_im, add_im, im_ofReal_mul, im_ofReal_mul, im_ofReal_mul, ofReal_im, conj_im] at h5
  rw [div_sub_div _ _ (by simpa using hv0) (by simpa using hu0), eq_div_iff (by simp [hu0, hv0])]
  linear_combination h5

/-- **Solutions with the same squares** are near each other up to a phase, where the second part has
no zero. -/
theorem exists_phase_of_squares (C : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧
    ∀ {U : Set (ℂ × ℂ)} {c : Fin 2 → ℂ × ℂ → ℝ} {w α β : Fin 2 → ℂ × ℂ → ℂ}
      {A : Fin 2 → ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ}, IsOpen U →
      (∀ i, IsSolutionOn 1 (c i) (w i) U (A i) (α i) (β i)) →
      (∀ i, ∀ q ∈ U, |c i q| ≤ C ∧ ‖w i q‖ ≤ C ∧ ‖α i q‖ ≤ C ∧ ‖β i q‖ ≤ C ∧ 1 ≤ C * ‖β i q‖ ∧
        ∀ x, ‖covariantDeriv (A i) (α i) q x‖ ≤ C * ‖x‖ ∧
          ‖covariantDeriv (A i) (β i) q x‖ ≤ C * ‖x‖) →
      (∀ q ∈ U, |‖β 0 q‖ - ‖β 1 q‖| ≤ δ ∧ ‖conj (α 0 q) * β 0 q - conj (α 1 q) * β 1 q‖ ≤ δ) →
        ∃ g : ℂ × ℂ → ℂ, ContDiffOn ℝ ∞ g U ∧ ∀ q, closedBall q 1 ⊆ U → ‖g q‖ = 1 ∧
          ‖g q * α 0 q - α 1 q‖ ≤ ε ∧ ‖g q * β 0 q - β 1 q‖ ≤ ε ∧
          ∀ x, |A 0 q x - (conj (g q) * fderiv ℝ g q x).im - A 1 q x| ≤ ε * ‖x‖ := by
  by_cases hC0 : 0 ≤ C
  swap
  · exact ⟨1, one_pos, fun {U c w α β A} hU h hC _ => ⟨1, contDiffOn_const, fun q hq => (hC0
      ((abs_nonneg _).trans (hC 0 q (hq (mem_closedBall_self zero_le_one))).1)).elim⟩⟩
  obtain ⟨d, hd, h1⟩ := exists_norm_difference_le C (ε := ε / 4) (by positivity)
  set B := 2 * C ^ 3 + 3 * C ^ 2 with hB
  have hB0 : 0 ≤ B := by positivity
  set N := 2 * (2 * B * C + 8 * C ^ 2) with hN
  have hN0 : 0 ≤ N := by positivity
  obtain ⟨r, hr, hr1, hrN⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ N * r / 2 ≤ d / 2 := by
    refine ⟨min 1 (d / (N + 1)), by positivity, min_le_left _ _, ?_⟩
    have h2 : N * min 1 (d / (N + 1)) ≤ (N + 1) * (d / (N + 1)) := by
      gcongr
      · linarith
      · exact min_le_right _ _
    rw [mul_div_cancel₀ _ (by positivity)] at h2
    linarith
  obtain ⟨M, hM, hM0⟩ : ∃ M, 4 * M / r = d / 2 ∧ 0 < M :=
    ⟨r * d / 8, by field_simp; norm_num, by positivity⟩
  have hMd : M ≤ d := by
    rw [div_eq_iff hr.ne'] at hM
    nlinarith
  refine ⟨M / (2 * C + 1), by positivity, fun {U c w α β A} hU h hC hδ => ?_⟩
  have hM1 : M / (2 * C + 1) ≤ M := div_le_self hM0.le (by linarith)
  have hM2 : 2 * C * (M / (2 * C + 1)) ≤ M := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    linarith
  have h2 : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top
  have hA (i) {q} (hq : q ∈ U) := (h i).contDiffOn_form.contDiffAt (hU.mem_nhds hq)
  -- the squares have bounded Laplacians, so their derivatives are near each other
  let P (u : Fin 2 → ℂ × ℂ → ℂ) : Prop := ∀ i, ContDiffOn ℝ ∞ (u i) U ∧ ∀ q ∈ U, ‖u i q‖ ≤ C ∧
    ‖connectionLaplacian (A i) (u i) q‖ ≤ B ∧ ∀ j, ‖covariantDeriv (A i) (u i) q (axis j)‖ ≤ C
  have h3 {u v : Fin 2 → ℂ × ℂ → ℂ} (hu : P u) (hv : P v)
      (huv : ∀ q ∈ U, ‖conj (u 0 q) * v 0 q - conj (u 1 q) * v 1 q‖ ≤ M) {q}
      (hq : closedBall q 1 ⊆ U) (j) :
      ‖conj (covariantDeriv (A 0) (u 0) q (axis j)) * v 0 q +
        conj (u 0 q) * covariantDeriv (A 0) (v 0) q (axis j) -
        (conj (covariantDeriv (A 1) (u 1) q (axis j)) * v 1 q +
          conj (u 1 q) * covariantDeriv (A 1) (v 1) q (axis j))‖ ≤ d := by
    let f (i : Fin 2) (q : ℂ × ℂ) : ℂ := conj (u i q) * v i q
    have hf (i) : ContDiffOn ℝ ∞ (f i) U :=
      (conjCLE.contDiff.comp_contDiffOn (hu i).1).mul (hv i).1
    have hL (i) {q} (hq : q ∈ U) : ‖flatLaplacian (f i) q‖ ≤ 2 * B * C + 8 * C ^ 2 := by
      obtain ⟨k1, k2, k3⟩ := (hu i).2 q hq
      obtain ⟨k4, k5, k6⟩ := (hv i).2 q hq
      rw [flatLaplacian_conj_mul (hA i hq) ((hu i).1.contDiffAt (hU.mem_nhds hq))
        ((hv i).1.contDiffAt (hU.mem_nhds hq))]
      have k7 : ‖∑ j, conj (covariantDeriv (A i) (u i) q (axis j)) *
          covariantDeriv (A i) (v i) q (axis j)‖ ≤ 4 * C ^ 2 := by
        refine (norm_sum_le_of_le _ (n := fun _ => C ^ 2) fun j _ => ?_).trans_eq (by simp)
        rw [norm_mul, norm_conj, sq]
        exact mul_le_mul (k3 j) (k6 j) (norm_nonneg _) hC0
      refine (norm_add₃_le).trans ?_
      rw [norm_mul, norm_mul, norm_mul, norm_conj, norm_conj, norm_ofNat]
      linarith [mul_le_mul k2 k4 (norm_nonneg _) hB0, mul_le_mul k1 k5 (norm_nonneg _) hC0]
    have hqU {q'} (hq' : q' ∈ closedBall q r) : q' ∈ U :=
      hq (closedBall_subset_closedBall hr1 hq')
    have hqU' := hqU (mem_closedBall_self hr.le)
    have hd {f : ℂ × ℂ → ℂ} (hf : ContDiffOn ℝ ∞ f U) : DifferentiableAt ℝ f q :=
      (hf.contDiffAt (hU.mem_nhds hqU')).differentiableAt (by simp)
    have h4 := norm_fderiv_axis_le_of_flatLaplacian hr hU
      ((closedBall_subset_closedBall hr1).trans hq) (f := fun q => f 0 q - f 1 q) (M := M) (N := N)
      (((hf 0).sub (hf 1)).of_le h2) (fun q' hq' => ?_) (fun q' hq' => ?_) j
    · have h5 (i) : fderiv ℝ (f i) q (axis j) = conj (covariantDeriv (A i) (u i) q (axis j)) *
          v i q + conj (u i q) * covariantDeriv (A i) (v i) q (axis j) := by
        obtain ⟨L, hL, h5⟩ := hasFDerivAt_conj_mul (A := A i) (hd (hu i).1) (hd (hv i).1)
        exact congrArg (· (axis j)) hL.fderiv |>.trans (h5 _)
      rw [fderiv_fun_sub (hd (hf 0)) (hd (hf 1)), sub_apply, h5, h5] at h4
      exact h4.trans (by linarith)
    · exact huv q' (hqU hq')
    · have h5 (i) := ((hf i).contDiffAt (hU.mem_nhds (hqU hq'))).of_le h2
      have h6 : flatLaplacian (fun q => -f 1 q) q' = -flatLaplacian (f 1) q' :=
        flatLaplacian_clm_apply (-ContinuousLinearMap.id ℝ ℂ) (h5 1)
      simp only [sub_eq_add_neg]
      rw [flatLaplacian_add (h5 0) (h5 1).neg, h6, ← sub_eq_add_neg]
      exact (norm_sub_le_of_le (hL 0 (hqU hq')) (hL 1 (hqU hq'))).trans_eq (by rw [hN]; ring)
  have hB1 {a : ℝ} {w z z' : ℂ} (ha : |a| ≤ 2 * C ^ 2 + C) (hw : ‖w‖ ≤ C) (hz : ‖z‖ ≤ C)
      (hz' : ‖z'‖ ≤ C) : ‖((1 : ℝ) : ℂ) * (a * z - 2 * w * z')‖ ≤ B := by
    rw [ofReal_one, one_mul]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_mul, norm_real, norm_ofNat, Real.norm_eq_abs]
    linarith [mul_le_mul ha hz (norm_nonneg _) (by positivity),
      mul_le_mul hw hz' (norm_nonneg _) hC0]
  have hα : P α := fun i => ⟨(h i).contDiffOn_first, fun q hq => by
    obtain ⟨k1, k2, k3, k4, k5, k6⟩ := hC i q hq
    refine ⟨k3, ?_, fun j => ((k6 _).1).trans_eq (by rw [norm_axis, mul_one])⟩
    rw [connectionLaplacian_fst (h i) hU hq]
    refine hB1 ?_ (by rwa [norm_conj]) k3 k4
    have := pow_le_pow_left₀ (norm_nonneg _) k3 2
    have := pow_le_pow_left₀ (norm_nonneg _) k4 2
    rw [abs_le] at k1 ⊢
    constructor <;> linarith [sq_nonneg ‖α i q‖, sq_nonneg ‖β i q‖, sq_nonneg C]⟩
  have hβ : P β := fun i => ⟨(h i).contDiffOn_second, fun q hq => by
    obtain ⟨k1, k2, k3, k4, k5, k6⟩ := hC i q hq
    refine ⟨k4, ?_, fun j => ((k6 _).2).trans_eq (by rw [norm_axis, mul_one])⟩
    rw [connectionLaplacian_snd (h i) hU hq]
    refine hB1 ?_ k2 k4 k3
    have := pow_le_pow_left₀ (norm_nonneg _) k3 2
    have := pow_le_pow_left₀ (norm_nonneg _) k4 2
    rw [abs_le] at k1 ⊢
    constructor <;> linarith [sq_nonneg ‖α i q‖, sq_nonneg ‖β i q‖, sq_nonneg C]⟩
  have hββ (q) (hq : q ∈ U) : ‖conj (β 0 q) * β 0 q - conj (β 1 q) * β 1 q‖ ≤ M := by
    have k1 := add_le_add (hC 0 q hq).2.2.2.1 (hC 1 q hq).2.2.2.1
    rw [conj_mul', conj_mul', ← ofReal_pow, ← ofReal_pow, ← ofReal_sub, norm_real, Real.norm_eq_abs,
      sq_sub_sq, abs_mul, abs_of_nonneg (by positivity)]
    exact (mul_le_mul k1 (hδ q hq).1 (abs_nonneg _) (by positivity)).trans (by linarith)
  have hβ0 (i) {q} (hq : q ∈ U) : β i q ≠ 0 := fun h => by
    have := (hC i q hq).2.2.2.2.1
    rw [h, norm_zero, mul_zero] at this
    linarith
  refine ⟨fun q => phase (β 0 q) (β 1 q), ?_, fun q hq => ?_⟩
  · have hn (i) : ContDiffOn ℝ ∞ (fun q => ‖β i q‖) U := (hβ i).1.norm ℝ fun q hq => hβ0 i hq
    exact (((hn 1).mul (hn 0)).inv fun q hq => by simp [hβ0 _ hq]).smul
      ((hβ 1).1.mul (conjCLE.contDiff.comp_contDiffOn (hβ 0).1))
  have hq' := hq (mem_closedBall_self zero_le_one)
  let x (i : Fin 2) : Jet := (α i q, β i q, fun j => covariantDeriv (A i) (α i) q (axis j),
    fun j => covariantDeriv (A i) (β i) q (axis j))
  have hx (i) : x i ∈ jets C := by
    obtain ⟨k1, k2, k3, k4, k5, k6⟩ := hC i q hq'
    have k7 := (h i).dbarAlong_fst q hq'
    have k8 := (h i).dbarAlong_snd q hq'
    simp only [dbarAlong, delAlong, Prod.smul_mk, smul_eq_mul, mul_one, mul_zero] at k7 k8
    exact ⟨norm_prod_le_iff.2 ⟨k3, norm_prod_le_iff.2 ⟨k4, norm_prod_le_iff.2
      ⟨(pi_norm_le_iff_of_nonneg hC0).2 fun j => ((hα i).2 q hq').2.2 j,
        (pi_norm_le_iff_of_nonneg hC0).2 fun j => ((hβ i).2 q hq').2.2 j⟩⟩⟩, k5, k7, k8⟩
  obtain ⟨k1, k2⟩ := norm_prod_le_iff.1 (h1 (x 0) (hx 0) (x 1) (hx 1) (norm_prod_le_iff.2
    ⟨(hββ q hq').trans hMd, norm_prod_le_iff.2 ⟨((hδ q hq').2.trans hM1).trans hMd,
      norm_prod_le_iff.2 ⟨(pi_norm_le_iff_of_nonneg hd.le).2 (h3 hβ hβ hββ hq),
        (pi_norm_le_iff_of_nonneg hd.le).2 (h3 hα hβ (fun q hq => (hδ q hq).2.trans hM1) hq)⟩⟩⟩))
  obtain ⟨k2, k3⟩ := norm_prod_le_iff.1 k2
  refine ⟨norm_phase (hβ0 0 hq') (hβ0 1 hq'), k1.trans (by linarith), k2.trans (by linarith),
    fun y => ?_⟩
  have hd (i) : DifferentiableAt ℝ (β i) q :=
    ((hβ i).1.contDiffAt (hU.mem_nhds hq')).differentiableAt (by simp)
  let L : ℂ × ℂ →L[ℝ] ℝ := A 0 q - imCLM.comp (conj (phase (β 0 q) (β 1 q)) •
    fderiv ℝ (fun q => phase (β 0 q) (β 1 q)) q) - A 1 q
  have hL (j) : |L (axis j)| ≤ ε / 4 := by
    refine (congrArg abs ?_).trans_le ((pi_norm_le_iff_of_nonneg (by positivity)).1 k3 j)
    have k4 := im_conj_phase_mul_fderiv (hd 0) (hd 1) (hβ0 0 hq') (hβ0 1 hq') (axis j)
    refine (congrArg (A 0 q (axis j) - · - A 1 q (axis j)) k4).trans (Eq.trans ?_ (congrArg₂ (· - ·)
      (im_conj_mul_covariantDeriv (A := A 0) (hβ0 0 hq') (axis j))
      (im_conj_mul_covariantDeriv (A := A 1) (hβ0 1 hq') (axis j))).symm)
    ring
  have k4 : L y = y.1.re * L (axis 0) + y.1.im * L (axis 1) + y.2.re * L (axis 2) +
      y.2.im * L (axis 3) := by
    have k5 : y = y.1.re • axis 0 + y.1.im • axis 1 + y.2.re • axis 2 + y.2.im • axis 3 := by
      ext <;> simp [axis]
    conv_lhs => rw [k5]
    simp only [map_add, map_smul, smul_eq_mul]
  have k5 {a : ℝ} (ha : |a| ≤ ‖y‖) (j) := abs_le.1 ((abs_mul a (L (axis j))).trans_le
    (mul_le_mul ha (hL j) (abs_nonneg _) (norm_nonneg _)))
  have k6 := k5 ((abs_re_le_norm y.1).trans (norm_fst_le y)) 0
  have k7 := k5 ((abs_im_le_norm y.1).trans (norm_fst_le y)) 1
  have k8 := k5 ((abs_re_le_norm y.2).trans (norm_snd_le y)) 2
  have k9 := k5 ((abs_im_le_norm y.2).trans (norm_snd_le y)) 3
  show |L y| ≤ _
  rw [k4, abs_le]
  constructor <;> linarith

end SeibergWitten.MovingField
