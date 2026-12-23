/-
The field of a guide near the edge of a disc.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EdgeFront
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ThinGuide

/-!
# The field of a guide in the front

A guide leads a moving curve from the edge of a holomorphic disc to a handle of the size `μ`. We
show that for small `μ` its field is near the lines, up to the time `μ`.

## Main results

* `SeibergWitten.HeegaardPlug.IsSqueeze.exists_isThinGuide`: the curves are nearly holomorphic.
* `SeibergWitten.HeegaardPlug.IsSqueeze.exists_form_edgeGuide_eq`: the one-forms.
* `SeibergWitten.HeegaardPlug.IsSqueeze.exists_stripNorm_le_of_ge`: the field in the front.
-/

open Complex Filter FloerAnalysis Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {w δ σ : ℝ} {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {P : ℂ → S} {ν : ℂ × ℝ → ℂ}

/-- The integral of the quarter turn over all later times is smooth. -/
private theorem contDiff_integral (hν : IsSqueeze w δ P ν) (hw : 0 < w) (hδ : 0 < δ) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => ∫ t in Ioi p.2, ν (p.1, t) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  obtain ⟨B, hB⟩ := hν.exists_derivBoundAt_integral hw hδ p.2 p.2
  exact (hB p.1 p.2 ⟨le_rfl, le_rfl⟩).contDiffAt

/-- The derivative of the integral of the quarter turn over all later times. -/
private theorem hasDerivAt_integral (hν : IsSqueeze w δ P ν) (hδ : 0 < δ) (x τ : ℝ) :
    HasDerivAt (fun τ => ∫ t in Ioi τ, ν (x, t)) (-ν (x, τ)) τ := by
  have h1 : Continuous fun t : ℝ => ν (x, t) :=
    (hν.contDiff_ofReal hδ).continuous.comp (Continuous.prodMk_right x)
  have h2 := (h1.integral_hasStrictDerivAt 0 τ).hasDerivAt.const_sub (∫ t in Ioi (0 : ℝ), ν (x, t))
  refine h2.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  rw [eq_sub_iff_add_eq', intervalIntegral.integral_interval_add_Ioi (hν.integrableOn hδ x 0)
    (hν.integrableOn hδ x s)]

/-- **Guides in thin layers**: a family of curves that are moved in the direction of the quarter
turn, up to an error of order two. The error falls with the speed of the curves. -/
theorem IsSqueeze.exists_isThinGuide {ι : Type*} {μ : ι → ℝ} {E : ι → Guide} {θ : ι → ℝ → ℝ}
    {R : ι → ℝ × ℝ → ℂ} (hν : IsSqueeze w δ P ν) (hw : 0 < w) (hδ : 0 < δ) (hμ : ∀ i, μ i ∈ Ioo 0 1)
    (hE : ∀ i, (E i).sign = σ ∧ (E i).period = w)
    (hEν : ∀ i z, |z.im| < δ → ∀ τ ∈ Ioo (0 : ℝ) 2, (E i).turn (z, μ i * τ) = ν (z, τ))
    (hθd : ∀ i, Differentiable ℝ (θ i))
    (hθ : HasUniformDerivBounds ⊤ (fun i x => θ i x.1) thinLayer)
    (hθ' : HasUniformDerivBounds ⊤ (fun i x => deriv (θ i) x.1) thinLayer)
    (hR : HasUniformDerivBounds ⊤ R thinLayer)
    (hξ : ∀ i, ∀ x ∈ thinLayer, (E i).curve (x.1, μ i * x.2) = θ i x.1 +
      μ i * σ * deriv (θ i) x.1 * (∫ t in Ioi x.2, ν (θ i x.1, t)) + μ i ^ 2 * R i x) :
    ∃ ε > 0, ∃ ξ b e : {i // μ i < ε} → ℝ × ℝ → ℂ,
      IsThinGuide w δ σ ν (fun i : {i // μ i < ε} => μ i) (fun i => E i) ξ b e ∧
      ∀ c : ℝ, HasThinBounds (fun s => Real.exp (c * s)) (fun i x => deriv (θ i) x.1) →
        HasThinBounds (fun s => Real.exp (c * s)) R →
          HasThinBounds (fun s => Real.exp (c * s)) e := by
  have ho : UniqueDiffOn ℝ thinLayer := isOpen_thinLayer.uniqueDiffOn
  have hμ1 : HasUniformDerivBounds ⊤ (fun i (_ : ℝ × ℝ) => μ i) thinLayer :=
    .of_const (C := 1) fun i => by
      rw [Real.norm_of_nonneg (hμ i).1.le]
      exact (hμ i).2.le
  have hτ : HasUniformDerivBounds ⊤ (fun (_ : ι) x => x.2) thinLayer :=
    ((HasUniformDerivBounds.of_clm (ContinuousLinearMap.id ℝ ℝ) (Metric.isBounded_Ioo 0 2)
      isOpen_Ioo.uniqueDiffOn).comp_affine isOpen_Ioo.uniqueDiffOn ho
      (fun _ => ContinuousLinearMap.snd ℝ ℝ ℝ) (fun _ => 0) (fun _ => le_rfl)
      fun _ x hx => by simpa using hx.2).congr fun _ _ _ => by simp
  have hM := (hθ.prodMk hτ ho).comp_contDiff ho (contDiff_integral hν hw hδ)
  let G (i : ι) (x : ℝ × ℝ) : ℂ :=
    σ * deriv (θ i) x.1 * (∫ t in Ioi x.2, ν (θ i x.1, t)) + μ i * R i x
  have hG : HasUniformDerivBounds ⊤ G thinLayer := by
    refine ((hθ'.prodMk (hM.prodMk (hμ1.prodMk hR ho) ho) ho).comp_contDiff ho
      (φ := fun p : ℝ × ℂ × ℝ × ℂ => (σ * p.1) • p.2.1 + p.2.2.1 • p.2.2.2)
      (by fun_prop)).congr fun i x _ => ?_
    simp [G]
  obtain ⟨K, hK, hK1⟩ := hG.exists_norm_le
  have hε : 0 < δ / (2 * (K + 1)) := by positivity
  refine ⟨_, hε, ?_⟩
  let ι' := {i // μ i < δ / (2 * (K + 1))}
  let j : ι' → ι := Subtype.val
  let ξ (i : ι') (x : ℝ × ℝ) : ℂ := θ i x.1 + μ i * G i x
  have hξδ (i : ι') (x : ℝ × ℝ) (hx : x ∈ thinLayer) : |(ξ i x).im| ≤ δ / 2 := by
    have h1 := (hμ i).1
    have h2 : μ i * (K + 1) ≤ δ / 2 := by
      have := i.2.le
      rw [le_div_iff₀ (by positivity)] at this
      linarith
    simp only [ξ, add_im, ofReal_im, im_ofReal_mul, zero_add]
    rw [abs_mul, abs_of_pos h1]
    refine (mul_le_mul_of_nonneg_left ((abs_im_le_norm _).trans (hK1 i x hx)) h1.le).trans ?_
    linarith
  have hVo : IsOpen ({z : ℂ | |z.im| < δ} ×ˢ (univ : Set ℝ)) :=
    (isOpen_lt (continuous_abs.comp continuous_im) continuous_const).prod isOpen_univ
  have hCc : IsClosed ({z : ℂ | |z.im| ≤ δ / 2} ×ˢ (univ : Set ℝ)) :=
    (isClosed_le (continuous_abs.comp continuous_im) continuous_const).prod isClosed_univ
  have hCV : {z : ℂ | |z.im| ≤ δ / 2} ×ˢ (univ : Set ℝ) ⊆ {z : ℂ | |z.im| < δ} ×ˢ univ :=
    prod_mono (fun z hz => lt_of_le_of_lt hz (half_lt_self hδ)) subset_rfl
  have hconv : Convex ℝ ({z : ℂ | |z.im| ≤ δ / 2} ×ˢ (univ : Set ℝ)) := by
    have h1 : Convex ℝ {x : ℝ | |x| ≤ δ / 2} := by
      simpa [Metric.closedBall, Real.dist_eq] using convex_closedBall (0 : ℝ) (δ / 2)
    exact (h1.linear_preimage imCLM.toLinearMap).prod convex_univ
  have hθ1 : HasUniformDerivBounds ⊤ (fun i x => (θ i x.1 : ℂ)) thinLayer :=
    hθ.clm_comp ofRealCLM ho
  have hξ1 : HasUniformDerivBounds ⊤ ξ thinLayer := by
    refine (((hθ1.prodMk (hμ1.prodMk hG ho) ho).comp_contDiff ho
      (φ := fun p : ℂ × ℝ × ℂ => p.1 + p.2.1 • p.2.2) (by fun_prop)).comp_index j).congr
      fun i x _ => ?_
    simp [ξ, j]
  obtain ⟨h, hh, hh1⟩ := HasUniformDerivBounds.exists_eq_add_smul (φ := ν)
    (f := fun (i : ι') x => ((θ i x.1 : ℂ), x.2)) (g := fun i x => (G i x, 0)) (a := fun i => μ i)
    (A := 1) ((hθ1.prodMk hτ ho).comp_index j)
    ((hG.comp_index j).prodMk (.of_const (C := 0) fun _ => by simp) ho) ho
    (convex_univ.prod (convex_Ioo _ _)) hVo hν.contDiffOn hCc hconv hCV
    (fun i => by rw [abs_of_nonneg (hμ i).1.le]; exact (hμ i).2.le)
    (fun i x hx => ⟨by simpa using (half_pos hδ).le, trivial⟩)
    fun i x hx => ⟨by simpa [ξ] using hξδ i x hx, trivial⟩
  have hq {g : ι' → ℝ × ℝ → ℂ} (hg : HasUniformDerivBounds ⊤ g thinLayer) :
      HasUniformDerivBounds ⊤ (fun i x => quarterTurn (ν (ξ i x, x.2)) (g i x)) thinLayer := by
    refine ((hξ1.prodMk (hτ.comp_index j) ho).prodMk hg ho).comp_contDiffOn
      ho (φ := fun p : (ℂ × ℝ) × ℂ => quarterTurn (ν p.1) p.2)
      (hVo.prod isOpen_univ) (fun p hp => ?_) (hCc.prod isClosed_univ) (prod_mono hCV subset_rfl)
      fun i x hx => ⟨⟨hξδ i x hx, trivial⟩, trivial⟩
    exact (contDiffAt_quarterTurn (hν.im_pos _ _ hp.1.1).ne' p.2).comp_contDiffWithinAt p
      (((hν.contDiffOn.comp contDiffOn_fst fun _ hp => hp.1) p hp).prodMk contDiffWithinAt_snd)
  have hG1 (i : ι) {x : ℝ × ℝ} (hx : x ∈ thinLayer) : HasFDerivAt (G i) (fderiv ℝ (G i) x) x :=
    (((hG.1 i).contDiffAt (isOpen_thinLayer.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have hξd (i : ι') {x : ℝ × ℝ} (hx : x ∈ thinLayer) (v : ℝ × ℝ) :
      fderiv ℝ (ξ i) x v = v.1 * deriv (θ i) x.1 + μ i * fderiv ℝ (G i) x v := by
    have h1 := (hθd i x.1).hasDerivAt.ofReal_comp.hasFDerivAt.comp x
      (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))
    have h2 : HasFDerivAt (ξ i) _ x := h1.add ((hG1 i hx).const_mul (μ i : ℂ))
    rw [h2.fderiv]
    simp
  let e (i : ι') (x : ℝ × ℝ) : ℂ := fderiv ℝ (R i) x (0, 1) + σ * deriv (θ i) x.1 * h i x +
    σ * quarterTurn (ν (ξ i x, x.2)) (fderiv ℝ (G i) x (1, 0))
  have he (c : ℝ) (hcθ : HasThinBounds (fun s => Real.exp (c * s)) fun i x => deriv (θ i) x.1)
      (hcR : HasThinBounds (fun s => Real.exp (c * s)) R) :
      HasThinBounds (fun s => Real.exp (c * s)) e := by
    have hcG : HasThinBounds (fun s => Real.exp (c * s)) G := by
      refine ((hcθ.prodMk (hM.prodMk (hμ1.prodMk hcR ho) ho) ho).comp_contDiff ho
        (φ := fun p : ℝ × ℂ × ℝ × ℂ => (σ * p.1) • p.2.1 + p.2.2.1 • p.2.2.2)
        (by fun_prop)).congr fun i x _ => ?_
      simp only [G, real_smul, smul_eq_mul]
      push_cast
      ring
    refine ((((hcR.fderiv_snd hR).comp_index j).prodMk ((hcθ.comp_index j).prodMk (hh.prodMk
      (hq ((bounds_exp_smul_fderiv isOpen_thinLayer hG hcG).comp_index j)) ho) ho)
        ho).comp_contDiff ho (φ := fun p : ℂ × ℝ × ℂ × ℂ => p.1 + (σ * p.2.1) • p.2.2.1 +
          σ • p.2.2.2) (by fun_prop)).congr fun i x _ => ?_
    simp only [e, j, real_smul, smul_eq_mul, quarterTurn_ofReal_mul]
    push_cast
    ring
  refine ⟨ξ, fun i x => fderiv ℝ (G i) x (0, 1), e, {
      pos := hδ
      contDiffOn_turn := hν.contDiffOn
      im_pos := hν.im_pos
      mem_Ioo := fun i => hμ i
      sign_eq := fun i => (hE i).1
      period_eq := fun i => (hE i).2
      turn_eq := fun i z τ hz hτ => hEν i z hz τ hτ
      curve_eq := fun i x hx => ?_
      abs_im_le := hξδ
      bounds_curve := hξ1
      bounds_speed := (hG.fderiv_apply isOpen_thinLayer (0, 1)).comp_index j
      bounds_error := by
        simpa [HasThinBounds] using he 0 (by simpa [HasThinBounds]) (by simpa [HasThinBounds])
      fderiv_eq := fun i x hx => ?_
      equation := fun i x hx => ?_ }, he⟩
  · rw [hξ i x hx]
    simp only [ξ, G]
    ring
  · simp [hξd i hx]
  · have h1 : HasFDerivAt (R i) (fderiv ℝ (R i) x) x :=
      (((hR.1 i).contDiffAt (isOpen_thinLayer.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
    have h2 : HasDerivAt (fun t : ℝ => (x.1, t)) ((0 : ℝ), (1 : ℝ)) x.2 :=
      (hasDerivAt_const x.2 x.1).prodMk (hasDerivAt_id x.2)
    have h3 : fderiv ℝ (G i) x (0, 1) =
        σ * deriv (θ i) x.1 * -ν (θ i x.1, x.2) + μ i * fderiv ℝ (R i) x (0, 1) := by
      refine ((hG1 i hx).comp_hasDerivAt x.2 h2).unique ?_
      exact ((hasDerivAt_integral hν hδ (θ i x.1) x.2).const_mul (σ * deriv (θ i) x.1 : ℂ)).add
        ((h1.comp_hasDerivAt x.2 h2).const_mul (μ i : ℂ))
    have h4 : ν (ξ i x, x.2) = ν (θ i x.1, x.2) + μ i * h i x := by simpa [ξ] using hh1 i x hx
    have h5 (N a : ℂ) (t m : ℝ) : quarterTurn N (t + m * a) = t * N + m * quarterTurn N a := by
      simp only [quarterTurn, add_re, add_im, ofReal_re, ofReal_im, re_ofReal_mul, im_ofReal_mul]
      push_cast
      ring
    rw [hξd i hx]
    simp only [h3, h4, h5, e, ofReal_one, one_mul]
    ring

/-- Exponential factors are balanced by exponential bounds. -/
private theorem hasThinBounds_exp {ι Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {B : ℕ → ℝ} {κ c : ℝ} (hc : c ∈ Icc (-κ) κ) {f : ι → ℝ × ℝ → Y}
    (hf : ∀ i, ∀ x ∈ thinLayer, DerivBoundAt B (Real.exp (-κ * |x.1|)) (f i) x) :
    HasThinBounds (fun s => Real.exp (c * s)) f := by
  let g (x : ℝ × ℝ) : ℝ := Real.exp (c * x.1)
  have hg (x : ℝ × ℝ) :
      DerivBoundAt (fun k => ‖iteratedFDeriv ℝ k g 0‖) (Real.exp (c * x.1)) g x := by
    have h1 : ContDiff ℝ ∞ g := by fun_prop
    refine ⟨h1.contDiffAt, fun k => ?_⟩
    have h2 : g = fun y => Real.exp (c * x.1) • g (y - x) := by
      ext y
      simp only [g, smul_eq_mul, ← Real.exp_add, Prod.fst_sub]
      congr 1
      ring
    conv_lhs => rw [h2]
    rw [iteratedFDeriv_const_smul_apply', iteratedFDeriv_comp_sub, sub_self, norm_smul,
      Real.norm_eq_abs, Real.abs_exp, mul_comm]
    exact (h1.comp (contDiff_id.sub contDiff_const)).contDiffAt.of_le
      (WithTop.coe_le_coe.2 le_top)
  obtain ⟨B', hB'⟩ := DerivBoundAt.exists_bilinear (E := ℝ × ℝ)
    (ContinuousLinearMap.lsmul ℝ ℝ (E := Y)) (fun k => ‖iteratedFDeriv ℝ k g 0‖) B
  refine .of_derivBoundAt (w := fun x => Real.exp (c * x.1) * Real.exp (-κ * |x.1|))
    isOpen_thinLayer (fun x _ => ?_) fun i x hx => hB' (hg x) (hf i x hx)
  rw [← Real.exp_add, Real.abs_exp, Real.exp_le_one_iff]
  cases abs_cases x.1 <;> nlinarith [hc.1, hc.2]

/-- The lengths in the front are comparable to norms. -/
private theorem stripNorm_le_and {h c : ℝ} (hh : 0 < h) (hc : 1 ≤ c) (h1 : h ≤ c) (h2 : h⁻¹ ≤ c)
    (u : ℂ × ℝ) : stripNorm h u ≤ 3 * c * ‖u‖ ∧ ‖u‖ ≤ c * stripNorm h u := by
  have h3 : 0 < √h := Real.sqrt_pos.2 hh
  have hcc : c ≤ c ^ 2 := le_self_pow₀ hc two_ne_zero
  have h4 : √h ≤ c := Real.sqrt_le_left (by positivity) |>.2 (h1.trans hcc)
  have h5 : (√h)⁻¹ ≤ c := by
    rw [← Real.sqrt_inv]
    exact Real.sqrt_le_left (by positivity) |>.2 (h2.trans hcc)
  have h6 : |u.1.re| ≤ ‖u‖ := (abs_re_le_norm _).trans (norm_fst_le u)
  have h7 : |u.1.im| ≤ ‖u‖ := (abs_im_le_norm _).trans (norm_fst_le u)
  have h8 : |u.2| ≤ ‖u‖ := norm_snd_le u
  rw [stripNorm, div_eq_inv_mul]
  constructor
  · have h9 := mul_le_mul h4 h6 (abs_nonneg _) (h3.le.trans h4)
    have h10 := mul_le_mul h5 h7 (abs_nonneg _) ((inv_pos.2 h3).le.trans h5)
    have h11 := mul_le_mul hc h8 (abs_nonneg _) (zero_le_one.trans hc)
    linarith
  · have h9 : |u.1.re| ≤ c * (√h * |u.1.re|) := by
      rw [← mul_assoc]
      refine le_mul_of_one_le_left (abs_nonneg _) ?_
      have := mul_le_mul_of_nonneg_right h5 h3.le
      rwa [inv_mul_cancel₀ h3.ne'] at this
    have h10 : |u.1.im| ≤ c * ((√h)⁻¹ * |u.1.im|) := by
      rw [← mul_assoc]
      refine le_mul_of_one_le_left (abs_nonneg _) ?_
      have := mul_le_mul_of_nonneg_right h4 (inv_pos.2 h3).le
      rwa [mul_inv_cancel₀ h3.ne'] at this
    have h11 : |u.2| ≤ c * |u.2| := le_mul_of_one_le_left (abs_nonneg _) hc
    have h12 : ‖u‖ ≤ |u.1.re| + |u.1.im| + |u.2| := max_le
      ((Complex.norm_le_abs_re_add_abs_im _).trans (le_add_of_nonneg_right (abs_nonneg _)))
      (le_add_of_nonneg_left (by positivity))
    linarith

/-- **The one-forms of guides in the front.** They fall with the speed of the edges. -/
theorem IsSqueeze.exists_form_edgeGuide_eq {κ ℓ : ℝ} (hν : IsSqueeze w δ P ν) (hw : 0 < w)
    (hδ : 0 < δ)
    (hP : ∀ z : ℂ, |z.im| < δ → Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P z))
    (hσ : σ = 1 ∨ σ = -1) (hκ : 0 < κ) (hℓ : 0 < ℓ) (C : ℕ → ℝ) {d : ℝ} (hd : 2 < d)
    (H : Handle w d) :
    ∃ k ε : ℝ, 0 < k ∧ 0 < ε ∧ ∃ A : {q : ℝ × ℝ × (ℝ × ℝ → ℂ) // q.1 ∈ Ioo 0 ε ∧
        IsEdge σ κ ℓ C ν q.2.2 ∧ IsNeck H q.1 q.2.1 ν} → ℝ × ℂ × ℝ → ℝ × ℝ,
      (∀ c ∈ Icc (-κ) κ, HasUniformDerivBounds ⊤ (fun i x => Real.exp (c * x.1) • A i x)
        (thinStrip (k + 1))) ∧
      ∀ i, let μ := i.1.1
        let h := neckHeight H.stretch μ i.1.2.1
        let E := edgeGuide w σ μ d i.1.2.1 ν h i.1.2.2
        μ < 1 ∧ (∀ τ < 2, h (μ * τ) = k * Real.exp (-2 * τ)) ∧
        (∀ x ∈ thinStrip (k + 1),
          E.form (x.1, x.2.1, μ * x.2.2) = (μ ^ 2 * (A i x).1, μ * (A i x).2)) ∧
        ∀ x ∈ thinLayer, 0 < (E.vector (x.1, μ * x.2)).2 ∧
          E.pairing (x.1, μ * x.2) ((fderiv ℝ E.curve (x.1, μ * x.2) (0, 1)).im * I, 1) ≠ 0 := by
  obtain ⟨B, hB⟩ := hν.exists_edgeCurve_eq hP hδ hσ hℓ C hd H (κ := κ)
  obtain ⟨k, hk, hkν, hneck⟩ := hν.exists_neckHeight_eq hδ H
  obtain ⟨ε₀, hε₀, h0⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    ((hB.and (hneck (d + 3) 1 one_pos)).and (nhdsWithin_le_nhds (gt_mem_nhds one_pos)))
  replace hε₀ : 0 < ε₀ := hε₀
  let ι₀ := {q : ℝ × ℝ × (ℝ × ℝ → ℂ) //
    q.1 ∈ Ioo 0 ε₀ ∧ IsEdge σ κ ℓ C ν q.2.2 ∧ IsNeck H q.1 q.2.1 ν}
  let μ₀ (i : ι₀) : ℝ := i.1.1
  let h (i : ι₀) : ℝ → ℝ := neckHeight H.stretch (μ₀ i) i.1.2.1
  let E (i : ι₀) : Guide := edgeGuide w σ (μ₀ i) d i.1.2.1 ν (h i) i.1.2.2
  have hμ₀ (i : ι₀) : μ₀ i ∈ Ioo 0 1 := ⟨i.2.1.1, (h0 i.2.1).2⟩
  have hh (i : ι₀) (τ : ℝ) (hτ : τ < 2) : h i (μ₀ i * τ) = k * Real.exp (-2 * τ) := by
    obtain ⟨h1, h2, -⟩ := (h0 i.2.1).1.2 i.1.2.1 i.2.2.2
    have h3 : 0 < i.1.1 := i.2.1.1
    refine (h2 _ (by simp only [μ₀]; nlinarith)).trans ?_
    rw [mul_left_comm, mul_div_cancel_left₀ _ h3.ne']
  have hE (i : ι₀) (z : ℂ) (hz : |z.im| < δ) (τ : ℝ) (hτ : τ ∈ Ioo (0 : ℝ) 2) :
      (E i).turn (z, μ₀ i * τ) = ν (z, τ) := by
    have h3 : 0 < μ₀ i := i.2.1.1
    change (if μ₀ i * τ < μ₀ i then ν (z, μ₀ i * τ / μ₀ i) else h i (μ₀ i * τ) * I) = ν (z, τ)
    split_ifs with h4
    · rw [mul_div_cancel_left₀ _ h3.ne']
    · rw [hh i τ hτ.2, hkν z τ hz (by nlinarith)]
      push_cast
      rfl
  choose R hR using fun i : ι₀ => (h0 i.2.1).1.1 i.1.2.1 i.1.2.2 i.2.2.1 i.2.2.2
  let θ (i : ι₀) (s : ℝ) : ℝ := (i.1.2.2 (s, 0)).re
  have hθ : HasUniformDerivBounds ⊤ (fun i x => θ i x.1) thinLayer :=
    .of_derivBoundAt (w := fun _ => 1) isOpen_thinLayer (by simp)
      fun i x _ => i.2.2.1.derivBoundAt_re hκ.le hℓ x.1 x.2
  have hθ' (c : ℝ) (hc : c ∈ Icc (-κ) κ) :
      HasThinBounds (fun s => Real.exp (c * s)) fun i x => deriv (θ i) x.1 := by
    have h1 : HasThinBounds (fun s => Real.exp (c * s)) fun i x => ((deriv (θ i) x.1 : ℝ) : ℂ) :=
      hasThinBounds_exp hc fun i x _ => i.2.2.1.derivBoundAt_deriv hℓ x.1 x.2
    refine (h1.clm_comp reCLM isOpen_thinLayer.uniqueDiffOn).congr fun i x _ => ?_
    simp only [reCLM_apply, smul_re, ofReal_re]
  have hR1 (c : ℝ) (hc : c ∈ Icc (-κ) κ) : HasThinBounds (fun s => Real.exp (c * s)) R :=
    hasThinBounds_exp hc fun i x hx => (hR i x.1 x.2 ⟨by linarith [hx.2.1], hx.2.2⟩).1
  have hθd (i : ι₀) : Differentiable ℝ (θ i) := fun s =>
    ((i.2.2.1.derivBoundAt_re hκ.le hℓ s 0).contDiffAt.comp s
      (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
  have hξ (i : ι₀) (x : ℝ × ℝ) (hx : x ∈ thinLayer) : (E i).curve (x.1, μ₀ i * x.2) = θ i x.1 +
      μ₀ i * σ * deriv (θ i) x.1 * (∫ t in Ioi x.2, ν (θ i x.1, t)) + μ₀ i ^ 2 * R i x :=
    (hR i x.1 x.2 ⟨by linarith [hx.2.1], hx.2.2⟩).2
  have hκ0 : (0 : ℝ) ∈ Icc (-κ) κ := ⟨by linarith, hκ.le⟩
  obtain ⟨ε₁, hε₁, ξ, b, e, hF, he⟩ :=
    hν.exists_isThinGuide (σ := σ) hw hδ hμ₀ (fun i => ⟨rfl, rfl⟩) hE hθd hθ
      (by simpa [HasThinBounds] using hθ' 0 hκ0) (by simpa [HasThinBounds] using hR1 0 hκ0) hξ
  obtain ⟨ε₂, hε₂, A, hA, hA1, hA2⟩ := hF.exists_form_eq (k + 1)
  refine ⟨k, min ε₀ (min ε₁ ε₂), hk, lt_min hε₀ (lt_min hε₁ hε₂), fun i => A ⟨⟨⟨i.1,
    ⟨i.2.1.1, i.2.1.2.trans_le (min_le_left _ _)⟩, i.2.2⟩,
      i.2.1.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩,
        i.2.1.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩, fun c hc =>
          (hA _ (he c (hθ' c hc) (hR1 c hc))).comp_index _, fun i => ?_⟩
  have h1 : i.1.1 < ε₀ := i.2.1.2.trans_le (min_le_left _ _)
  have h2 : i.1.1 < ε₁ := i.2.1.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have h3 : i.1.1 < ε₂ := i.2.1.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  let i₀ : ι₀ := ⟨i.1, ⟨i.2.1.1, h1⟩, i.2.2⟩
  exact ⟨(hμ₀ i₀).2, hh i₀, hA1 ⟨⟨i₀, h2⟩, h3⟩, hA2 ⟨i₀, h2⟩ h3⟩

/-- **The field of a guide in the front** is near the lines. -/
theorem IsSqueeze.exists_stripNorm_le_of_ge {κ ℓ : ℝ} (hν : IsSqueeze w δ P ν) (hw : 0 < w)
    (hδ : 0 < δ)
    (hP : ∀ z : ℂ, |z.im| < δ → Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P z))
    (hσ : σ = 1 ∨ σ = -1) (hκ : 0 < κ) (hℓ : 0 < ℓ) (C : ℕ → ℝ) {d : ℝ} (hd : 2 < d)
    (H : Handle w d) :
    ∃ K η₁ : ℝ, 0 < η₁ ∧ ∀ η ∈ Ioc 0 η₁, ∃ K' : ℝ, ∀ᶠ μ in 𝓝[>] 0, ∀ D f,
      IsEdge σ κ ℓ C ν f → IsNeck H μ D ν →
      let h := neckHeight H.stretch μ D
      let E := edgeGuide w σ μ d D ν h f
      let φ := E.cutForm fun t => η * h t / 2
      ContDiffOn ℝ ∞ φ (univ ×ˢ (guideStrip η D h ∩ {p | p.2 < 2 * μ})) ∧
      (∀ s, ∀ p ∈ guideStrip η D h, p.2 ≤ μ →
        stripNorm (h p.2) (curlField φ (s, p) - (0, 1)) ≤ K' * μ) ∧
      (∀ s, ∀ p ∈ guideStrip (η / 2) D h, p.2 ≤ μ →
        stripNorm (h p.2) (curlField φ (s, p) - (0, 1)) ≤ K * μ ∧
        ∀ (x : ℝ) (u : ℂ × ℝ), stripNorm (h p.2) (fderiv ℝ (curlField φ) (s, p) (x, u)) ≤
          K * (|x| + stripNorm (h p.2) u)) ∧
      ∀ s, ∀ t ∈ Ioc 0 μ, 0 < (E.vector (s, t)).2 ∧
        E.pairing (s, t) ((fderiv ℝ E.curve (s, t) (0, 1)).im * I, 1) ≠ 0 := by
  obtain ⟨k, ε, hk, hε, A, hA, hE⟩ := hν.exists_form_edgeGuide_eq hw hδ hP hσ hκ hℓ C hd H
  replace hA := hA 0 ⟨by linarith, hκ.le⟩
  simp only [zero_mul, Real.exp_zero, one_smul] at hA
  obtain ⟨K, hK, hK1⟩ := exists_norm_curlField_le (fun i => ⟨i.2.1.1, (hE i).1⟩) hA
    fun i => (hE i).2.2.1
  let c : ℝ := 1 + k + Real.exp 2 / k
  have hc : 1 ≤ c := by
    have : 0 ≤ Real.exp 2 / k := by positivity
    simp only [c]
    linarith
  refine ⟨3 * c ^ 2 * K, 1, one_pos, fun η hη => ?_⟩
  have hη0 := hη.1
  -- the form, cut off
  have hA' : HasUniformDerivBounds ⊤ (fun i x => Real.smoothTransition
      (2 - (x.2.1.im / (η * (k * Real.exp (-2 * x.2.2)) / 2)) ^ 2) • A i x)
      (thinStrip (k + 1)) := by
    have ho := (isOpen_thinStrip (k + 1)).uniqueDiffOn (𝕜 := ℝ)
    have h1 := Real.smoothTransition.contDiff (n := ⊤)
    refine (((bounds_thinStrip (k + 1)).prodMk hA ho).comp_contDiff ho
      (φ := fun q : (ℝ × ℝ) × ℝ × ℝ => Real.smoothTransition
        (2 - (2 / (η * k) * Real.exp (2 * q.1.2) * q.1.1) ^ 2) • q.2) (by fun_prop)).congr
      fun i x _ => ?_
    congr 4
    rw [neg_mul, Real.exp_neg]
    field_simp
  obtain ⟨K', hK', hK1'⟩ := exists_norm_curlField_le (μ := fun i => i.1.1) (φ := fun i =>
    let h := neckHeight H.stretch i.1.1 i.1.2.1
    (edgeGuide w σ i.1.1 d i.1.2.1 ν h i.1.2.2).cutForm fun t => η * h t / 2)
    (fun i => ⟨i.2.1.1, (hE i).1⟩) hA' fun i x hx => by
      simp only [Guide.cutForm, (hE i).2.2.1 x hx, (hE i).2.1 _ hx.2.2.2]
      simp only [Prod.smul_mk, smul_eq_mul, Prod.smul_fst, Prod.smul_snd]
      exact Prod.ext (by ring) (by ring)
  refine ⟨3 * c * K', ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hε] with μ hμ D f hf hN
  let i : {q : ℝ × ℝ × (ℝ × ℝ → ℂ) // q.1 ∈ Ioo 0 ε ∧ IsEdge σ κ ℓ C ν q.2.2 ∧
    IsNeck H q.1 q.2.1 ν} := ⟨(μ, D, f), hμ, hf, hN⟩
  intro h' E' φ
  have hμ0 : 0 < μ := hμ.1
  have hh' {t : ℝ} (ht : t < 2 * μ) : h' t = k * Real.exp (-2 * (t / μ)) := by
    have h1 := (hE i).2.1 (t / μ) ((div_lt_iff₀ hμ0).2 ht)
    rwa [show i.1.1 * (t / μ) = t from mul_div_cancel₀ t hμ0.ne'] at h1
  have hp {s : ℝ} {p : ℂ × ℝ} (hp : p ∈ guideStrip η D h') (hpμ : p.2 < 2 * μ) :
      (s, p.1, p.2 / μ) ∈ thinStrip (k + 1) ∧ (s, p.1, μ * (p.2 / μ)) = (s, p) := by
    have h1 : 0 < p.2 / μ := div_pos hp.1.1 hμ0
    refine ⟨⟨trivial, ?_, h1, (div_lt_iff₀ hμ0).2 hpμ⟩, by rw [mul_div_cancel₀ _ hμ0.ne']⟩
    have h2 : h' p.2 ≤ k := by
      rw [hh' hpμ]
      exact mul_le_of_le_one_right hk.le (Real.exp_le_one_iff.2 (by linarith))
    have h3 : 0 < h' p.2 := by
      rw [hh' hpμ]
      positivity
    have h4 : |p.1.im| < η * h' p.2 := hp.2
    have h5 : η * h' p.2 ≤ h' p.2 := mul_le_of_le_one_left h3.le hη.2
    exact h4.trans_le (h5.trans (h2.trans (le_add_of_nonneg_right zero_le_one)))
  have hnorm {t : ℝ} (ht : t ∈ Ioc 0 μ) (u : ℂ × ℝ) :
      stripNorm (h' t) u ≤ 3 * c * ‖u‖ ∧ ‖u‖ ≤ c * stripNorm (h' t) u := by
    have h1 : t / μ ≤ 1 := (div_le_one hμ0).2 ht.2
    have h2 : 0 < t / μ := div_pos ht.1 hμ0
    have h3 := hh' (t := t) (by linarith [ht.2])
    have h4 : 0 ≤ Real.exp 2 / k := by positivity
    refine stripNorm_le_and (by rw [h3]; positivity) hc ?_ ?_ u
    · rw [h3]
      have h5 : k * Real.exp (-2 * (t / μ)) ≤ k :=
        mul_le_of_le_one_right hk.le (Real.exp_le_one_iff.2 (by linarith))
      simp only [c]
      linarith
    · rw [h3, mul_inv, ← Real.exp_neg, mul_comm, ← div_eq_mul_inv]
      have h5 : Real.exp (-(-2 * (t / μ))) / k ≤ Real.exp 2 / k :=
        div_le_div_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) hk.le
      simp only [c]
      linarith
  refine ⟨?_, fun s p hp1 hp2 => ?_, fun s p hp1 hp2 => ?_, fun s t ht => ?_⟩
  · rintro ⟨s, p⟩ ⟨-, hp1, hp2⟩
    obtain ⟨h1, h2⟩ := hp (s := s) hp1 hp2
    have h3 : ContDiffAt ℝ ∞ φ (s, p.1, μ * (p.2 / μ)) := (hK1' i _ h1).1
    rw [h2] at h3
    exact h3.contDiffWithinAt
  · obtain ⟨h1, h2⟩ := hp (s := s) hp1 (by linarith)
    have h3 : ‖curlField φ (s, p.1, μ * (p.2 / μ)) - (0, 1)‖ ≤ K' * μ := (hK1' i _ h1).2.1
    rw [h2] at h3
    exact ((hnorm ⟨hp1.1.1, hp2⟩ _).1.trans (mul_le_mul_of_nonneg_left h3
      (by positivity))).trans_eq (mul_assoc _ _ _).symm
  · have hc' : Continuous h' := (contDiff_neckHeight H.contDiff_stretch).continuous
    have h0 (t : ℝ) : 0 < h' t := neckHeight_pos H.stretch_pos hμ0.ne' t
    have h1 : φ =ᶠ[𝓝 (s, p)] E'.form := by
      have h2 : IsOpen {y : ℝ × ℂ × ℝ | |y.2.1.im| < η / 2 * h' y.2.2} :=
        isOpen_lt (by fun_prop) (by fun_prop)
      refine eventually_of_mem (h2.mem_nhds hp1.2) fun y hy => ?_
      have h3 : Real.smoothTransition (2 - (y.2.1.im / (η * h' y.2.2 / 2)) ^ 2) = 1 := by
        have h4 := h0 y.2.2
        have h5 : |y.2.1.im| < η / 2 * h' y.2.2 := hy
        refine Real.smoothTransition.one_of_one_le ?_
        have h6 : |y.2.1.im / (η * h' y.2.2 / 2)| ≤ 1 := by
          rw [abs_div, abs_of_pos (by positivity : 0 < η * h' y.2.2 / 2),
            div_le_one (by positivity)]
          linarith
        have := (sq_le_one_iff_abs_le_one _).2 h6
        linarith
      exact (congrArg (· • E'.form y) h3).trans (one_smul _ _)
    have h2 : curlField φ =ᶠ[𝓝 (s, p)] curlField E'.form :=
      (h1.fderiv (𝕜 := ℝ)).mono fun y hy => by simp only [curlField, hy]
    rw [h2.eq_of_nhds, h2.fderiv_eq]
    have hp3 : p ∈ guideStrip η D h' := ⟨hp1.1, hp1.2.trans (by nlinarith [h0 p.2])⟩
    obtain ⟨h3, h4⟩ := hp (s := s) hp3 (by linarith)
    have h5 : ‖curlField E'.form (s, p.1, μ * (p.2 / μ)) - (0, 1)‖ ≤ K * μ ∧ ∀ (t : ℝ) (u : ℂ × ℝ),
      ‖fderiv ℝ (curlField E'.form) (s, p.1, μ * (p.2 / μ)) (t, u)‖ ≤ K * (|t| + ‖u‖) :=
        (hK1 i _ h3).2
    rw [h4] at h5
    have h6 := hnorm ⟨hp1.1.1, hp2⟩
    have h7 : 0 ≤ 3 * c * K := by positivity
    refine ⟨(h6 _).1.trans ?_, fun x u => (h6 _).1.trans ?_⟩
    · calc 3 * c * ‖curlField E'.form (s, p) - (0, 1)‖ ≤ 3 * c * (K * μ) :=
            mul_le_mul_of_nonneg_left h5.1 (by positivity)
        _ = 1 * (3 * c * K * μ) := by ring
        _ ≤ c * (3 * c * K * μ) := mul_le_mul_of_nonneg_right hc (by positivity)
        _ = 3 * c ^ 2 * K * μ := by ring
    · calc 3 * c * ‖fderiv ℝ (curlField E'.form) (s, p) (x, u)‖ ≤ 3 * c * (K * (|x| + ‖u‖)) :=
            mul_le_mul_of_nonneg_left (h5.2 x u) (by positivity)
        _ = 3 * c * K * (1 * |x| + ‖u‖) := by ring
        _ ≤ 3 * c * K * (c * |x| + c * stripNorm (h' p.2) u) := by
            have h8 := mul_le_mul_of_nonneg_right hc (abs_nonneg x)
            exact mul_le_mul_of_nonneg_left (add_le_add h8 (h6 u).2) h7
        _ = 3 * c ^ 2 * K * (|x| + stripNorm (h' p.2) u) := by ring
  · have h0 : t / μ < 2 := (div_lt_iff₀ hμ0).2 (by linarith [ht.2])
    have h1 : 0 < (E'.vector (s, μ * (t / μ))).2 ∧ E'.pairing (s, μ * (t / μ))
        ((fderiv ℝ E'.curve (s, μ * (t / μ)) (0, 1)).im * I, 1) ≠ 0 :=
      (hE i).2.2.2 (s, t / μ) ⟨trivial, div_pos ht.1 hμ0, h0⟩
    rwa [mul_div_cancel₀ _ hμ0.ne'] at h1

end SeibergWitten.HeegaardPlug
