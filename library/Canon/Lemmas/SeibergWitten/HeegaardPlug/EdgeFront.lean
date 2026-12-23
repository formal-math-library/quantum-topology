/-
The curve from the edge of a disc to a handle, near the edge.
-/
import Canon.Lemmas.Analysis.PrimitiveDerivBound
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SqueezeIntegral
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The curve from an edge to a handle, near the edge

The curve that begins at the edge of a holomorphic disc and leads to a handle of size `μ` is, at the
time `μ * τ`, that of an edge which is moved in the direction of the quarter turn, up to an error of
order two in `μ`. All derivatives of the error are bounded, uniformly in the edge and the handle.

## Main results

* `SeibergWitten.HeegaardPlug.IsSqueeze.exists_edgeCurve_eq`: the curve up to order two.
* `SeibergWitten.HeegaardPlug.IsSqueeze.exists_edgeCurve_eq_add`: the curve up to order one.
-/

open Complex Filter Manifold MeasureTheory Set Topology
open scoped ContDiff

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The remainder of order two in the second variable. -/
private theorem exists_remainder {f : ℝ × ℝ → ℂ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hf : ContDiffOn ℝ ∞ f (univ ×ˢ Ioo (-ℓ) ℓ)) : ∃ q : ℝ × ℝ → ℂ,
    (∀ s r, |r| < ℓ / 4 →
      f (s, r) = f (s, 0) + r * fderiv ℝ f (s, 0) (0, 1) + r ^ 2 * q (s, r)) ∧
    ∀ (B : ℕ → ℝ) (w s : ℝ),
      (∀ k, ∀ r ∈ Ioo (-ℓ) ℓ, ‖iteratedFDeriv ℝ (k + 1) f (s, r)‖ ≤ B (k + 1) * w) →
        ∀ r, |r| < ℓ / 4 → DerivBoundAt (fun k => B (k + 2)) w q (s, r) := by
  have hO : IsOpen ((univ : Set ℝ) ×ˢ Ioo (-ℓ) ℓ) := isOpen_univ.prod isOpen_Ioo
  let χ : ContDiffBump (0 : ℝ) := ⟨ℓ / 4, ℓ / 2, by positivity, by linarith⟩
  let F (p : ℝ × ℝ) : ℂ := f (p.1, χ p.2 * p.2)
  have hχ (r : ℝ) : χ r * r ∈ Ioo (-ℓ) ℓ := by
    rw [mem_Ioo, ← abs_lt]
    rcases lt_or_ge |r| (ℓ / 2) with h | h
    · rw [abs_mul, abs_of_nonneg χ.nonneg]
      exact (mul_le_of_le_one_left (abs_nonneg r) χ.le_one).trans_lt (by linarith)
    · rw [χ.zero_of_le_dist (by simpa using h)]
      simpa using hℓ
  have hF : ContDiff ℝ ∞ F := by
    rw [contDiff_iff_contDiffAt]
    intro p
    exact (hf.contDiffAt (x := (p.1, χ p.2 * p.2)) (hO.mem_nhds ⟨mem_univ _, hχ _⟩)).comp p
      (contDiffAt_fst.prodMk ((χ.contDiff.contDiffAt.comp p contDiffAt_snd).mul contDiffAt_snd))
  have hFf {p : ℝ × ℝ} (hp : |p.2| < ℓ / 4) : F =ᶠ[𝓝 p] f := by
    have h1 : IsOpen {p : ℝ × ℝ | |p.2| < ℓ / 4} :=
      isOpen_lt (continuous_abs.comp continuous_snd) continuous_const
    filter_upwards [h1.mem_nhds hp] with y hy
    have h2 : χ y.2 = 1 := χ.one_of_mem_closedBall (by simpa using (le_of_lt hy))
    simp [F, h2]
  let F₁ (p : ℝ × ℝ) : ℂ := fderiv ℝ F p (0, 1)
  let F₂ (p : ℝ × ℝ) : ℂ := fderiv ℝ F₁ p (0, 1)
  have hF₁ : ContDiff ℝ ∞ F₁ := (hF.fderiv_right (by simp)).clm_apply contDiff_const
  have hF₂ : ContDiff ℝ ∞ F₂ := (hF₁.fderiv_right (by simp)).clm_apply contDiff_const
  let G (p : (ℝ × ℝ) × ℝ) : ℂ := (1 - p.2) • F₂ (p.1.1, p.2 * p.1.2)
  have hG : ContDiff ℝ ∞ G := by
    have h1 : ContDiff ℝ ∞ fun p : (ℝ × ℝ) × ℝ => (p.1.1, p.2 * p.1.2) := by fun_prop
    have h2 : ContDiff ℝ ∞ fun p : (ℝ × ℝ) × ℝ => 1 - p.2 := by fun_prop
    exact h2.smul (hF₂.comp h1)
  have hline (H : ℝ × ℝ → ℂ) (hH : ContDiff ℝ ∞ H) (s r t : ℝ) :
      HasDerivAt (fun t => H (s, t * r)) (r * fderiv ℝ H (s, t * r) (0, 1)) t := by
    have h1 : HasDerivAt (fun t : ℝ => (s, t * r)) (r • ((0 : ℝ), (1 : ℝ))) t := by
      refine ((hasDerivAt_const t s).prodMk ((hasDerivAt_id t).mul_const r)).congr_deriv ?_
      simp
    have h2 := (hH.differentiable (by simp) (s, t * r)).hasFDerivAt.comp_hasDerivAt t h1
    rwa [map_smul, real_smul] at h2
  refine ⟨fun p => ∫ t in (0 : ℝ)..1, G (p, t), fun s r hr => ?_, fun B w s hB r hr => ⟨?_, ?_⟩⟩
  · have h0 : |(0 : ℝ)| < ℓ / 4 := by
      rw [abs_zero]
      positivity
    have h1 (t : ℝ) : HasDerivAt (fun t : ℝ => (1 - t) * (r * F₁ (s, t * r)) + F (s, t * r))
        (r ^ 2 * G ((s, r), t)) t := by
      have h2 := (((hasDerivAt_id t).ofReal_comp.const_sub 1).mul
        ((hline F₁ hF₁ s r t).const_mul (r : ℂ))).add (hline F hF s r t)
      refine h2.congr_deriv ?_
      simp only [G, F₁, F₂, real_smul, id_eq]
      push_cast
      ring
    have h2 : Continuous fun t : ℝ => (r : ℂ) ^ 2 * G ((s, r), t) :=
      continuous_const.mul (hG.continuous.comp (by fun_prop))
    have h3 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h1 t)
      (h2.intervalIntegrable 0 1)
    rw [intervalIntegral.integral_const_mul] at h3
    have h4 : F₁ (s, 0) = fderiv ℝ f (s, 0) (0, 1) := by
      simp only [F₁, (hFf (p := (s, 0)) h0).fderiv_eq]
    have h5 := (hFf (p := (s, r)) hr).eq_of_nhds
    have h6 := (hFf (p := (s, 0)) h0).eq_of_nhds
    rw [h3]
    simp only [ofReal_one, sub_self, zero_mul, one_mul, ofReal_zero, sub_zero, h4, h5, h6]
    ring
  · exact (contDiff_intervalIntegral_of_contDiff (ψ := fun p t => G (p, t)) hG).contDiffAt
  · intro k
    have h1 := PrimitiveDerivBound.norm_iteratedFDeriv_integral_le k hG (x := (s, r))
      (M := fun _ => B (k + 2) * w) continuous_const fun t ht => ?_
    · simpa using h1
    have h2 : |t * r| < ℓ / 4 := by
      rw [abs_mul, abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (abs_nonneg r) ht.2).trans_lt hr
    have hv : ‖((0 : ℝ), (1 : ℝ))‖ ≤ 1 := by simp
    have h3 : DerivBoundAt (fun k => B (k + 1)) w F₁ (s, t * r) := by
      refine ⟨hF₁.contDiffAt, fun k => ?_⟩
      refine (norm_iteratedFDeriv_clm_apply_const (hF.fderiv_right (m := ∞) (by simp)).contDiffAt
        (WithTop.coe_le_coe.2 le_top)).trans ((mul_le_of_le_one_left (norm_nonneg _) hv).trans ?_)
      rw [norm_iteratedFDeriv_fderiv,
        ((hFf (p := (s, t * r)) h2).iteratedFDeriv ℝ (k + 1)).eq_of_nhds]
      exact hB k _ (abs_lt.1 (h2.trans (by linarith)))
    let L : ℝ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (t • ContinuousLinearMap.snd ℝ ℝ ℝ)
    have hL : ‖L‖ ≤ 1 := by
      refine L.opNorm_le_bound zero_le_one fun p => ?_
      rw [one_mul]
      refine max_le (norm_fst_le p) (le_trans ?_ (norm_snd_le p))
      change ‖t * p.2‖ ≤ ‖p.2‖
      rw [norm_mul, Real.norm_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2
    have h4 : DerivBoundAt (fun k => B (k + 2)) w (fun y => F₂ (0 + L y)) (s, r) := by
      refine DerivBoundAt.comp_affine ?_ hL
      rw [zero_add]
      exact h3.fderiv_apply hv
    have h5 := (h4.clm ((1 - t) • ContinuousLinearMap.id ℝ ℂ)).norm_le k
    have h6 : (fun y : ℝ × ℝ => G (y, t)) =
        fun y => ((1 - t) • ContinuousLinearMap.id ℝ ℂ) (F₂ (0 + L y)) := by
      funext y
      simp [G, L]
    rw [h6]
    refine h5.trans ?_
    have h7 : 0 ≤ B (k + 2) * w := (norm_nonneg _).trans (h4.norm_le k)
    rw [mul_assoc]
    refine mul_le_of_le_one_left h7 ?_
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_
    change ‖(1 - t) • z‖ ≤ 1 * ‖z‖
    rw [norm_smul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [ht.1, ht.2]

variable {w δ d σ κ ℓ : ℝ} {C : ℕ → ℝ} {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
  {P : ℂ → S} {ν : ℂ × ℝ → ℂ} {f : ℝ × ℝ → ℂ}

/-- The derivative of an edge in its direction is real. -/
theorem IsEdge.fderiv_eq_deriv (hf : IsEdge σ κ ℓ C ν f) (hℓ : 0 < ℓ) (s : ℝ) :
    fderiv ℝ f (s, 0) (1, 0) = (deriv (fun s => (f (s, 0)).re) s : ℝ) := by
  have hO : IsOpen ((univ : Set ℝ) ×ˢ Ioo (-ℓ) ℓ) := isOpen_univ.prod isOpen_Ioo
  have h1 := ((hf.contDiffOn.contDiffAt (x := (s, 0)) (hO.mem_nhds
    ⟨mem_univ _, by constructor <;> linarith⟩)).differentiableAt (by simp)).hasFDerivAt
  have h2 : HasDerivAt (fun s : ℝ => (s, (0 : ℝ))) (1, 0) s :=
    (hasDerivAt_id s).prodMk (hasDerivAt_const s 0)
  have h3 := h1.comp_hasDerivAt s h2
  have h4 := (reCLM.hasFDerivAt.comp_hasDerivAt s h3).deriv
  have h5 := (imCLM.hasFDerivAt.comp_hasDerivAt s h3).deriv
  have h6 : (imCLM ∘ f ∘ fun s : ℝ => (s, (0 : ℝ))) = fun _ => 0 := funext hf.im_eq_zero
  rw [h6, deriv_const] at h5
  apply Complex.ext
  · exact h4.symm
  · exact h5.symm

/-- The first derivatives of an edge are bounded with all their derivatives. -/
theorem IsEdge.derivBoundAt_fderiv (hf : IsEdge σ κ ℓ C ν f) (s : ℝ) {r : ℝ} (hr : r ∈ Ioo (-ℓ) ℓ)
    {v : ℝ × ℝ} (hv : ‖v‖ ≤ 1) : DerivBoundAt (fun k => C (k + 1)) (Real.exp (-κ * |s|))
      (fun p : ℝ × ℝ => fderiv ℝ f p v) (s, r) := by
  have h1 : ContDiffAt ℝ ∞ (fderiv ℝ f) (s, r) := (hf.contDiffOn.contDiffAt
    ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, hr⟩)).fderiv_right (by simp)
  refine ⟨h1.clm_apply contDiffAt_const, fun k => ?_⟩
  refine (norm_iteratedFDeriv_clm_apply_const h1 (WithTop.coe_le_coe.2 le_top)).trans
    ((mul_le_of_le_one_left (norm_nonneg _) hv).trans ?_)
  rw [norm_iteratedFDeriv_fderiv]
  exact hf.norm_iteratedFDeriv_le k s r hr

/-- The derivative of an edge in its direction. -/
theorem IsEdge.derivBoundAt_deriv (hf : IsEdge σ κ ℓ C ν f) (hℓ : 0 < ℓ) (s τ : ℝ) :
    DerivBoundAt (fun k => C (k + 1)) (Real.exp (-κ * |s|))
      (fun p : ℝ × ℝ => ((deriv (fun s => (f (s, 0)).re) p.1 : ℝ) : ℂ)) (s, τ) := by
  simp only [← hf.fderiv_eq_deriv hℓ]
  let L : ℝ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod 0
  have hL : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun p => by
    rw [one_mul]
    exact max_le (norm_fst_le p) (by simp [L])
  have h3 : DerivBoundAt (fun k => C (k + 1)) (Real.exp (-κ * |s|))
      (fun p : ℝ × ℝ => fderiv ℝ f (0 + L p) (1, 0)) (s, τ) := by
    refine DerivBoundAt.comp_affine (Φ := fun p => fderiv ℝ f p (1, 0)) ?_ hL
    rw [zero_add]
    exact hf.derivBoundAt_fderiv s ⟨by linarith, hℓ⟩ (by simp)
  refine h3.congr_eventuallyEq (Eventually.of_forall fun p => ?_)
  simp [L]

/-- The edge itself has bounded derivatives. -/
theorem IsEdge.derivBoundAt_re (hf : IsEdge σ κ ℓ C ν f) (hκ : 0 ≤ κ) (hℓ : 0 < ℓ) (s τ : ℝ) :
    DerivBoundAt (fun k => |C k|) 1 (fun p : ℝ × ℝ => (f (p.1, 0)).re) (s, τ) := by
  have hO : IsOpen ((univ : Set ℝ) ×ˢ Ioo (-ℓ) ℓ) := isOpen_univ.prod isOpen_Ioo
  have h0 : (0 : ℝ) ∈ Ioo (-ℓ) ℓ := by constructor <;> linarith
  have h2 : DerivBoundAt (fun k => |C k|) 1 f (s, 0) := by
    refine ⟨hf.contDiffOn.contDiffAt (hO.mem_nhds ⟨mem_univ _, h0⟩), fun k => ?_⟩
    rw [mul_one]
    rcases k with _ | k
    · rw [norm_iteratedFDeriv_zero]
      exact (hf.norm_le s 0 h0).trans (le_abs_self _)
    · refine (hf.norm_iteratedFDeriv_le k s 0 h0).trans ((mul_le_mul_of_nonneg_right
        (le_abs_self _) (Real.exp_pos _).le).trans (mul_le_of_le_one_right (abs_nonneg _) ?_))
      exact Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg s])
  let L : ℝ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod 0
  have hL : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun p => by
    rw [one_mul]
    exact max_le (norm_fst_le p) (by simp [L])
  have h3 : DerivBoundAt (fun k => |C k|) 1 (fun p : ℝ × ℝ => f (0 + L p)) (s, τ) := by
    refine DerivBoundAt.comp_affine (Φ := f) ?_ hL
    rw [zero_add]
    exact h2
  have h4 := h3.clm reCLM
  rw [reCLM_norm] at h4
  simp only [one_mul] at h4
  refine h4.congr_eventuallyEq (Eventually.of_forall fun p => ?_)
  simp [L]

/-- **The curve near the edge**, in the time `τ = t / μ`. -/
theorem IsSqueeze.exists_edgeCurve_eq (hν : IsSqueeze w δ P ν)
    (hP : ∀ z : ℂ, |z.im| < δ → Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P z)) (hδ : 0 < δ)
    (hσ : σ = 1 ∨ σ = -1) (hℓ : 0 < ℓ) (C : ℕ → ℝ) (hd : 2 < d) (H : Handle w d) :
    ∃ B : ℕ → ℝ, ∀ᶠ μ in 𝓝[>] 0, ∀ D f, IsEdge σ κ ℓ C ν f → IsNeck H μ D ν →
      let θ (s : ℝ) : ℝ := (f (s, 0)).re
      ∃ R : ℝ × ℝ → ℂ, ∀ s, ∀ τ ∈ Ioo (-1 : ℝ) 2, DerivBoundAt B (Real.exp (-κ * |s|)) R (s, τ) ∧
        edgeCurve σ μ d D (stripTurn μ ν (neckHeight H.stretch μ D)) f (s, μ * τ) =
          θ s + μ * σ * deriv θ s * (∫ t in Ioi τ, ν (θ s, t)) + μ ^ 2 * R (s, τ) := by
  obtain ⟨K, hK⟩ := hν.exists_integral_stripTurn_eq hδ hd H
  have hχ : ContDiff ℝ ∞ fun τ : ℝ => (Real.smoothTransition (2 - 16 * τ) : ℂ) :=
    ofRealCLM.contDiff.comp (Real.smoothTransition.contDiff.comp (by fun_prop))
  obtain ⟨B₁, hB₁⟩ := DerivBoundAt.exists_comp_snd (E := ℝ)
    (contDiff_const (c := (1 : ℂ)).sub hχ) (isCompact_Icc (a := (-1 : ℝ)) (b := 2))
  obtain ⟨B₂, hB₂⟩ := DerivBoundAt.exists_comp_snd (E := ℝ)
    (hχ.mul ((contDiff_const (c := (1 : ℂ)).sub ofRealCLM.contDiff).pow 2))
    (isCompact_Icc (a := (-1 : ℝ)) (b := 2))
  obtain ⟨B₃, hB₃⟩ := DerivBoundAt.exists_bilinear (E := ℝ × ℝ) (.mul ℝ ℂ) B₁ (fun _ => K)
  obtain ⟨B₄, hB₄⟩ := DerivBoundAt.exists_bilinear (E := ℝ × ℝ) (.mul ℝ ℂ) B₃ fun k => C (k + 1)
  obtain ⟨B₅, hB₅⟩ := DerivBoundAt.exists_bilinear (E := ℝ × ℝ) (.mul ℝ ℂ) B₂ fun k => C (k + 2)
  refine ⟨B₄ + B₅, ?_⟩
  filter_upwards [hK, self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds one_pos),
    nhdsWithin_le_nhds (gt_mem_nhds (show 0 < ℓ / 8 by positivity))] with μ h1 hμ hμ1 hμℓ D f hf hN
  replace hμ : 0 < μ := hμ
  intro θ
  obtain ⟨e, he, h2⟩ := h1 D hN
  obtain ⟨q, hq, hqB⟩ := exists_remainder hℓ hf.contDiffOn
  have hr (τ : ℝ) (hτ : τ ∈ Ioo (-1 : ℝ) 2) : |μ * (1 - τ)| < ℓ / 4 := by
    rw [abs_mul, abs_of_pos hμ]
    have h3 : |1 - τ| < 2 := abs_lt.2 (by constructor <;> linarith [hτ.1, hτ.2])
    nlinarith
  refine ⟨fun p => (1 - (Real.smoothTransition (2 - 16 * p.2) : ℂ)) * (σ * e * I) * deriv θ p.1 +
    (Real.smoothTransition (2 - 16 * p.2) : ℂ) * (1 - p.2) ^ 2 * q (p.1, μ * (1 - p.2)),
    fun s τ hτ => ⟨?_, ?_⟩⟩
  · have hτ' : τ ∈ Icc (-1) 2 := Ioo_subset_Icc_self hτ
    have h3 : ‖(σ * e * I : ℂ)‖ ≤ K := by
      have h4 : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
      simpa [h4] using he
    have h4 := hB₄ (hB₃ (hB₁ s τ hτ') (.const h3 _)) (hf.derivBoundAt_deriv hℓ s τ)
    let L : ℝ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (-μ • ContinuousLinearMap.snd ℝ ℝ ℝ)
    have hL : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun p => by
      rw [one_mul]
      refine max_le (norm_fst_le p) (le_trans ?_ (norm_snd_le p))
      change ‖-μ * p.2‖ ≤ ‖p.2‖
      rw [norm_mul, norm_neg, Real.norm_of_nonneg hμ.le]
      exact mul_le_of_le_one_left (norm_nonneg _) hμ1.le
    have hLp (p : ℝ × ℝ) : (0, μ) + L p = (p.1, μ * (1 - p.2)) := by
      ext
      · simp [L]
      · change μ + -μ * p.2 = μ * (1 - p.2)
        ring
    have h5 : DerivBoundAt (fun k => C (k + 2)) (Real.exp (-κ * |s|))
        (fun p : ℝ × ℝ => q (p.1, μ * (1 - p.2))) (s, τ) := by
      simp only [← hLp]
      refine DerivBoundAt.comp_affine ?_ hL
      rw [hLp]
      exact hqB C _ s (fun k r hr => hf.norm_iteratedFDeriv_le k s r hr) _ (hr τ hτ)
    have h6 := hB₅ (hB₂ s τ hτ') h5
    rw [one_mul, one_mul] at h4
    rw [one_mul] at h6
    exact h4.add h6
  · obtain ⟨h3, h4⟩ := h2 (θ s) τ hτ.2.le
    have h5 : f (s, 0) = θ s := Complex.ext rfl (hf.im_eq_zero s)
    have h8 {a : ℝ} {b : ℂ} (ha : Real.smoothTransition (((D - μ * τ) / μ - 1) / (d - 2)) = a)
        (hb : ∫ t in μ * τ..D, (Real.smoothTransition (((D - t) / μ - 1) / (d - 2)) : ℂ) *
          stripTurn μ ν (neckHeight H.stretch μ D) (θ s, t) = b) :
        edgeCurve σ μ d D (stripTurn μ ν (neckHeight H.stretch μ D)) f (s, μ * τ) =
          a * θ s + σ * deriv θ s * b + Real.smoothTransition (2 - 16 * (μ * τ) / μ) *
            (f (s, μ - μ * τ) - (a * θ s + σ * deriv θ s * b)) := by
      subst ha hb
      rfl
    rw [h8 h3 h4, show 16 * (μ * τ) / μ = 16 * τ by field_simp]
    rcases le_total τ (1 / 8) with h6 | h6
    · have h7 := hq s (μ * (1 - τ)) (hr τ hτ)
      rw [hf.fderiv_apply s 0 ⟨le_rfl, hℓ⟩, hf.fderiv_eq_deriv hℓ, h5] at h7
      rw [hν.integral_Ioi_eq hδ hP _ h6, show μ - μ * τ = μ * (1 - τ) by ring, h7]
      simp only [quarterTurn, ofReal_re, ofReal_im]
      push_cast
      ring
    · have h7 : Real.smoothTransition (2 - 16 * τ) = 0 :=
        Real.smoothTransition.zero_of_nonpos (by linarith)
      simp only [h7]
      push_cast
      ring

/-- **The curve near the edge** in the time `τ = t / μ`, up to bounded terms. -/
theorem IsSqueeze.exists_edgeCurve_eq_add (hν : IsSqueeze w δ P ν)
    (hP : ∀ z : ℂ, |z.im| < δ → Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P z)) (hw : 0 < w)
    (hδ : 0 < δ) (hσ : σ = 1 ∨ σ = -1) (hκ : 0 ≤ κ) (hℓ : 0 < ℓ) (C : ℕ → ℝ) (hd : 2 < d)
    (H : Handle w d) :
    ∃ B : ℕ → ℝ, ∀ᶠ μ in 𝓝[>] 0, ∀ D f, IsEdge σ κ ℓ C ν f → IsNeck H μ D ν →
      ∃ R : ℝ × ℝ → ℂ, ∀ s, ∀ τ ∈ Ioo (-1 : ℝ) 2, DerivBoundAt B (Real.exp (-κ * |s|)) R (s, τ) ∧
        edgeCurve σ μ d D (stripTurn μ ν (neckHeight H.stretch μ D)) f (s, μ * τ) =
          (f (s, 0)).re + μ * R (s, τ) := by
  obtain ⟨B₀, hB₀⟩ := hν.exists_edgeCurve_eq hP hδ hσ hℓ C hd H (κ := κ)
  obtain ⟨B₁, hB₁⟩ := hν.exists_derivBoundAt_integral hw hδ (-1) 2
  obtain ⟨B₂, hB₂⟩ := DerivBoundAt.exists_comp_snd (E := ℝ) (f := fun τ : ℝ => ((0 : ℝ), τ))
    (by fun_prop) (isCompact_Icc (a := (-1 : ℝ)) (b := 2))
  obtain ⟨B₃, hB₃⟩ := DerivBoundAt.exists_comp (E := ℝ × ℝ) (F := ℝ × ℝ) (G := ℂ) B₁ fun k =>
    ((fun k => ‖ContinuousLinearMap.inl ℝ ℝ ℝ‖ * |C k|) + B₂) (k + 1)
  obtain ⟨B₄, hB₄⟩ := DerivBoundAt.exists_bilinear (E := ℝ × ℝ) (.mul ℝ ℂ)
    (fun k => ‖ContinuousLinearMap.mul ℝ ℂ σ‖ * C (k + 1)) B₃
  obtain ⟨B₅, hB₅⟩ := DerivBoundAt.exists_bilinear (E := ℝ × ℝ) (.mul ℝ ℂ) (fun _ => 1) B₀
  refine ⟨B₄ + B₅, ?_⟩
  filter_upwards [hB₀, self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds one_pos)]
    with μ h1 hμ hμ1 D f hf hN
  replace hμ : 0 < μ := hμ
  obtain ⟨R, hR⟩ := h1 D f hf hN
  refine ⟨fun p => σ * deriv (fun s => (f (s, 0)).re) p.1 *
    (∫ t in Ioi p.2, ν ((f (p.1, 0)).re, t)) + μ * R p, fun s τ hτ => ⟨?_, ?_⟩⟩
  · have hτ' : τ ∈ Icc (-1) 2 := Ioo_subset_Icc_self hτ
    have h2 : DerivBoundAt ((fun k => ‖ContinuousLinearMap.inl ℝ ℝ ℝ‖ * |C k|) + B₂) 1
        (fun p : ℝ × ℝ => ((f (p.1, 0)).re, p.2)) (s, τ) := by
      refine (((hf.derivBoundAt_re hκ hℓ s τ).clm (.inl ℝ ℝ ℝ)).add
        (hB₂ s τ hτ')).congr_eventuallyEq (Eventually.of_forall fun p => ?_)
      simp
    have h3 := hB₃ (hB₁ (f (s, 0)).re τ hτ') h2.contDiffAt h2.fderiv zero_le_one
    have h4 := hB₄ ((hf.derivBoundAt_deriv hℓ s τ).clm (.mul ℝ ℂ σ)) h3
    have h5 := hB₅ (.const (c := (μ : ℂ)) (by simpa [abs_of_pos hμ] using hμ1.le) (s, τ))
      (hR s τ hτ).1
    rw [mul_one] at h4
    rw [one_mul] at h5
    exact h4.add h5
  · rw [(hR s τ hτ).2]
    ring

end SeibergWitten.HeegaardPlug
