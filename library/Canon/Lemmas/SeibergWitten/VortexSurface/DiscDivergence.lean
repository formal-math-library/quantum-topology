/-
Integrals over the normal discs of a holomorphic curve.
-/
import Canon.Lemmas.Manifold.Divergence.CompactSupport
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Local.CylinderNorm
import Canon.Lemmas.SeibergWitten.VortexSurface.DiscFlow
import Canon.Lemmas.SeibergWitten.VortexSurface.DiscGrowth

/-!
# The divergence theorem on normal discs

The divergence theorem for the radial vector field on the normal discs of a holomorphic curve.

## Main results

* `SeibergWitten.VortexSurface.integral_disc_eq_zero`: the divergence theorem.
-/

open AngularForm Filter Manifold MeasureTheory Module MonopoleFloer Set
open FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace Topology

noncomputable section

namespace SeibergWitten.VortexSurface

/-- The derivative of a function of the squared norm. -/
theorem frameDeriv_comp_norm_sq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {ι : Type*} (f : ι → (x : M) → TangentSpace I x) (i : ι)
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {s : M → W} {p : M} {h : ℝ → ℝ}
    (hs : MDifferentiableAt I 𝓘(ℝ, W) s p) (hh : DifferentiableAt ℝ h (‖s p‖ ^ 2)) :
    frameDeriv f i (fun q => h (‖s q‖ ^ 2)) p =
      deriv h (‖s p‖ ^ 2) * (2 * ⟪s p, frameDeriv f i s p⟫) := by
  have h1 := (hasStrictFDerivAt_norm_sq (s p)).hasFDerivAt
  have h2 := hh.hasDerivAt.comp_hasFDerivAt (s p) h1
  have h3 := ((hasMFDerivAt_iff_hasFDerivAt.2 h2).comp p hs.hasMFDerivAt).mfderiv
  refine (congrArg (fun L : TangentSpace I p →L[ℝ] ℝ => L (f i p)) h3).trans ?_
  have h4 (w : W) : (deriv h (‖s p‖ ^ 2) • 2 • innerSL ℝ (s p)) w =
      deriv h (‖s p‖ ^ 2) * (2 * ⟪s p, w⟫) := by
    simp
  exact h4 (frameDeriv f i s p)

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {d : ℝ}
  {σ : ℝ → Y → ℍ[ℝ]} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
  (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ p.1 p.2)
  (hσm : ∀ t y, imQ (v t y) * σ t y = σ t y * imQ (direction he u y))
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) (hd : IsRetraction e σ d foot R) {C : ℝ}
  (hC : ∀ p : ℝ × Y, ‖σ p.1 p.2‖ < d → ∀ h, ‖h‖ ≤ C * ‖discMap he u v σ R p h‖)
include hσ hσm hn1 hv1 hd hC

/-- The derivative along the radial field of a function of the distance and the centre. -/
theorem sum_inner_mul_frameDeriv {f : ℝ × Y → ℝ}
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ f) {h : ℝ → ℝ} {p : ℝ × Y}
    (hp : ‖σ p.1 p.2‖ < d) (hfp : foot p ∈ regularSet e σ)
    (hh : DifferentiableAt ℝ h (‖σ p.1 p.2‖ ^ 2)) :
    ∑ k, ⟪unit k, discField he u v σ R p⟫ * frameDeriv (cylinderFrame e) k
        (fun q => h (‖σ q.1 q.2‖ ^ 2) * f (foot q)) p =
      2 * ‖σ p.1 p.2‖ ^ 2 * deriv h (‖σ p.1 p.2‖ ^ 2) * f (foot p) := by
  have hU : IsOpen {p : ℝ × Y | ‖σ p.1 p.2‖ < d} := isOpen_lt hσ.continuous.norm continuous_const
  obtain ⟨h1, h2⟩ := apply_discField hσ hσm hn1 hv1 hd hC hp hfp
  set X := discField he u v σ R p with hX
  let F : Unit → (p : ℝ × Y) → TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) p := fun _ p => tangentVector e p X
  have hs : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) (fun p : ℝ × Y => σ p.1 p.2) p :=
    hσ.mdifferentiable (by simp) p
  have hfo : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) foot p :=
    (hd.contMDiffOn.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)
  have h3 : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ)
      (fun q : ℝ × Y => h (‖σ q.1 q.2‖ ^ 2)) p := by
    have h4 := (hh.hasDerivAt.comp_hasFDerivAt (σ p.1 p.2)
      (hasStrictFDerivAt_norm_sq (σ p.1 p.2)).hasFDerivAt)
    exact ((hasMFDerivAt_iff_hasFDerivAt.2 h4).comp p hs.hasMFDerivAt).mdifferentiableAt
  have h4 : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) (fun q : ℝ × Y => f (foot q)) p :=
    (hf.mdifferentiable (by simp) (foot p)).comp p hfo
  have h5 : frameDeriv F () (fun q : ℝ × Y => f (foot q)) p = 0 := by
    have h8 := mfderiv_comp p (hf.mdifferentiable (by simp) (foot p)) hfo
    refine (congrArg (fun L : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) p →L[ℝ] ℝ =>
      L (tangentVector e p X)) h8).trans ?_
    have h9 : mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) foot p
        (tangentVector e p X) = 0 := by
      rw [hd.mfderiv_apply p hp, h1]
      refine Prod.ext rfl ?_
      show (0 : ℝ) • e 0 (foot p).2 + (0 : ℝ) • e 1 (foot p).2 + (0 : ℝ) • e 2 (foot p).2 = 0
      simp
    exact (congrArg (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) f (foot p)) h9).trans (map_zero _)
  have h6 : frameDeriv F () (fun q : ℝ × Y => σ q.1 q.2) p = pathDeriv e σ p.1 p.2 X :=
    (pathDeriv_eq_mfderiv_apply hs X).symm
  have h7 : ∑ k, ⟪unit k, X⟫ * frameDeriv (cylinderFrame e) k
        (fun q => h (‖σ q.1 q.2‖ ^ 2) * f (foot q)) p =
      frameDeriv F () (fun q => h (‖σ q.1 q.2‖ ^ 2) * f (foot q)) p := by
    have h8 (k : Fin 4) := (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) (fun q : ℝ × Y =>
      h (‖σ q.1 q.2‖ ^ 2) * f (foot q)) p).map_smul ⟪unit k, X⟫ (cylinderFrame e k p)
    refine Eq.trans (Finset.sum_congr rfl fun k _ => (h8 k).symm)
      ((map_sum (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) (fun q : ℝ × Y => h (‖σ q.1 q.2‖ ^ 2) *
        f (foot q)) p) _ _).symm.trans ?_)
    exact congrArg _ (tangentVector_eq_sum p X).symm
  rw [h7, frameDeriv_fun_mul F () h3 h4, h5, frameDeriv_comp_norm_sq F () hs hh, h6, h2]
  ring

variable (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
  (hC0 : 0 ≤ C) [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
include hn hv hC0

/-- **The divergence theorem** for the radial field. -/
theorem integral_disc_eq_zero {f : ℝ × Y → ℝ} (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ f)
    (hfc : HasCompactSupport f) (hfr : tsupport f ⊆ regularSet e σ) {h : ℝ → ℝ}
    (hh : ∀ s, 0 ≤ s → ContDiffAt ℝ 1 h s) {b : ℝ} (hb : b < d ^ 2) (hhb : ∀ s, b ≤ s → h s = 0) :
    ∫ p : ℝ × Y, (2 * ‖σ p.1 p.2‖ ^ 2 * deriv h (‖σ p.1 p.2‖ ^ 2) +
      discDivergence he u v σ R p * h (‖σ p.1 p.2‖ ^ 2)) * f (foot p)
        ∂(volume.prod (frameVolume e)) = 0 := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) Y
  have hU : IsOpen {p : ℝ × Y | ‖σ p.1 p.2‖ < d} := isOpen_lt hσ.continuous.norm continuous_const
  have hV : IsOpen {p : ℝ × Y | b < ‖σ p.1 p.2‖ ^ 2} :=
    isOpen_lt continuous_const (hσ.continuous.norm.pow 2)
  have hUV (p : ℝ × Y) : ‖σ p.1 p.2‖ < d ∨ b < ‖σ p.1 p.2‖ ^ 2 := by
    by_cases hp : ‖σ p.1 p.2‖ < d
    · exact Or.inl hp
    · exact Or.inr (hb.trans_le (pow_le_pow_left₀ hd.pos.le (not_lt.1 hp) 2))
  let G : ℝ × Y → ℝ := fun p => h (‖σ p.1 p.2‖ ^ 2) * f (foot p)
  let g : Fin 4 → ℝ × Y → ℝ := fun k p => ⟪unit k, discField he u v σ R p⟫ * G p
  have hG0 (p : ℝ × Y) (hp : b < ‖σ p.1 p.2‖ ^ 2) : G =ᶠ[𝓝 p] fun _ => 0 := by
    filter_upwards [hV.mem_nhds hp] with q hq
    show h (‖σ q.1 q.2‖ ^ 2) * f (foot q) = 0
    rw [hhb _ (le_of_lt hq), zero_mul]
  have hG1 (p : ℝ × Y) (hp : ‖σ p.1 p.2‖ < d) :
      ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) 1 G p := by
    have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) 1 fun q : ℝ × Y => ‖σ q.1 q.2‖ ^ 2 :=
      (contDiff_norm_sq ℝ).comp_contMDiff (hσ.of_le (by simp))
    have h2 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) 1 (fun q : ℝ × Y => h (‖σ q.1 q.2‖ ^ 2)) p :=
      ContDiffAt.comp_contMDiffAt (g := h) (hh _ (sq_nonneg ‖σ p.1 p.2‖)) (h1 p)
    exact h2.mul ((hf.of_le (m := 1) (by simp) (foot p)).comp p
        ((hd.contMDiffOn.contMDiffAt (hU.mem_nhds hp)).of_le (m := 1) (by simp)))
  have hg (k : Fin 4) : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) 1 (g k) := by
    intro p
    rcases hUV p with hp | hp
    · exact ((innerSL ℝ (unit k)).contDiff.contMDiff.contMDiffAt.comp p
        ((contMDiffAt_discField hσ hn hv hd hp (hC p hp)).of_le (by simp))).mul (hG1 p hp)
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hG0 p hp] with q hq
      show ⟪unit k, discField he u v σ R q⟫ * G q = 0
      rw [hq, mul_zero]
  have hr : √(max b 0) < d := (Real.sqrt_lt' hd.pos).2 (max_lt hb (pow_pos hd.pos 2))
  have hG2 (p : ℝ × Y) (hp : p ∉ {p : ℝ × Y | ‖σ p.1 p.2‖ ≤ √(max b 0) ∧ foot p ∈ tsupport f}) :
      G p = 0 := by
    show h (‖σ p.1 p.2‖ ^ 2) * f (foot p) = 0
    rcases not_and_or.1 hp with hp | hp
    · rw [hhb _ ((le_max_left b 0).trans (Real.sqrt_le_iff.1 (le_of_lt (not_le.1 hp))).2), zero_mul]
    · rw [image_eq_zero_of_notMem_tsupport hp, mul_zero]
  have hgc (k : Fin 4) : HasCompactSupport (g k) :=
    HasCompactSupport.intro (isCompact_disc hσ hσm hn hn1 hv hv1 hd hC0 hC hfc hfr hr)
      fun p hp => by
        show ⟪unit k, discField he u v σ R p⟫ * G p = 0
        rw [hG2 p hp, mul_zero]
  have h1 (k : Fin 4) := integral_frameDeriv_add_frameDivergence_smul_of_hasCompactSupport
    (isLocalFrameOn_product he) k (hg k) (hgc k)
  have h2 (k : Fin 4) := integrable_frameDeriv_add_frameDivergence_smul
    (isLocalFrameOn_product he) k (hg k) (hgc k)
  have h3 := (integral_finsetSum Finset.univ fun k _ => h2 k).trans
    (Finset.sum_eq_zero fun k _ => h1 k)
  have h4 : frameVolume (cylinderFrame e) = volume.prod (frameVolume e) :=
    frameVolume_cylinderFrame he
  rw [h4] at h3
  refine (integral_congr_ae (ae_of_all _ fun p => ?_)).trans h3
  have h5 (hp : G =ᶠ[𝓝 p] fun _ => 0) :
      ∑ k, (frameDeriv (cylinderFrame e) k (g k) p +
        frameDivergence (isLocalFrameOn_product he) k p • g k p) = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    have h6 : g k =ᶠ[𝓝 p] fun _ => 0 := by
      filter_upwards [hp] with q hq
      show ⟪unit k, discField he u v σ R q⟫ * G q = 0
      rw [hq, mul_zero]
    have h7 : frameDeriv (cylinderFrame e) k (g k) p = 0 := by
      have h8 : frameDeriv (cylinderFrame e) k (g k) p =
          frameDeriv (cylinderFrame e) k (fun _ : ℝ × Y => (0 : ℝ)) p := by
        unfold frameDeriv
        rw [h6.mfderiv_eq]
        rfl
      rw [h8, frameDeriv_fun_const]
    rw [h7, h6.self_of_nhds, smul_zero, add_zero]
  rcases hUV p with hp | hp
  · by_cases hfp : foot p ∈ tsupport f
    · have h6 (k : Fin 4) : frameDeriv (cylinderFrame e) k (g k) p =
          ⟪unit k, discField he u v σ R p⟫ * frameDeriv (cylinderFrame e) k G p +
            ⟪unit k, frameDeriv (cylinderFrame e) k (discField he u v σ R) p⟫ * G p := by
        have h7 := (contMDiffAt_discField hσ hn hv hd hp (hC p hp)).mdifferentiableAt (by simp)
        have h8 : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ)
          (fun q => innerSL ℝ (unit k) (discField he u v σ R q)) p :=
            (innerSL ℝ (unit k)).differentiableAt.mdifferentiableAt.comp p h7
        have h9 := frameDeriv_fun_mul (cylinderFrame e) k h8
          ((hG1 p hp).mdifferentiableAt one_ne_zero)
        rw [frameDeriv_clm_apply (cylinderFrame e) k (innerSL ℝ (unit k)) h7] at h9
        exact h9
      have h7 := sum_inner_mul_frameDeriv hσ hσm hn1 hv1 hd hC hf hp (hfr hfp)
        ((hh _ (sq_nonneg ‖σ p.1 p.2‖)).differentiableAt one_ne_zero)
      have h8 : ∑ k, (frameDeriv (cylinderFrame e) k (g k) p +
          frameDivergence (isLocalFrameOn_product he) k p • g k p) =
            ∑ k, ⟪unit k, discField he u v σ R p⟫ * frameDeriv (cylinderFrame e) k G p +
              discDivergence he u v σ R p * G p := by
        rw [discDivergence, Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [h6 k]
        simp only [smul_eq_mul, g]
        ring
      refine Eq.trans ?_ (h8.trans (congrArg (· + _) h7)).symm
      simp only [G]
      ring
    · have h6 : G =ᶠ[𝓝 p] fun _ => 0 := by
        filter_upwards [(hd.contMDiffOn.continuousOn.continuousAt (hU.mem_nhds hp)).eventually_mem
          ((isClosed_tsupport f).isOpen_compl.mem_nhds hfp)] with q hq
        show h (‖σ q.1 q.2‖ ^ 2) * f (foot q) = 0
        rw [image_eq_zero_of_notMem_tsupport hq, mul_zero]
      refine Eq.trans ?_ (h5 h6).symm
      rw [image_eq_zero_of_notMem_tsupport hfp, mul_zero]
  · refine Eq.trans ?_ (h5 (hG0 p hp)).symm
    have h6 : h =ᶠ[𝓝 (‖σ p.1 p.2‖ ^ 2)] fun _ => 0 := by
      filter_upwards [lt_mem_nhds hp] with s hs
      exact hhb s (le_of_lt hs)
    rw [h6.deriv_eq, h6.self_of_nhds]
    simp

end SeibergWitten.VortexSurface
