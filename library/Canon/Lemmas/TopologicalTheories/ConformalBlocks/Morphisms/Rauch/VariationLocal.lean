/-
The variation of a family of holomorphic differentials in a coordinate.
-/
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Conformal

/-!
# The variation of holomorphic differentials in a coordinate

In a coordinate `w` of one time `t` let `Z` be a family of coordinates and `A` a family of closed
differentials which are multiples `F dZ`.  For a holomorphic speed `v` the time derivative of `A`
plus the differential of `F (v - ∂_t Z)` is `h dw + d (F v)`, with `h` holomorphic and not
depending on `v`.

## Main results

* `FarTopology.ConformalBlocks.exists_variation_coefficient`: this decomposition.
-/

open Filter Set
open scoped ContDiff Topology

noncomputable section

namespace FarTopology.ConformalBlocks

/-- The derivative of a holomorphic function, read over the reals. -/
private theorem fderiv_real_apply {f : ℂ → ℂ} {w : ℂ} (hf : DifferentiableAt ℂ f w) (u : ℂ) :
    fderiv ℝ f w u = deriv f w * u := by
  rw [hf.fderiv_restrictScalars ℝ, hf.hasDerivAt.hasFDerivAt.fderiv]
  simp [mul_comm]

/-- Functions on the product read on a slice of time differentiate by the derivative along it. -/
private theorem hasFDerivAt_slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : ℝ × ℂ → E} {t : ℝ} {w : ℂ} (hG : DifferentiableAt ℝ G (t, w)) :
    HasFDerivAt (fun x => G (t, x)) ((fderiv ℝ G (t, w)).comp (ContinuousLinearMap.inr ℝ ℝ ℂ))
      w :=
  hG.hasFDerivAt.comp w (hasFDerivAt_prodMk_right t w)

/-- **The variation of closed multiples of `dZ`.** -/
theorem exists_variation_coefficient {A : ℝ × ℂ → ℂ →L[ℝ] ℂ} {Z : ℝ × ℂ → ℂ} {O : Set (ℝ × ℂ)}
    (hO : IsOpen O) (hA : ContDiffOn ℝ ∞ A O) (hZ : ContDiffOn ℝ ∞ Z O)
    (hne : ∀ p ∈ O, fderiv ℝ Z p (0, 1) ≠ 0)
    (htype : ∀ p ∈ O, ∀ u, A p u * fderiv ℝ Z p (0, 1) = A p 1 * fderiv ℝ Z p (0, u))
    (hclosed : ∀ p ∈ O, ∀ a b, fderiv ℝ A p (0, a) b = fderiv ℝ A p (0, b) a)
    {t : ℝ} {W : Set ℂ} (hW : IsOpen W) (hWO : ∀ w ∈ W, (t, w) ∈ O)
    (hhol : DifferentiableOn ℂ (fun w => Z (t, w)) W) :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h W ∧
      DifferentiableOn ℂ (fun w => A (t, w) 1 / fderiv ℝ Z (t, w) (0, 1)) W ∧
      ∀ v : ℂ → ℂ, ∀ w ∈ W, DifferentiableAt ℂ v w → ∀ u,
        fderiv ℝ A (t, w) (1, 0) u +
            fderiv ℝ (fun x => A (t, x) 1 / fderiv ℝ Z (t, x) (0, 1) *
              (v x - fderiv ℝ Z (t, x) (1, 0))) w u =
          (h w + deriv (fun x => A (t, x) 1 / fderiv ℝ Z (t, x) (0, 1) * v x) w) * u := by
  set dZ := fderiv ℝ Z
  have hdZ : ContDiffOn ℝ ∞ dZ O := hZ.fderiv_of_isOpen hO (by simp)
  set F : ℝ × ℂ → ℂ := fun p => A p 1 / dZ p (0, 1) with hFdef
  have hF : ContDiffOn ℝ ∞ F O :=
    (hA.clm_apply contDiffOn_const).mul ((hdZ.clm_apply contDiffOn_const).inv hne)
  have hdF : ContDiffOn ℝ ∞ (fderiv ℝ F) O := hF.fderiv_of_isOpen hO (by simp)
  set P : ℝ × ℂ → ℂ := fun p => fderiv ℝ F p (0, 1) / dZ p (0, 1) with hPdef
  have hP : ContDiffOn ℝ ∞ P O :=
    (hdF.clm_apply contDiffOn_const).mul ((hdZ.clm_apply contDiffOn_const).inv hne)
  have hdiff : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : ℝ × ℂ → E},
      ContDiffOn ℝ ∞ G O → ∀ p ∈ O, DifferentiableAt ℝ G p := fun hG p hp =>
    (hG.contDiffAt (hO.mem_nhds hp)).differentiableAt (by simp)
  have hsymm : ∀ {G : ℝ × ℂ → ℂ}, ContDiffOn ℝ ∞ G O → ∀ p ∈ O, ∀ a b,
      fderiv ℝ (fderiv ℝ G) p a b = fderiv ℝ (fderiv ℝ G) p b a := fun hG p hp a b =>
    ((hG.contDiffAt (hO.mem_nhds hp)).isSymmSndFDerivAt
      (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))) a b
  have hval : ∀ p ∈ O, ∀ u, A p u = F p * dZ p (0, u) := fun p hp u => by
    rw [hFdef]
    field_simp [hne p hp]
    exact htype p hp u
  -- the derivatives of `A`
  have hA' : ∀ p ∈ O, ∀ e u, fderiv ℝ A p e u =
      fderiv ℝ F p e * dZ p (0, u) + F p * fderiv ℝ dZ p e (0, u) := by
    intro p hp e u
    have h1 : HasFDerivAt (fun q => A q u) ((fderiv ℝ A p).flip u) p := by
      simpa using (hdiff hA p hp).hasFDerivAt.clm_apply (hasFDerivAt_const u p)
    have h2 : HasFDerivAt (fun q => dZ q (0, u)) ((fderiv ℝ dZ p).flip (0, u)) p := by
      simpa using (hdiff hdZ p hp).hasFDerivAt.clm_apply (hasFDerivAt_const (0, u) p)
    have h3 := ((hdiff hF p hp).hasFDerivAt.mul h2).congr_of_eventuallyEq
      (f₁ := fun q => A q u) (eventually_of_mem (hO.mem_nhds hp) fun q hq => hval q hq u)
    have := congrArg (fun T : ℝ × ℂ →L[ℝ] ℂ => T e) (h1.unique h3)
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      ContinuousLinearMap.flip_apply, smul_eq_mul] at this
    linear_combination this
  have hP' : ∀ p ∈ O, ∀ a, fderiv ℝ F p (0, a) = P p * dZ p (0, a) := by
    intro p hp a
    have h := hclosed p hp a 1
    rw [hA' p hp, hA' p hp, hsymm hZ p hp (0, a) (0, 1)] at h
    rw [hPdef]
    field_simp [hne p hp]
    linear_combination h
  -- the second derivatives of `F`
  have hP'' : ∀ p ∈ O, ∀ e a, fderiv ℝ (fderiv ℝ F) p e (0, a) =
      fderiv ℝ P p e * dZ p (0, a) + P p * fderiv ℝ dZ p e (0, a) := by
    intro p hp e a
    have h1 : HasFDerivAt (fun q => fderiv ℝ F q (0, a)) ((fderiv ℝ (fderiv ℝ F) p).flip (0, a))
        p := by
      simpa using (hdiff hdF p hp).hasFDerivAt.clm_apply (hasFDerivAt_const (0, a) p)
    have h2 : HasFDerivAt (fun q => dZ q (0, a)) ((fderiv ℝ dZ p).flip (0, a)) p := by
      simpa using (hdiff hdZ p hp).hasFDerivAt.clm_apply (hasFDerivAt_const (0, a) p)
    have h3 := ((hdiff hP p hp).hasFDerivAt.mul h2).congr_of_eventuallyEq
      (f₁ := fun q => fderiv ℝ F q (0, a))
      (eventually_of_mem (hO.mem_nhds hp) fun q hq => hP' q hq a)
    have := congrArg (fun T : ℝ × ℂ →L[ℝ] ℂ => T e) (h1.unique h3)
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      ContinuousLinearMap.flip_apply, smul_eq_mul] at this
    linear_combination this
  -- at time `t`
  have hslice : ∀ w ∈ W, ∀ u, dZ (t, w) (0, u) = dZ (t, w) (0, 1) * u := by
    intro w hw u
    have hd := (hhol.differentiableAt (hW.mem_nhds hw))
    have e : ∀ x, fderiv ℝ (fun x => Z (t, x)) w x = dZ (t, w) (0, x) := fun x =>
      congrArg (fun T : ℂ →L[ℝ] ℂ => T x) (hasFDerivAt_slice (hdiff hZ _ (hWO w hw))).fderiv
    rw [← e, ← e, fderiv_real_apply hd, fderiv_real_apply hd, mul_one]
  have hcrit : ∀ {G : ℝ × ℂ → ℂ}, ContDiffOn ℝ ∞ G O → ∀ w ∈ W, ∀ r : ℂ,
      (∀ u, fderiv ℝ G (t, w) (0, u) = r * u) →
        HasDerivAt (fun x => G (t, x)) r w := by
    intro G hG w hw r hr
    have h := hasFDerivAt_slice (hdiff hG _ (hWO w hw))
    have e : (fderiv ℝ G (t, w)).comp (ContinuousLinearMap.inr ℝ ℝ ℂ) =
        ((ContinuousLinearMap.id ℂ ℂ).smulRight r).restrictScalars ℝ :=
      ContinuousLinearMap.ext fun u => by simpa [mul_comm] using hr u
    rw [e] at h
    have h' : HasFDerivAt (fun x => G (t, x)) ((ContinuousLinearMap.id ℂ ℂ).smulRight r) w :=
      hasFDerivAt_of_restrictScalars ℝ h rfl
    simpa using h'.hasDerivAt
  have hFt : ∀ w ∈ W, HasDerivAt (fun x => F (t, x)) (P (t, w) * dZ (t, w) (0, 1)) w := fun w hw =>
    hcrit hF w hw _ fun u => by rw [hP' _ (hWO w hw), hslice w hw u, mul_assoc]
  have hZt : DifferentiableOn ℂ (fun x => dZ (t, x) (0, 1)) W := by
    refine (hhol.deriv hW).congr fun w hw => ?_
    exact ((hcrit hZ w hw _ (hslice w hw)).deriv).symm
  have hFd : DifferentiableOn ℂ (fun x => F (t, x)) W := fun w hw =>
    (hFt w hw).differentiableAt.differentiableWithinAt
  have hPt : DifferentiableOn ℂ (fun x => P (t, x)) W := by
    refine ((hFd.deriv hW).div hZt fun w hw => hne _ (hWO w hw)).congr fun w hw => ?_
    show _ = deriv (fun x => F (t, x)) w / dZ (t, w) (0, 1)
    rw [(hFt w hw).deriv, mul_div_assoc, div_self (hne _ (hWO w hw)), mul_one]
  -- the regular part
  set H : ℝ × ℂ → ℂ := fun p => fderiv ℝ F p (1, 0) - dZ p (1, 0) * P p with hHdef
  have hH : ContDiffOn ℝ ∞ H O :=
    (hdF.clm_apply contDiffOn_const).sub ((hdZ.clm_apply contDiffOn_const).mul hP)
  have hHt : DifferentiableOn ℂ (fun x => H (t, x)) W := by
    intro w hw
    have hp := hWO w hw
    refine (hcrit hH w hw (fderiv ℝ P (t, w) (1, 0) * dZ (t, w) (0, 1) -
      dZ (t, w) (1, 0) * deriv (fun x => P (t, x)) w) fun u => ?_
      ).differentiableAt.differentiableWithinAt
    have h1 : HasFDerivAt (fun q => fderiv ℝ F q (1, 0))
        ((fderiv ℝ (fderiv ℝ F) (t, w)).flip (1, 0)) (t, w) := by
      simpa using (hdiff hdF _ hp).hasFDerivAt.clm_apply (hasFDerivAt_const ((1 : ℝ), (0 : ℂ)) _)
    have h2 : HasFDerivAt (fun q => dZ q (1, 0)) ((fderiv ℝ dZ (t, w)).flip (1, 0)) (t, w) := by
      simpa using (hdiff hdZ _ hp).hasFDerivAt.clm_apply (hasFDerivAt_const ((1 : ℝ), (0 : ℂ)) _)
    have h3 := h1.fun_sub (h2.fun_mul (hdiff hP _ hp).hasFDerivAt)
    rw [h3.fderiv]
    simp only [FunLike.coe_sub, FunLike.coe_add, FunLike.coe_smul, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, ContinuousLinearMap.flip_apply, smul_eq_mul]
    have hPu : fderiv ℝ P (t, w) (0, u) = deriv (fun x => P (t, x)) w * u := by
      rw [← fderiv_real_apply (hPt.differentiableAt (hW.mem_nhds hw))]
      exact (congrArg (fun T : ℂ →L[ℝ] ℂ => T u)
        (hasFDerivAt_slice (hdiff hP _ hp)).fderiv).symm
    rw [hsymm hF _ hp (0, u) (1, 0), hP'' _ hp, hsymm hZ _ hp (0, u) (1, 0), hPu, hslice w hw u]
    ring
  refine ⟨fun w => H (t, w) * dZ (t, w) (0, 1), hHt.mul hZt, hFd, fun v w hw hv u => ?_⟩
  have hp := hWO w hw
  have hg : HasFDerivAt (fun x => F (t, x) * (v x - dZ (t, x) (1, 0)))
      (F (t, w) • (fderiv ℝ v w -
          ((fderiv ℝ dZ (t, w)).flip (1, 0)).comp (ContinuousLinearMap.inr ℝ ℝ ℂ)) +
        (v w - dZ (t, w) (1, 0)) •
          (fderiv ℝ F (t, w)).comp (ContinuousLinearMap.inr ℝ ℝ ℂ)) w := by
    have h2 : HasFDerivAt (fun q => dZ q (1, 0)) ((fderiv ℝ dZ (t, w)).flip (1, 0)) (t, w) := by
      simpa using (hdiff hdZ _ hp).hasFDerivAt.clm_apply (hasFDerivAt_const ((1 : ℝ), (0 : ℂ)) _)
    exact (hasFDerivAt_slice (hdiff hF _ hp)).mul ((hv.restrictScalars ℝ).hasFDerivAt.sub
      (h2.comp w (hasFDerivAt_prodMk_right t w)))
  show fderiv ℝ A (t, w) (1, 0) u + fderiv ℝ (fun x => F (t, x) * (v x - dZ (t, x) (1, 0))) w u =
    (H (t, w) * dZ (t, w) (0, 1) + deriv (fun x => F (t, x) * v x) w) * u
  rw [hA' _ hp, hg.fderiv, deriv_fun_mul (hFt w hw).differentiableAt hv, (hFt w hw).deriv]
  simp only [FunLike.coe_sub, FunLike.coe_add, FunLike.coe_smul, Pi.sub_apply, Pi.add_apply,
    Pi.smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
    ContinuousLinearMap.flip_apply, smul_eq_mul, hHdef]
  rw [hsymm hZ _ hp (0, u) (1, 0), hP' _ hp, hslice w hw u, fderiv_real_apply hv]
  ring

end FarTopology.ConformalBlocks

end
