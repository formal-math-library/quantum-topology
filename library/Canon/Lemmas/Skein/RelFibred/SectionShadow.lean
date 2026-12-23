/-
Relative band germs with centre lines in the section have regular shadows.
-/
import Canon.Lemmas.Skein.RelFibred.ClosingGlue
import Canon.Lemmas.Skein.RelFibred.ShadowMulticurve

/-!
# Centre lines in the section

Let `p : W → F` be a smooth map with a smooth section `s` onto a surface with boundary.  A
relative band germ with ends in standard position whose centre lines lie in the section has
regular shadows (`Skein.RelFibred.IsRelBandGerm.isRegularOverOn_of_section`): the projection
maps the section diffeomorphically onto the surface, so the shadows of the centre lines have
neither double points nor points of velocity zero.

This is the relative twin of `Skein.Fibred.isRegularOver_of_zeroSection`.
-/

open scoped Manifold ContDiff Topology
open Set

namespace Skein.RelFibred

open Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  {o : Manifold.Orientation I W} {p : W → F} {s : F → W} {k : ℕ}
  {ξ : Fin k → ℝ → W} {χ : Fin k → OpenPartialHomeomorph F (EuclideanHalfSpace 2)}
  {n m : ℕ} {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W} {δ : ℝ}

omit [IsManifold I ∞ W] [ChartedSpace (EuclideanHalfSpace 2) F] in
/-- The centre lines of a relative band germ have nonzero velocity at the parameters in the
interior of the windows. -/
theorem IsRelBandGerm.mfderiv_core_ne_zero (hba : IsRelBandGerm I s χ δ b a) {x : Fin (n + m)}
    {σ : ℝ} (hσ : window (relPer n m) x ∈ 𝓝 σ) :
    mfderiv 𝓘(ℝ, ℝ) I (fun t => relGerm b a x (t, 0)) σ 1 ≠ 0 := by
  have hg : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I (relGerm b a x) (σ, 0) :=
    (hba.eventually_contMDiffAt_relGerm hσ).self_of_nhds.mdifferentiableAt (by simp)
  have hι : HasFDerivAt (fun t : ℝ => ((t, 0) : ℝ × ℝ)) (ContinuousLinearMap.inl ℝ ℝ ℝ) σ :=
    (hasFDerivAt_id σ).prodMk (hasFDerivAt_const (0 : ℝ) σ)
  have hcomp : mfderiv 𝓘(ℝ, ℝ) I (fun t => relGerm b a x (t, 0)) σ =
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (relGerm b a x) (σ, 0)).comp (ContinuousLinearMap.inl ℝ ℝ ℝ) := by
    have h := mfderiv_comp σ hg hι.differentiableAt.mdifferentiableAt
    rw [mfderiv_eq_fderiv, hι.fderiv] at h
    exact h
  rw [hcomp]
  intro h0
  have h1 : (ContinuousLinearMap.inl ℝ ℝ ℝ) 1 = 0 :=
    hba.injective_mfderiv_relGerm hσ (h0.trans (map_zero _).symm)
  simp at h1

/-- **Centre lines in the section have regular shadows.**  A relative band germ with ends in
standard position whose centre lines lie in the section of a smooth map with a smooth section
has regular shadows: they have nonzero velocity, and no two different parameter points have the
same shadow. -/
theorem IsRelBandGerm.isRegularOverOn_of_section (hba : IsRelBandGerm I s χ δ b a)
    (hps : IsSectioned I (𝓡∂ 2) p s) (hst : IsStandardEnds s ξ χ)
    (hsec : ∀ x ∈ relCoreSet b a, s (p x) = x) :
    IsRegularOverOn o p (fun x σ => relGerm b a x (σ, 0)) (relPer n m) univ := by
  have hinj : InjOn p (relCoreSet b a) := fun x hx x' hx' h => by
    rw [← hsec x hx, ← hsec x' hx', h]
  have hsame : ∀ {x y : Fin (n + m)} {σ σ' : ℝ}, σ ∈ window (relPer n m) x →
      σ' ∈ window (relPer n m) y → p (relGerm b a x (σ, 0)) = p (relGerm b a y (σ', 0)) →
      SameParam (relPer n m) x y σ σ' := fun hσ hσ' h => hba.sameParam_of_injOn hinj hσ hσ' h
  refine ⟨fun e ψ hψ x σ hσ _ hsrc h0 => ?_,
    fun e ψ _ x y σ hσ σ' hσ' _ _ hxy hne => absurd (hsame hσ hσ' hxy) hne,
    fun x y z σ hσ σ' hσ' σ'' hσ'' _ hxy _ => Or.inl (hsame hσ hσ' hxy)⟩
  -- the velocity of the shadow does not vanish
  have hw := hba.window_mem_nhds_of_mem_source hps hst hψ hσ hsrc
  set c : ℝ → W := fun t => relGerm b a x (t, 0) with hc
  have hcσ : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ c σ := (hba.eventually_contMDiffAt_core hw).self_of_nhds
  have hr : c σ ∈ range ψ := hψ.mem_range (c σ) (hba.isInteriorPoint_relGerm hw) hsrc
  obtain ⟨hΓ, -⟩ := hψ.deriv_chart_shadow hcσ hr
  have hev : ∀ᶠ t in 𝓝 σ, p (c t) ∈ e.source :=
    (hps.contMDiff_proj.continuous.continuousAt.comp hcσ.continuousAt).eventually
      (e.open_source.mem_nhds hsrc)
  have hevr : ∀ᶠ t in 𝓝 σ, c t ∈ range ψ :=
    hcσ.continuousAt.eventually (hψ.isOpen_range.mem_nhds hr)
  have hγeq : (fun t => e (p (c t))) =ᶠ[𝓝 σ]
      fun t => Reidemeister.shadowL (fibreInv ψ (c t)) := by
    filter_upwards [hevr] with t ht
    exact hψ.chart_proj_fibreInv ht
  have hγd : DifferentiableAt ℝ (fun t => e (p (c t))) σ := by
    refine DifferentiableAt.congr_of_eventuallyEq ?_ hγeq
    exact Reidemeister.shadowL.differentiableAt.comp σ (hΓ.differentiableAt (by simp))
  have hW : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I ∞ fun v => s (e.symm v) :=
    hps.contMDiff_section.comp (hψ.contMDiff_symm hps.contMDiff_proj)
  have hceq : c =ᶠ[𝓝 σ] (fun v => s (e.symm v)) ∘ fun t => e (p (c t)) := by
    filter_upwards [hev, hw] with t ht htw
    change c t = s (e.symm (e (p (c t))))
    rw [e.left_inv ht, hsec (c t) (mem_relCoreSet_iff.2 ⟨x, t, htw, rfl⟩)]
  have hcomp : mfderiv 𝓘(ℝ, ℝ) I ((fun v => s (e.symm v)) ∘ fun t => e (p (c t))) σ =
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I (fun v => s (e.symm v)) (e (p (c σ)))).comp
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (fun t => e (p (c t))) σ) :=
    mfderiv_comp σ (hW.mdifferentiable (by simp) _) hγd.mdifferentiableAt
  have h4 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (fun t => e (p (c t))) σ (1 : ℝ) =
      (0 : EuclideanSpace ℝ (Fin 2)) := by
    rw [mfderiv_eq_fderiv]
    exact h0
  have h5 : mfderiv 𝓘(ℝ, ℝ) I c σ (1 : ℝ) = 0 := by
    rw [hceq.mfderiv_eq, hcomp]
    exact (congrArg (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I (fun v => s (e.symm v))
      (e (p (c σ)))) h4).trans (map_zero _)
  exact hba.mfderiv_core_ne_zero hw h5

end Skein.RelFibred
