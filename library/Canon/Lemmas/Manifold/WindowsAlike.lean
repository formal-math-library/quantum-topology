/-
Any two windows in a connected open set of a vector space correspond under a diffeotopy.
-/
import Canon.Lemmas.Manifold.BallNormalise
import Canon.Lemmas.Manifold.SupportedFamilyConj
import Canon.Lemmas.Manifold.SupportedHomogeneity

/-!
# The disc theorem in an open set of a vector space

Let two maps embed a finite-dimensional normed space into one of its connected open sets.  If their
Jacobian determinants have the same sign at the origin, then a family of diffeomorphisms with compact
support in the open set, which starts at the identity, carries the first map to the second one on any
given ball.

## Main results

* `Manifold.exists_isSupportedFamily_eqOn_closedBall`: the theorem.
-/

open Set Function Filter Metric
open scoped ContDiff Topology

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- An embedding of the space contracts the image of the unit ball along itself. -/
theorem exists_isSupportedFamily_smul {e : E → E} (he : ContDiff ℝ ∞ e) (hi : Injective e)
    (hd : ∀ q, Bijective (fderiv ℝ e q)) {s : ℝ} (hs : 0 < s) :
    ∃ Θ : ℝ → E → E, IsSupportedFamily (range e) Θ ∧
      ∀ q ∈ closedBall (0 : E) 1, Θ 1 (e q) = e (s • q) := by
  have hf : ∀ x : E, HasFDerivAt (fun y : E => s • y) (s • ContinuousLinearMap.id ℝ E) x :=
    fun x => (hasFDerivAt_id x).const_smul s
  obtain ⟨Θ, hΘ, h⟩ := exists_supportedFamily_eqOn_ball (ψ := fun x : E => s • x) isOpen_univ
    (subset_univ _) (contDiff_const_smul s).contDiffOn (smul_right_injective E hs.ne').injOn
    (fun x _ => by
      rw [(hf x).fderiv]
      exact (LinearEquiv.smulOfNeZero ℝ E s hs.ne').bijective) (by
      rw [(hf 0).fderiv]
      show 0 < LinearMap.det (s • (LinearMap.id : E →ₗ[ℝ] E))
      rw [LinearMap.det_smul, LinearMap.det_id, mul_one]
      positivity)
  obtain ⟨T, hT, hTe⟩ := hΘ.exists_conj isOpen_univ he.contDiffOn hi.injOn fun q _ => hd q
  rw [image_univ] at hT
  exact ⟨T, hT, fun q hq => by rw [hTe 1 q (mem_univ q), h.self_of_nhdsSet q hq]⟩

/-- **The disc theorem in a connected open set.** -/
theorem exists_isSupportedFamily_eqOn_closedBall {O : Set E} (hO : IsOpen O) (hc : IsPreconnected O)
    {e e' : E → E} (he : ContDiff ℝ ∞ e) (hi : Injective e) (hd : ∀ q, Bijective (fderiv ℝ e q))
    (hr : range e ⊆ O) (he' : ContDiff ℝ ∞ e') (hi' : Injective e')
    (hd' : ∀ q, Bijective (fderiv ℝ e' q)) (hr' : range e' ⊆ O)
    (hdet : 0 < (fderiv ℝ e 0).det * (fderiv ℝ e' 0).det) (r : ℝ) :
    ∃ Θ : ℝ → E → E, IsSupportedFamily O Θ ∧ ∀ q ∈ closedBall (0 : E) r, Θ 1 (e q) = e' q := by
  -- it suffices to treat the unit ball
  suffices key : ∀ {e e' : E → E}, ContDiff ℝ ∞ e → Injective e → (∀ q, Bijective (fderiv ℝ e q)) →
      range e ⊆ O → ContDiff ℝ ∞ e' → Injective e' → (∀ q, Bijective (fderiv ℝ e' q)) →
      range e' ⊆ O → 0 < (fderiv ℝ e 0).det * (fderiv ℝ e' 0).det →
      ∃ Θ : ℝ → E → E, IsSupportedFamily O Θ ∧ ∀ q ∈ closedBall (0 : E) 1, Θ 1 (e q) = e' q by
    have hr0 : 0 < |r| + 1 := by positivity
    have hf : ∀ {f : E → E}, ContDiff ℝ ∞ f → ∀ q, HasFDerivAt (fun x => f ((|r| + 1) • x))
        ((fderiv ℝ f ((|r| + 1) • q)).comp ((|r| + 1) • ContinuousLinearMap.id ℝ E)) q :=
      fun {f} hf q => (hf.differentiable (by simp) _).hasFDerivAt.comp q
        ((hasFDerivAt_id q).const_smul _)
    have hb : ∀ {f : E → E}, ContDiff ℝ ∞ f → (∀ q, Bijective (fderiv ℝ f q)) → ∀ q,
        Bijective (fderiv ℝ (fun x => f ((|r| + 1) • x)) q) := fun h h' q => by
      rw [(hf h q).fderiv]
      exact (h' _).comp (LinearEquiv.smulOfNeZero ℝ E _ hr0.ne').bijective
    have hdt : ∀ {f : E → E}, ContDiff ℝ ∞ f → (fderiv ℝ (fun x => f ((|r| + 1) • x)) 0).det =
        (fderiv ℝ f 0).det * (|r| + 1) ^ Module.finrank ℝ E := fun {f} h => by
      rw [(hf h 0).fderiv, smul_zero]
      show LinearMap.det ((fderiv ℝ f 0 : E →ₗ[ℝ] E) ∘ₗ ((|r| + 1) • LinearMap.id)) = _
      rw [LinearMap.det_comp, LinearMap.det_smul, LinearMap.det_id, mul_one]
    obtain ⟨Θ, hΘ, h⟩ := key (e := fun x => e ((|r| + 1) • x)) (e' := fun x => e' ((|r| + 1) • x))
      (he.comp (contDiff_const_smul _)) (hi.comp (smul_right_injective E hr0.ne')) (hb he hd)
      (by rintro _ ⟨q, rfl⟩; exact hr (mem_range_self _)) (he'.comp (contDiff_const_smul _))
      (hi'.comp (smul_right_injective E hr0.ne')) (hb he' hd')
      (by rintro _ ⟨q, rfl⟩; exact hr' (mem_range_self _)) (by
        rw [hdt he, hdt he', mul_mul_mul_comm]
        positivity)
    refine ⟨Θ, hΘ, fun q hq => ?_⟩
    have h1 := h ((|r| + 1)⁻¹ • q) (by
      rw [mem_closedBall_zero_iff] at hq ⊢
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hr0.le, inv_mul_le_iff₀ hr0, mul_one]
      exact hq.trans ((le_abs_self r).trans (by linarith)))
    simpa only [smul_inv_smul₀ hr0.ne'] using h1
  intro e e' he hi hd hr he' hi' hd' hr' hdet
  have hcomplete : CompleteSpace E := FiniteDimensional.complete ℝ E
  -- the centre is moved to its place
  obtain ⟨Φ, hΦ, hΦe⟩ := exists_isSupportedFamily_apply_eq hO hc (hr (mem_range_self 0))
    (hr' (mem_range_self 0))
  have hΦd : ∀ x, DifferentiableAt ℝ (Φ 1) x := fun x => (hΦ.contDiff 1).differentiable (by simp) x
  set f : E → E := Φ 1 ∘ e
  have hf : ContDiff ℝ ∞ f := (hΦ.contDiff 1).comp he
  have hfi : Injective f := (hΦ.bijective 1).1.comp hi
  have hfd : ∀ q, fderiv ℝ f q = (fderiv ℝ (Φ 1) (e q)).comp (fderiv ℝ e q) := fun q =>
    fderiv_comp q (hΦd _) (he.differentiable (by simp) q)
  have hfb : ∀ q, Bijective (fderiv ℝ f q) := fun q => by
    rw [hfd]
    exact (hΦ.bijective_fderiv 1 _).comp (hd q)
  have hfO : range f ⊆ O := by
    rintro _ ⟨q, rfl⟩
    exact hΦ.mapsTo 1 (hr (mem_range_self q))
  -- a small ball goes into the image of the other map
  obtain ⟨hop, hg⟩ := contDiffOn_invFunOn_of_bijective_fderiv isOpen_univ he'.contDiffOn hi'.injOn
    fun q _ => hd' q
  rw [image_univ] at hop hg
  set g := invFunOn e' univ
  have hge : ∀ q, g (e' q) = q := fun q =>
    hi' (invFunOn_eq ⟨q, mem_univ q, rfl⟩)
  have heg : ∀ p ∈ range e', e' (g p) = p := by
    rintro _ ⟨q, rfl⟩
    rw [hge]
  obtain ⟨ε, hε, hεr⟩ := Metric.isOpen_iff.1 (hop.preimage hf.continuous) 0 ⟨0, hΦe.symm⟩
  have hs : 0 < ε / 2 := half_pos hε
  have hsW : ∀ x ∈ ball (0 : E) 2, f ((ε / 2) • x) ∈ range e' := fun x hx => hεr (by
    rw [mem_ball_zero_iff] at hx ⊢
    rw [norm_smul, Real.norm_of_nonneg hs.le]
    nlinarith)
  have hfs : ∀ x : E, HasFDerivAt (fun y : E => f ((ε / 2) • y))
      ((fderiv ℝ f ((ε / 2) • x)).comp ((ε / 2) • ContinuousLinearMap.id ℝ E)) x := fun x =>
    (hf.differentiable (by simp) _).hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul _)
  have hψ : ContDiffOn ℝ ∞ (fun x => g (f ((ε / 2) • x))) (ball 0 2) :=
    hg.comp (hf.comp (contDiff_const_smul _)).contDiffOn hsW
  have hψd : ∀ x ∈ ball (0 : E) 2, (fderiv ℝ e' (g (f ((ε / 2) • x)))).comp
      (fderiv ℝ (fun x => g (f ((ε / 2) • x))) x) =
        (fderiv ℝ f ((ε / 2) • x)).comp ((ε / 2) • ContinuousLinearMap.id ℝ E) := fun x hx => by
    have h1 := (he'.differentiable (by simp) (g (f ((ε / 2) • x)))).hasFDerivAt.comp x
      ((hψ.contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
    have h2 : (e' ∘ fun x => g (f ((ε / 2) • x))) =ᶠ[𝓝 x] fun y => f ((ε / 2) • y) := by
      filter_upwards [isOpen_ball.mem_nhds hx] with y hy using heg _ (hsW y hy)
    exact (h1.congr_of_eventuallyEq h2.symm).unique (hfs x)
  have hsb : Bijective ((ε / 2) • ContinuousLinearMap.id ℝ E) :=
    (LinearEquiv.smulOfNeZero ℝ E _ hs.ne').bijective
  obtain ⟨Ψ, hΨ, hΨψ⟩ := exists_supportedFamily_eqOn_ball isOpen_ball
    (closedBall_subset_ball one_lt_two) hψ (fun x hx y hy h => by
      have h1 := congrArg e' h
      rw [heg _ (hsW x hx), heg _ (hsW y hy)] at h1
      exact smul_right_injective E hs.ne' (hfi h1)) (fun x hx => by
      have h1 : Bijective ((fderiv ℝ f ((ε / 2) • x)).comp
        ((ε / 2) • ContinuousLinearMap.id ℝ E)) := (hfb _).comp hsb
      rw [← hψd x hx] at h1
      exact ((hd' _).of_comp_iff' _).1 h1) (by
      have h0 : g (f 0) = 0 := by
        rw [show f 0 = e' 0 from hΦe, hge]
      have h1 := congrArg ContinuousLinearMap.det (hψd 0 (mem_ball_self two_pos))
      rw [smul_zero, h0, hfd] at h1
      have h2 : ∀ A B : E →L[ℝ] E, (A.comp B).det = A.det * B.det := fun A B =>
        LinearMap.det_comp (A : E →ₗ[ℝ] E) B
      have h3 : 0 < ((ε / 2) • ContinuousLinearMap.id ℝ E).det := by
        show 0 < LinearMap.det ((ε / 2) • (LinearMap.id : E →ₗ[ℝ] E))
        rw [LinearMap.det_smul, LinearMap.det_id, mul_one]
        positivity
      rw [h2, h2, h2] at h1
      have h4 := hΦ.det_fderiv_pos 1 (e 0)
      have h5 : 0 < (fderiv ℝ e' 0).det * ((fderiv ℝ e' 0).det *
          (fderiv ℝ (fun x => g (f ((ε / 2) • x))) 0).det) := by
        rw [h1]
        calc 0 < (fderiv ℝ (Φ 1) (e 0)).det * ((ε / 2) • ContinuousLinearMap.id ℝ E).det *
            ((fderiv ℝ e 0).det * (fderiv ℝ e' 0).det) := by positivity
          _ = _ := by ring
      rw [← mul_assoc] at h5
      by_contra! h6
      exact h5.not_ge (mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg _) h6))
  obtain ⟨T, hT, hTe⟩ := hΨ.exists_conj isOpen_univ he'.contDiffOn hi'.injOn fun q _ => hd' q
  rw [image_univ] at hT
  obtain ⟨T', hT', hinv⟩ := (hT.mono hr').exists_inverse
  obtain ⟨S, hS, hSf⟩ := exists_isSupportedFamily_smul hf hfi hfb hs
  refine ⟨_, hT'.comp ((hS.mono hfO).comp hΦ), fun q hq => ?_⟩
  show T' 1 (S 1 (f q)) = e' q
  rw [hSf q hq, ← heg _ (hsW q (closedBall_subset_ball one_lt_two hq)),
    ← hΨψ.self_of_nhdsSet q hq, ← hTe 1 q (mem_univ q), (hinv 1 _).1]

end Manifold
