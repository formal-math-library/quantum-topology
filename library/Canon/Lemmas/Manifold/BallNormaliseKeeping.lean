/-
A smooth ball that respects a hyperplane is the image of the standard ball under a diffeotopy that
keeps the hyperplane.
-/
import Canon.Lemmas.Manifold.GermExtension
import Canon.Lemmas.Surface.PlaneIsotopy

/-!
# The disc theorem relative to a hyperplane

Let a map embed a neighbourhood of the closed unit ball of `V × ℝ` into this space, and let the
points of the hyperplane `V × {0}` be exactly those that it sends to the hyperplane.  If it has
positive Jacobian determinant at the centre and does not exchange the sides, then it agrees near the
closed ball with the last stage of a family of diffeomorphisms with compact support that starts at
the identity and keeps the hyperplane.

## Main results

* `Manifold.exists_supportedFamily_eqOn_ball_of_path`: the disc theorem for a given path from the
  differential at the centre to the identity, with the linear subspaces that are kept.
* `Manifold.exists_supportedFamily_eqOn_ball_keeping`: the disc theorem relative to a hyperplane.
-/

open Set Function Filter Metric
open scoped ContDiff Topology

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The disc theorem for a given path of linear maps.**  A smooth map which is injective with
bijective differentials near the closed unit ball is, near the closed ball, the last stage of a
supported family if its differential at the centre is joined to the identity.  The family keeps the
linear subspaces that the map and the path keep. -/
theorem exists_supportedFamily_eqOn_ball_of_path {ψ : E → E} {W : Set E} (hW : IsOpen W)
    (hDW : closedBall (0 : E) 1 ⊆ W) (hψ : ContDiffOn ℝ ∞ ψ W) (hinj : InjOn ψ W)
    (hbij : ∀ x ∈ W, Bijective (fderiv ℝ ψ x)) {A : ℝ → E →L[ℝ] E} (hA : ∀ t, (A t).det ≠ 0)
    (hAs : ContDiff ℝ ∞ fun p : ℝ × E => A p.1 p.2) (hA0 : A 0 = fderiv ℝ ψ 0)
    (hA1 : A 1 = ContinuousLinearMap.id ℝ E) :
    ∃ Θ : ℝ → E → E, IsSupportedFamily univ Θ ∧
      (∀ P : Submodule ℝ E, (∀ x ∈ W, ψ x ∈ P ↔ x ∈ P) → (∀ t x, A t x ∈ P ↔ x ∈ P) →
        ∀ t x, Θ t x ∈ P ↔ x ∈ P) ∧
      ∀ᶠ x in 𝓝ˢ (closedBall (0 : E) 1), Θ 1 x = ψ x := by
  have hcomplete : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨δ, hδ, hδW⟩ := (isCompact_closedBall (0 : E) 1).exists_cthickening_subset_open hW hDW
  rw [cthickening_closedBall hδ.le zero_le_one] at hδW
  -- a global smooth map which is `ψ - ψ 0` near the larger ball
  obtain ⟨χ, hχ, -, hχ1, C, hC, hCW, hχ0⟩ :=
    exists_contDiff_eq_one_near (isCompact_closedBall (0 : E) (δ + 1)) hW hδW
  set g : E → E := fun x => χ x • (ψ x - ψ 0) with hgdef
  have hg : ContDiff ℝ ∞ g := by
    refine contDiff_iff_contDiffAt.2 fun x => ?_
    by_cases hx : x ∈ W
    · exact hχ.contDiffAt.smul ((hψ.contDiffAt (hW.mem_nhds hx)).sub contDiffAt_const)
    · refine (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq ?_
      filter_upwards [hC.isClosed.isOpen_compl.mem_nhds fun h => hx (hCW h)] with y hy
      simp [g, hχ0 y hy]
  have hgψ : ∀ x ∈ closedBall (0 : E) (δ + 1), g =ᶠ[𝓝 x] fun y => ψ y - ψ 0 := by
    intro x hx
    filter_upwards [(eventually_nhdsSet_iff_forall.1 hχ1) x hx] with y hy
    simp [g, hy]
  have h0mem : (0 : E) ∈ closedBall (0 : E) (δ + 1) := mem_closedBall_self (by linarith)
  have hg0 : g 0 = 0 := by simp [g]
  have hgd : ∀ x ∈ closedBall (0 : E) (δ + 1), fderiv ℝ g x = fderiv ℝ ψ x := fun x hx => by
    rw [(hgψ x hx).fderiv_eq, fderiv_sub_const]
  let Ae : ℝ → E ≃L[ℝ] E := fun t => (A t).toContinuousLinearEquivOfDetNeZero (hA t)
  have hAe : ∀ t v, Ae t v = A t v := fun _ _ => rfl
  -- the radial family
  set R : ℝ → E → E := fun t x => Hadamard.meanFDeriv g (t • x) x with hRdef
  have hR : ContDiff ℝ ∞ fun p : ℝ × E => R p.1 p.2 := Hadamard.contDiff_meanFDeriv_smul_apply hg
  have hR0 : ∀ x, R 0 x = A 0 x := fun x => by
    simp only [R, zero_smul, Hadamard.meanFDeriv_zero, hgd 0 h0mem, hA0]
  have hRt : ∀ t, t ≠ 0 → ∀ x, R t x = t⁻¹ • g (t • x) := fun t ht x =>
    Hadamard.meanFDeriv_smul_apply hg hg0 ht x
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, ∀ r : ℝ, ∀ x ∈ closedBall (0 : E) r,
      t • x ∈ closedBall (0 : E) r := fun t ht r x hx => by
    rw [mem_closedBall_zero_iff] at hx ⊢
    rw [norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg x) ht.2).trans hx
  have hsub : closedBall (0 : E) 1 ⊆ closedBall (0 : E) (δ + 1) :=
    closedBall_subset_closedBall (by linarith)
  have hRd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ closedBall (0 : E) 1,
      HasFDerivAt (R t) (fderiv ℝ ψ (t • x)) x := by
    intro t ht x hx
    by_cases h : t = 0
    · subst h
      rw [show R 0 = A 0 from funext hR0, zero_smul, ← hA0]
      exact (A 0).hasFDerivAt
    · have h1 : HasFDerivAt (fun y => t⁻¹ • g (t • y))
          (t⁻¹ • (fderiv ℝ g (t • x)).comp (t • ContinuousLinearMap.id ℝ E)) x :=
        (((hg.differentiable (by simp) (t • x)).hasFDerivAt).comp x
          ((hasFDerivAt_id x).const_smul t)).const_smul t⁻¹
      have h2 : t⁻¹ • (fderiv ℝ g (t • x)).comp (t • ContinuousLinearMap.id ℝ E) =
          fderiv ℝ g (t • x) := by
        ext v
        simp [smul_smul, inv_mul_cancel₀ h]
      rw [h2, hgd _ (hsub (hmem t ht 1 x hx))] at h1
      rwa [show R t = fun y => t⁻¹ • g (t • y) from funext (hRt t h)]
  have hRinj : ∀ t ∈ Icc (0 : ℝ) 1, InjOn (R t) (closedBall (0 : E) 1) := by
    intro t ht x hx y hy e
    by_cases h : t = 0
    · subst h
      rw [hR0, hR0] at e
      exact (Ae 0).injective e
    · rw [hRt t h, hRt t h] at e
      have e' : g (t • x) = g (t • y) := smul_right_injective E (inv_ne_zero h) e
      rw [(hgψ _ (hsub (hmem t ht 1 x hx))).eq_of_nhds,
        (hgψ _ (hsub (hmem t ht 1 y hy))).eq_of_nhds, sub_left_inj] at e'
      exact smul_right_injective E h
        (hinj (hDW (hmem t ht 1 x hx)) (hDW (hmem t ht 1 y hy)) e')
  -- the isotopy of embeddings from the identity to `ψ`
  set τ : ℝ → ℝ := Real.smoothTransition with hτdef
  have hτI : ∀ s, τ s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  have hτ : ContDiff ℝ ∞ τ := Real.smoothTransition.contDiff
  let B : ℝ → E ≃L[ℝ] E := fun s => (Ae 0).symm.trans (Ae (1 - τ s))
  set f : ℝ → E → E := fun s x => τ s • ψ 0 + B s (R (τ s) x) with hfdef
  have hf : ContDiff ℝ ∞ (uncurry f) := by
    have h1 : ContDiff ℝ ∞ fun p : ℝ × E => (Ae 0).symm (R (τ p.1) p.2) :=
      (Ae 0).symm.contDiff.comp (hR.comp ((hτ.comp contDiff_fst).prodMk contDiff_snd))
    exact ((hτ.comp contDiff_fst).smul contDiff_const).add
      (hAs.comp ((contDiff_const.sub (hτ.comp contDiff_fst)).prodMk h1))
  have hf0 : ∀ y, f 0 y = y := fun y => by
    have h : τ 0 = 0 := Real.smoothTransition.zero
    simp only [f, B, h, zero_smul, zero_add, hR0, sub_zero, ContinuousLinearEquiv.trans_apply,
      ← hAe, ContinuousLinearEquiv.symm_apply_apply]
    rw [hAe, hA1]
    rfl
  have hfd : ∀ s, ∀ x ∈ closedBall (0 : E) 1, HasFDerivAt (f s)
      ((B s : E →L[ℝ] E).comp (fderiv ℝ ψ (τ s • x))) x := fun s x hx =>
    ((B s : E →L[ℝ] E).hasFDerivAt.comp x (hRd _ (hτI s) x hx)).const_add _
  obtain ⟨Θ, σ, hΘ, -, hΘP, -, -, hσ1, -, hag⟩ := exists_supportedFamily_extending_keeping
    (isCompact_closedBall (0 : E) 1) (isOpen_ball (x := (0 : E)) (ε := δ + 1))
    (closedBall_subset_ball (by linarith)) hf.contDiffOn (fun y _ => hf0 y) isOpen_univ
    isOpen_empty (fun s y hy => hy.1.elim)
    (fun s _ x hx y hy e => hRinj _ (hτI s) hx hy ((B s).injective (add_left_cancel e)))
    (fun s _ x hx => by
      rw [(hfd s x hx).fderiv]
      exact (B s).bijective.comp (hbij _ (hDW (hmem _ (hτI s) 1 x hx))))
    (fun _ _ _ _ => Or.inl (mem_univ _))
  refine ⟨Θ, hΘ, fun P hP hPA => hΘP P fun r _ y hy => ?_, ?_⟩
  · have h0P : ψ 0 ∈ P := (hP 0 (hDW (mem_closedBall_self zero_le_one))).2 P.zero_mem
    have hyb := ball_subset_closedBall hy
    have hRP : R (τ r) y ∈ P ↔ y ∈ P := by
      by_cases h : τ r = 0
      · rw [h, hR0, hPA]
      · have hm := hmem _ (hτI r) _ y hyb
        rw [hRt _ h, P.smul_mem_iff (inv_ne_zero h), (hgψ _ hm).eq_of_nhds, P.sub_mem_iff_left h0P,
          hP _ (hδW hm), P.smul_mem_iff h]
    have hBP : B r (R (τ r) y) ∈ P ↔ R (τ r) y ∈ P := by
      have h1 : ∀ x, (Ae 0).symm x ∈ P ↔ x ∈ P := fun x => by
        rw [← hPA 0, ← hAe, ContinuousLinearEquiv.apply_symm_apply]
      simp only [B, ContinuousLinearEquiv.trans_apply, hAe, hPA, h1]
    rw [← hRP, ← hBP]
    exact P.add_mem_iff_right (P.smul_mem _ h0P)
  · rw [eventually_nhdsSet_iff_forall] at hag ⊢
    intro x hx
    filter_upwards [hag x hx, hgψ x (hsub hx)] with y hy hgy
    rw [hy 1, hσ1]
    have h : τ 1 = 1 := Real.smoothTransition.one
    have hR1 : R 1 y = ψ y - ψ 0 := by rw [hRt 1 one_ne_zero]; simpa using hgy
    simp only [f, B, h, one_smul, hR1, sub_self, ContinuousLinearEquiv.trans_apply,
      ContinuousLinearEquiv.apply_symm_apply, add_sub_cancel]

/-- **The disc theorem relative to a hyperplane.** -/
theorem exists_supportedFamily_eqOn_ball_keeping {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] {ψ : V × ℝ → V × ℝ} {W : Set (V × ℝ)} (hW : IsOpen W)
    (hDW : closedBall (0 : V × ℝ) 1 ⊆ W) (hψ : ContDiffOn ℝ ∞ ψ W) (hinj : InjOn ψ W)
    (hbij : ∀ x ∈ W, Bijective (fderiv ℝ ψ x)) (hkeep : ∀ x ∈ W, (ψ x).2 = 0 ↔ x.2 = 0)
    (hdet : 0 < ((ContinuousLinearMap.fst ℝ V ℝ).comp
      ((fderiv ℝ ψ 0).comp (ContinuousLinearMap.inl ℝ V ℝ))).det)
    (hside : 0 < (fderiv ℝ ψ 0 (0, 1)).2) :
    ∃ Θ : ℝ → V × ℝ → V × ℝ, IsSupportedFamily univ Θ ∧
      (∀ t x, (Θ t x).2 = 0 ↔ x.2 = 0) ∧
      ∀ᶠ x in 𝓝ˢ (closedBall (0 : V × ℝ) 1), Θ 1 x = ψ x := by
  have h0 : (0 : V × ℝ) ∈ W := hDW (mem_closedBall_self zero_le_one)
  set L : V × ℝ →L[ℝ] V × ℝ := fderiv ℝ ψ 0 with hL
  have hψd : HasFDerivAt ψ L 0 := ((hψ.contDiffAt (hW.mem_nhds h0)).differentiableAt
    (by simp)).hasFDerivAt
  obtain ⟨M, hM, hMs, hM0, hM1⟩ := Surface.Plane.exists_linear_family _ hdet
  set w : V := (L (0, 1)).1 with hw
  set μ : ℝ := (L (0, 1)).2 with hμ
  -- the differential respects the hyperplane
  have hLv : ∀ v : V, (L (v, 0)).2 = 0 := fun v => by
    have h1 : HasDerivAt (fun s : ℝ => (ψ (s • (v, (0 : ℝ)))).2) (L (v, 0)).2 0 := by
      have h2 : HasDerivAt (fun s : ℝ => s • (v, (0 : ℝ))) (v, (0 : ℝ)) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const (v, (0 : ℝ))
      have h3 : HasFDerivAt ψ L ((0 : ℝ) • (v, (0 : ℝ))) := by rwa [zero_smul]
      exact (hasFDerivAt_snd.comp_hasDerivAt (0 : ℝ) (h3.comp_hasDerivAt (0 : ℝ) h2))
    refine h1.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_)
    have h4 : Tendsto (fun s : ℝ => s • (v, (0 : ℝ))) (𝓝 0) (𝓝 0) := by
      have : Continuous fun s : ℝ => s • (v, (0 : ℝ)) := by fun_prop
      simpa using this.tendsto 0
    filter_upwards [h4.eventually (hW.mem_nhds h0)] with s hs
    exact (hkeep _ hs).2 (by simp)
  have hLa : ∀ x : V × ℝ, L x = (M 0 x.1 + x.2 • w, μ * x.2) := fun x => by
    have h1 : x = (x.1, 0) + x.2 • ((0 : V), (1 : ℝ)) := by ext <;> simp
    have h2 : M 0 x.1 = (L (x.1, 0)).1 := by rw [hM0]; rfl
    rw [h2]
    conv_lhs => rw [h1, map_add, map_smul]
    ext
    · simp [hw]
    · simp [hLv, hμ, mul_comm]
  -- the path to the identity
  let A : ℝ → V × ℝ →L[ℝ] V × ℝ := fun s =>
    ((M s).comp (ContinuousLinearMap.fst ℝ V ℝ) +
      (ContinuousLinearMap.snd ℝ V ℝ).smulRight ((1 - s) • w)).prod
      (Real.exp ((1 - s) * Real.log μ) • ContinuousLinearMap.snd ℝ V ℝ)
  have hAx : ∀ s x, A s x = (M s x.1 + x.2 • (1 - s) • w, Real.exp ((1 - s) * Real.log μ) * x.2) :=
    fun _ _ => rfl
  have hA2 : ∀ s x, (A s x).2 = 0 ↔ x.2 = 0 := fun s x => by
    rw [hAx]
    simp [(Real.exp_pos _).ne']
  have hAdet : ∀ s, (A s).det ≠ 0 := fun s => by
    have hinj : Injective (A s) := by
      refine (injective_iff_map_eq_zero (A s)).2 fun x hx => ?_
      have h2 : x.2 = 0 := (hA2 s x).1 (by rw [hx]; rfl)
      have h3 : M s x.1 = 0 := by
        have := congrArg Prod.fst ((hAx s x).symm.trans hx)
        simpa [h2] using this
      have h4 : Injective (M s) := ((M s).toContinuousLinearEquivOfDetNeZero (hM s).ne').injective
      exact Prod.ext ((map_eq_zero_iff _ h4).1 h3) h2
    have h5 : IsUnit (A s : V × ℝ →ₗ[ℝ] V × ℝ) :=
      (LinearMap.isUnit_iff_ker_eq_bot _).2 (LinearMap.ker_eq_bot.2 hinj)
    exact (LinearMap.isUnit_det _ h5).ne_zero
  have hAs : ContDiff ℝ ∞ fun p : ℝ × V × ℝ => A p.1 p.2 := by
    have h1 : ContDiff ℝ ∞ fun p : ℝ × V × ℝ => M p.1 p.2.1 :=
      hMs.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))
    simp only [hAx]
    fun_prop
  obtain ⟨Θ, hΘ, hΘP, h⟩ := exists_supportedFamily_eqOn_ball_of_path hW hDW hψ hinj hbij hAdet hAs
    (ContinuousLinearMap.ext fun x => by rw [← hL, hLa]; simp [hAx, Real.exp_log hside])
    (ContinuousLinearMap.ext fun x => by simp [hAx, hM1])
  refine ⟨Θ, hΘ, fun t x => ?_, h⟩
  have h1 := hΘP (LinearMap.ker (LinearMap.snd ℝ V ℝ)) (by simpa using hkeep) (by simpa using hA2)
  simpa using h1 t x

end Manifold
