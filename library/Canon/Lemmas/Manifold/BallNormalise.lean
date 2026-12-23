/-
A smooth ball in a vector space is the image of the standard ball under a diffeotopy.
-/
import Canon.Lemmas.Manifold.GermExtension
import Canon.Lemmas.Surface.PlaneIsotopy

/-!
# The disc theorem in a vector space

A map which embeds a neighbourhood of the closed unit ball into a finite-dimensional normed space
and has positive Jacobian determinant at the centre agrees near the closed ball with the last
stage of a family of diffeomorphisms with compact support that starts at the identity.

The radial family `x ↦ t⁻¹ • (ψ (t • x) - ψ 0)` joins the map, up to a translation, to its
differential at the centre through embeddings, linear maps of positive determinant join the
differential to the identity, and the isotopy of embeddings extends to the space.

## Main results

* `Manifold.exists_supportedFamily_eqOn_ball`: the disc theorem in a vector space.
-/

open Set Function Filter Metric
open scoped ContDiff Topology

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The disc theorem in a vector space.**  A smooth map which is injective with bijective
differentials near the closed unit ball and has positive Jacobian determinant at the centre is,
near the closed ball, the last stage of a supported family. -/
theorem exists_supportedFamily_eqOn_ball {ψ : E → E} {W : Set E} (hW : IsOpen W)
    (hDW : closedBall (0 : E) 1 ⊆ W) (hψ : ContDiffOn ℝ ∞ ψ W) (hinj : InjOn ψ W)
    (hbij : ∀ x ∈ W, Bijective (fderiv ℝ ψ x)) (hdet : 0 < (fderiv ℝ ψ 0).det) :
    ∃ Θ : ℝ → E → E, IsSupportedFamily univ Θ ∧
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
  set L : E →L[ℝ] E := fderiv ℝ ψ 0 with hLdef
  set Le : E ≃L[ℝ] E := L.toContinuousLinearEquivOfDetNeZero hdet.ne' with hLe
  have hLe' : ∀ v, Le v = L v := fun v => rfl
  obtain ⟨A, hA, hAs, hA0, hA1⟩ := Surface.Plane.exists_linear_family L hdet
  -- the radial family
  set R : ℝ → E → E := fun t x => Hadamard.meanFDeriv g (t • x) x with hRdef
  have hR : ContDiff ℝ ∞ fun p : ℝ × E => R p.1 p.2 := Hadamard.contDiff_meanFDeriv_smul_apply hg
  have hR0 : ∀ x, R 0 x = L x := fun x => by
    simp only [R, zero_smul, Hadamard.meanFDeriv_zero, hgd 0 h0mem, L]
  have hRt : ∀ t, t ≠ 0 → ∀ x, R t x = t⁻¹ • g (t • x) := fun t ht x =>
    Hadamard.meanFDeriv_smul_apply hg hg0 ht x
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ closedBall (0 : E) 1,
      t • x ∈ closedBall (0 : E) 1 := fun t ht x hx => by
    rw [mem_closedBall_zero_iff] at hx ⊢
    rw [norm_smul, Real.norm_of_nonneg ht.1]
    exact mul_le_one₀ ht.2 (norm_nonneg x) hx
  have hsub : closedBall (0 : E) 1 ⊆ closedBall (0 : E) (δ + 1) :=
    closedBall_subset_closedBall (by linarith)
  have hRd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ closedBall (0 : E) 1,
      HasFDerivAt (R t) (fderiv ℝ ψ (t • x)) x := by
    intro t ht x hx
    by_cases h : t = 0
    · subst h
      rw [show R 0 = L from funext hR0, zero_smul]
      exact L.hasFDerivAt
    · have h1 : HasFDerivAt (fun y => t⁻¹ • g (t • y))
          (t⁻¹ • (fderiv ℝ g (t • x)).comp (t • ContinuousLinearMap.id ℝ E)) x :=
        (((hg.differentiable (by simp) (t • x)).hasFDerivAt).comp x
          ((hasFDerivAt_id x).const_smul t)).const_smul t⁻¹
      have h2 : t⁻¹ • (fderiv ℝ g (t • x)).comp (t • ContinuousLinearMap.id ℝ E) =
          fderiv ℝ g (t • x) := by
        ext v
        simp [smul_smul, inv_mul_cancel₀ h]
      rw [h2, hgd _ (hsub (hmem t ht x hx))] at h1
      rwa [show R t = fun y => t⁻¹ • g (t • y) from funext (hRt t h)]
  have hRinj : ∀ t ∈ Icc (0 : ℝ) 1, InjOn (R t) (closedBall (0 : E) 1) := by
    intro t ht x hx y hy e
    by_cases h : t = 0
    · subst h
      rw [hR0, hR0] at e
      exact Le.injective e
    · rw [hRt t h, hRt t h] at e
      have e' : g (t • x) = g (t • y) := smul_right_injective E (inv_ne_zero h) e
      rw [(hgψ _ (hsub (hmem t ht x hx))).eq_of_nhds, (hgψ _ (hsub (hmem t ht y hy))).eq_of_nhds,
        sub_left_inj] at e'
      exact smul_right_injective E h
        (hinj (hDW (hmem t ht x hx)) (hDW (hmem t ht y hy)) e')
  -- the isotopy of embeddings from the identity to `ψ`
  set τ : ℝ → ℝ := Real.smoothTransition with hτdef
  have hτI : ∀ s, τ s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  have hτ : ContDiff ℝ ∞ τ := Real.smoothTransition.contDiff
  let Ae : ℝ → E ≃L[ℝ] E := fun s =>
    Le.symm.trans ((A (1 - τ s)).toContinuousLinearEquivOfDetNeZero (hA _).ne')
  set f : ℝ → E → E := fun s x => τ s • ψ 0 + Ae s (R (τ s) x) with hfdef
  have hf : ContDiff ℝ ∞ (uncurry f) := by
    have h1 : ContDiff ℝ ∞ fun p : ℝ × E => Le.symm (R (τ p.1) p.2) :=
      Le.symm.contDiff.comp (hR.comp ((hτ.comp contDiff_fst).prodMk contDiff_snd))
    exact ((hτ.comp contDiff_fst).smul contDiff_const).add
      (hAs.comp ((contDiff_const.sub (hτ.comp contDiff_fst)).prodMk h1))
  have hf0 : ∀ y ∈ (univ : Set E), f 0 y = y := fun y _ => by
    have h : τ 0 = 0 := Real.smoothTransition.zero
    simp only [f, Ae, h, zero_smul, zero_add, hR0, sub_zero,
      ContinuousLinearEquiv.trans_apply, ← hLe', Le.symm_apply_apply]
    show A 1 y = y
    rw [hA1]
    rfl
  have hfd : ∀ s, ∀ x ∈ closedBall (0 : E) 1, HasFDerivAt (f s)
      ((Ae s : E →L[ℝ] E).comp (fderiv ℝ ψ (τ s • x))) x := fun s x hx =>
    ((Ae s : E →L[ℝ] E).hasFDerivAt.comp x (hRd _ (hτI s) x hx)).const_add _
  obtain ⟨Θ, σ, hΘ, -, -, -, hσ1, -, hag⟩ := exists_supportedFamily_extending
    (isCompact_closedBall (0 : E) 1) isOpen_univ (subset_univ _) hf.contDiffOn hf0 isOpen_univ
    isOpen_empty (fun s y hy => hy.1.elim)
    (fun s _ x hx y hy e => hRinj _ (hτI s) hx hy ((Ae s).injective (add_left_cancel e)))
    (fun s _ x hx => by
      rw [(hfd s x hx).fderiv]
      exact (Ae s).bijective.comp (hbij _ (hDW (hmem _ (hτI s) x hx))))
    (fun _ _ _ _ => Or.inl (mem_univ _))
  refine ⟨Θ, hΘ, ?_⟩
  rw [eventually_nhdsSet_iff_forall] at hag ⊢
  intro x hx
  filter_upwards [hag x hx, hgψ x (hsub hx)] with y hy hgy
  rw [hy 1, hσ1]
  have h : τ 1 = 1 := Real.smoothTransition.one
  have hR1 : R 1 y = ψ y - ψ 0 := by rw [hRt 1 one_ne_zero]; simpa using hgy
  simp only [f, Ae, h, one_smul, hR1, sub_self, ContinuousLinearEquiv.trans_apply]
  show ψ 0 + A 0 (Le.symm (ψ y - ψ 0)) = ψ y
  rw [hA0, ← hLe', Le.apply_symm_apply, add_sub_cancel]

end Manifold
