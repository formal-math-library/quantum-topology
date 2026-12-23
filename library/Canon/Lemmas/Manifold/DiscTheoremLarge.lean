/-
The disc theorem for balls of any radius.
-/
import Canon.Lemmas.FloerLinks.BallCoordinates.DiscTheorem

/-!
# The disc theorem for larger balls

Two maps of the Euclidean space into an oriented manifold, which are positively oriented
parametrisations of balls of radius `b` in a connected open set `W`, agree on a smaller concentric
ball up to a diffeomorphism with compact support in `W`.

## Main results

* `Manifold.exists_isLocalDiffeomorph_smul`: the space as an open ball.
* `Manifold.exists_diffeomorph_eqOn_closedBall_of_isPreconnected`: the disc theorem.
-/

open Set Function Metric Manifold Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

/-- The space as the open ball of radius `b`, where the closed unit ball becomes that of radius
`r`. -/
theorem exists_isLocalDiffeomorph_smul {n : ℕ} {r b : ℝ} (hr : 0 < r) (hrb : r < b) :
    ∃ φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ φ ∧ Injective φ ∧
      (Orientation.euclidean n).Preserves (Orientation.euclidean n) φ ∧ (∀ v, φ v ∈ ball 0 b) ∧
      ∀ v ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, φ v = r • v := by
  obtain ⟨ψ, σ, hψ, hσ, hψb, hσψ, -, hfix, -⟩ :=
    exists_radialSqueeze (E := EuclideanSpace ℝ (Fin n)) hr.le hrb
  have hmem (w) : ψ (r • w) ∈ ball (0 : EuclideanSpace ℝ (Fin n)) b := mem_ball_zero_iff.2 (hψb _)
  have hs : ContDiff ℝ ∞ fun w => ψ (r • w) := hψ.comp (contDiff_const_smul r)
  have hinv : LeftInverse (fun y => r⁻¹ • σ y) fun w => ψ (r • w) := fun w => by
    show r⁻¹ • σ (ψ (r • w)) = w
    rw [hσψ, inv_smul_smul₀ hr.ne']
  have hbij (w) : Bijective (fderiv ℝ (fun w => ψ (r • w)) w) := by
    have h1 := (((hσ.contDiffAt (isOpen_ball.mem_nhds (hmem w))).differentiableAt
      (by simp)).hasFDerivAt.const_smul r⁻¹).comp w (hs.differentiable (by simp) w).hasFDerivAt
    have h2 := h1.unique ((hasFDerivAt_id w).congr_of_eventuallyEq (.of_forall hinv))
    have h3 : Injective (fderiv ℝ (fun w => ψ (r • w)) w) :=
      LeftInverse.injective (g := r⁻¹ • fderiv ℝ σ (ψ (r • w))) fun u => DFunLike.congr_fun h2 u
    exact ⟨h3, LinearMap.surjective_of_injective
      (f := (fderiv ℝ (fun w => ψ (r • w)) w).toLinearMap) h3⟩
  have hball (v) (hv : v ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) : ψ (r • v) = r • v := by
    refine hfix _ ?_
    rw [norm_smul, Real.norm_of_nonneg hr.le]
    exact mul_le_of_le_one_right hr.le (mem_closedBall_zero_iff.1 hv)
  have h0 : 0 < LinearMap.det (fderiv ℝ (fun w => ψ (r • w)) 0 : EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin n)) := by
    have h1 : (fun w => ψ (r • w)) =ᶠ[𝓝 0] fun w => r • w :=
      eventually_of_mem (ball_mem_nhds _ one_pos) fun v hv => hball v (ball_subset_closedBall hv)
    have h2 : fderiv ℝ (fun w : EuclideanSpace ℝ (Fin n) => r • w) 0 = r • .id ℝ _ :=
      ((hasFDerivAt_id _).const_smul r).fderiv
    rw [h1.fderiv_eq, h2, ContinuousLinearMap.toLinearMap_smul, ContinuousLinearMap.coe_id,
      LinearMap.det_smul, LinearMap.det_id, mul_one]
    positivity
  exact ⟨_, FloerLinks.Ball.isLocalDiffeomorph_of_bijective_fderiv hs hbij, hinv.injective,
    fun v => Orientation.preservesAt_ofModel_of_det_pos _
      (FloerLinks.Ball.det_fderiv_pos_of_bijective isPreconnected_univ
        (hs.continuous_fderiv (by simp)).continuousOn (fun x _ => hbij x) (mem_univ 0) h0
        (mem_univ v)), hmem, hball⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {n : ℕ}

/-- **The disc theorem for larger balls.** -/
theorem exists_diffeomorph_eqOn_closedBall_of_isPreconnected (o : Orientation I M) {W : Set M}
    (hWo : IsOpen W) (hW : IsPreconnected W) (hWi : ∀ x ∈ W, I.IsInteriorPoint x) {r b : ℝ}
    (hr : 0 < r) (hrb : r < b) {f f' : EuclideanSpace ℝ (Fin n) → M}
    (hf : IsLocalDiffeomorph (𝓡 n) I ∞ f) (hinj : InjOn f (ball 0 b))
    (hfo : (Orientation.euclidean n).Preserves o f) (hfW : MapsTo f (ball 0 b) W)
    (hf' : IsLocalDiffeomorph (𝓡 n) I ∞ f') (hinj' : InjOn f' (ball 0 b))
    (hfo' : (Orientation.euclidean n).Preserves o f') (hfW' : MapsTo f' (ball 0 b) W) :
    ∃ g : M ≃ₘ^∞⟮I, I⟯ M, (∀ o : Orientation I M, o.Preserves o g) ∧
      (∃ K, IsCompact K ∧ K ⊆ W ∧ ∀ x ∉ K, g x = x) ∧
      ∀ v ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r, g (f v) = f' v := by
  obtain ⟨φ, hφ, hφi, hφo, hφb, hφr⟩ := exists_isLocalDiffeomorph_smul (n := n) hr hrb
  obtain ⟨g, hg, hgK, hgf⟩ := exists_diffeomorph_eqOn_ball_of_isPreconnected o hWo hW hWi
    (i := f ∘ φ) (i' := f' ∘ φ) (fun v => IsLocalDiffeomorphAt.comp _ _ (hφ v) (hf (φ v)))
    (fun u v h => hφi (hinj (hφb u) (hφb v) h))
    (fun v => Orientation.PreservesAt.comp (hfo (φ v)) (hφo v)
      (hf.mdifferentiable (by simp) _) (hφ.mdifferentiable (by simp) v)) (fun v => hfW (hφb v))
    (fun v => IsLocalDiffeomorphAt.comp _ _ (hφ v) (hf' (φ v)))
    (fun u v h => hφi (hinj' (hφb u) (hφb v) h))
    (fun v => Orientation.PreservesAt.comp (hfo' (φ v)) (hφo v)
      (hf'.mdifferentiable (by simp) _) (hφ.mdifferentiable (by simp) v)) fun v => hfW' (hφb v)
  refine ⟨g, hg, hgK, fun v hv => ?_⟩
  have h1 : r⁻¹ • v ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    rw [mem_closedBall_zero_iff] at hv ⊢
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le)]
    exact (inv_mul_le_one₀ hr).2 hv
  have h2 := hgf _ h1
  rwa [comp_apply, comp_apply, hφr _ h1, smul_inv_smul₀ hr.ne'] at h2

end Manifold
