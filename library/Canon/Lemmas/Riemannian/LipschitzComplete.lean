import Canon.Lemmas.Riemannian.Warped
import Canon.Riemannian.Complete
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.Topology.Separation.Regular

/-!
# Completeness from a proper function that does not increase distances

Let `M` be a manifold whose tangent spaces carry extended norms, and `β` a `C¹` real function on
`M` whose derivative at each point is bounded by the extended norm. Then `β` does not increase
the Riemannian distance: `|β x - β y|` is at most the distance of `x` and `y`
(`Riemannian.ofReal_abs_sub_le_riemannianEDist_of_mfderiv`), since the integral of the derivative
of `β` along a path is at most the length of the path
(`Riemannian.ofReal_abs_sub_le_pathELength`).

For a smooth Riemannian metric `g` on a Hausdorff manifold this gives a criterion of
completeness (`Riemannian.IsComplete.of_lipschitz_proper`): if moreover the sets `{β ≤ c}` are
compact, then `g` is complete.  A Cauchy sequence has bounded values of `β`, so it stays in a
compact set and has a cluster point, to which it converges.
-/

open scoped Manifold ENNReal Topology ContDiff
open Set MeasureTheory Filter Bundle

namespace Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

/-- On a manifold whose tangent spaces carry extended norms, a `C¹` real function `β` whose
derivative at each point is bounded by the extended norm changes along a `C¹` path by at most the
length of the path. -/
theorem ofReal_abs_sub_le_pathELength [∀ x : M, ENorm (TangentSpace 𝓘(ℝ, E) x)] {β : M → ℝ}
    (hβ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 β)
    (hb : ∀ (x : M) (v : TangentSpace 𝓘(ℝ, E) x),
      ENNReal.ofReal (@abs ℝ _ _ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) β x v)) ≤ ‖v‖ₑ)
    {γ : ℝ → M} (hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 γ (Icc 0 1)) :
    ENNReal.ofReal |β (γ 0) - β (γ 1)| ≤ Manifold.pathELength 𝓘(ℝ, E) γ 0 1 := by
  rw [Manifold.pathELength_eq_lintegral_mfderivWithin_Icc]
  have hψ : ContDiffOn ℝ 1 (β ∘ γ) (Icc 0 1) :=
    contMDiffOn_iff_contDiffOn.1 (hβ.comp_contMDiffOn hγ)
  have h1 := enorm_sub_le_lintegral_derivWithin_Icc_of_contDiffOn_Icc hψ zero_le_one
  calc ENNReal.ofReal |β (γ 0) - β (γ 1)| = ‖(β ∘ γ) 1 - (β ∘ γ) 0‖ₑ := by
        rw [Function.comp_apply, Function.comp_apply, abs_sub_comm, Real.enorm_eq_ofReal_abs]
    _ ≤ ∫⁻ t in Icc 0 1, ‖derivWithin (β ∘ γ) (Icc 0 1) t‖ₑ := h1
    _ ≤ _ := by
        apply setLIntegral_mono' measurableSet_Icc
        intro t ht
        have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (0 : ℝ) 1) t :=
          (uniqueDiffOn_Icc zero_lt_one t ht).uniqueMDiffWithinAt
        have hc : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (β ∘ γ) (Icc 0 1) t =
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) β (γ t)).comp
              (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ (Icc 0 1) t) :=
          mfderiv_comp_mfderivWithin t ((hβ (γ t)).mdifferentiableAt one_ne_zero)
            ((hγ t ht).mdifferentiableWithinAt one_ne_zero) hu
        have hd : derivWithin (β ∘ γ) (Icc 0 1) t =
            mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) β (γ t) (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ (Icc 0 1) t 1) := by
          rw [← fderivWithin_derivWithin, ← mfderivWithin_eq_fderivWithin, hc]
          rfl
        rw [Real.enorm_eq_ofReal_abs, hd]
        exact hb (γ t) _

/-- On a manifold whose tangent spaces carry extended norms, a `C¹` real function whose
derivative at each point is bounded by the extended norm does not increase the Riemannian
distance. -/
theorem ofReal_abs_sub_le_riemannianEDist_of_mfderiv [∀ x : M, ENorm (TangentSpace 𝓘(ℝ, E) x)]
    {β : M → ℝ} (hβ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 β)
    (hb : ∀ (x : M) (v : TangentSpace 𝓘(ℝ, E) x),
      ENNReal.ofReal (@abs ℝ _ _ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) β x v)) ≤ ‖v‖ₑ) (x y : M) :
    ENNReal.ofReal |β x - β y| ≤ Manifold.riemannianEDist 𝓘(ℝ, E) x y := by
  by_contra h
  obtain ⟨γ, h0, h1, hγ, hlt⟩ := Manifold.exists_lt_of_riemannianEDist_lt (not_le.1 h)
  have h2 := ofReal_abs_sub_le_pathELength hβ hb hγ
  rw [h0, h1] at h2
  exact (lt_irrefl _) (hlt.trans_le h2)

/-- **A proper function that does not increase distances makes the metric complete.**  Let `g`
be a smooth Riemannian metric on a Hausdorff manifold and `β` a `C¹` real function with
`|dβ(v)| ≤ √(g(v, v))` for all tangent vectors `v`, whose sets `{β ≤ c}` are compact. Then `g`
is complete. -/
theorem IsComplete.of_lipschitz_proper [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x))
    (β : M → ℝ) (hβ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 β)
    (hβ' : ∀ (x : M) (v : TangentSpace 𝓘(ℝ, E) x),
      @abs ℝ _ _ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) β x v) ≤ √(g.inner x v v))
    (hproper : ∀ c : ℝ, IsCompact {x | β x ≤ c}) : IsComplete g := by
  let _ : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have : IsContinuousRiemannianBundle E (fun x : M => TangentSpace 𝓘(ℝ, E) x) :=
    isContinuousRiemannianBundle g
  -- the space is locally compact, hence regular
  have hwlc : WeaklyLocallyCompactSpace M :=
    ⟨fun x => ⟨{y | β y ≤ β x + 1}, hproper _, mem_of_superset
      ((isOpen_lt hβ.continuous continuous_const).mem_nhds (lt_add_one (β x)))
      fun y (hy : β y < β x + 1) => hy.le⟩⟩
  -- `β` does not increase the Riemannian distance
  have hlip : ∀ x y : M, ENNReal.ofReal |β x - β y| ≤ Manifold.riemannianEDist 𝓘(ℝ, E) x y :=
    ofReal_abs_sub_le_riemannianEDist_of_mfderiv hβ fun x v => by
      rw [← ofReal_norm, norm_eq_sqrt_real_inner]
      exact ENNReal.ofReal_le_ofReal (hβ' x v)
  intro u hu
  let _ : PseudoEMetricSpace M := PseudoEMetricSpace.ofRiemannianMetric 𝓘(ℝ, E) M
  have hu' := (forall_ofReal_iff (P := fun r => ∃ N, ∀ m ≥ N, ∀ k ≥ N,
    Manifold.riemannianEDist 𝓘(ℝ, E) (u m) (u k) < r)
    (fun a b hab ⟨N, hN⟩ => ⟨N, fun m hm k hk => (hN m hm k hk).trans_le hab⟩)).1 hu
  have hc : CauchySeq u := EMetric.cauchySeq_iff.2 hu'
  -- the sequence stays in a compact set
  obtain ⟨N, hN⟩ := hu 1 one_pos
  have hK : ∀ᶠ m in atTop, u m ∈ {x | β x ≤ β (u N) + 1} := by
    filter_upwards [eventually_ge_atTop N] with m hm
    have h1 := (hlip (u m) (u N)).trans_lt (hN m hm N le_rfl)
    have h2 := (ENNReal.ofReal_lt_ofReal_iff one_pos).1 h1
    have h3 := (abs_lt.1 h2).2
    exact le_of_lt (by linarith)
  obtain ⟨x, -, hx⟩ := (hproper (β (u N) + 1)).exists_clusterPt (f := map u atTop)
    (le_principal_iff.2 (mem_map.2 hK))
  exact ⟨x, tendsto_riemannianEDist_of_tendsto g (le_nhds_of_cauchy_adhp hc hx)⟩

end Riemannian
