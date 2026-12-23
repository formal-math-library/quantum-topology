import Canon.Other.Proofs.Knot.Sphere.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Lemmas.TQFT.Surface.CircleReparam
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The height near the core of a tube in the three-sphere

The height is the last coordinate of `ℝ⁴`; its only critical points on the sphere are the poles.
If the core of a tube avoids them, and at each critical point of the height on the core the rays
of the normal disc in chosen directions are not level to first order, then near the core the
height has no critical point on the strips swept by those rays.

## Main definitions

* `Canon.ThinPosition.tubeHeight`: the height in the coordinates of the tube, the angle unrolled.

## Main results

* `Canon.ThinPosition.fderiv_tubeHeight_ne_zero`
* `Canon.ThinPosition.exists_standardEnd`
-/

noncomputable section

open Set Filter Function Module Topology Metric
open scoped Manifold ContDiff

namespace Canon.ThinPosition

attribute [local instance] finrank_real_complex_fact'

local instance : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- The height in the coordinates of a tube, the angle along the core unrolled. -/
def tubeHeight (f : Circle × ℂ → SphereThree) (q : ℝ × ℂ) : ℝ :=
  (f (Circle.exp q.1, q.2)).1 3

variable {f : Circle × ℂ → SphereThree}

theorem tubeHeight_add_two_pi (q : ℝ × ℂ) :
    tubeHeight f (q + (2 * Real.pi, 0)) = tubeHeight f q := by
  simp [tubeHeight]

/-- The coordinates of the tube with the angle unrolled. -/
theorem contMDiff_unrollTube :
    ContMDiff 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ fun q : ℝ × ℂ => (Circle.exp q.1, q.2) :=
  (contMDiff_circleExp.comp contDiff_fst.contMDiff).prodMk contDiff_snd.contMDiff

theorem contDiff_tubeHeight (hf : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ f) :
    ContDiff ℝ ∞ (tubeHeight f) :=
  (contDiff_piLp_apply (p := 2) (i := (3 : Fin 4))).comp
    (contMDiff_iff_contDiff.1 ((contMDiff_coe_sphere.comp hf).comp contMDiff_unrollTube))

/-- Off the poles the height has no critical point in the coordinates of a tube. -/
theorem fderiv_tubeHeight_ne_zero (hf : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ f)
    {q : ℝ × ℂ} (hq : (f (Circle.exp q.1, q.2)).1 3 ^ 2 ≠ 1) :
    fderiv ℝ (tubeHeight f) q ≠ 0 := by
  intro h0
  have hloc : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞
      (fun p : ℝ × ℂ => f (Circle.exp p.1, p.2)) q := by
    have h := ((TQFT.isLocalDiffeomorph_circleExp.prodMap
      (Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞).isLocalDiffeomorph) q).comp (g := f) _ _ (hf _)
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    exact h
  set x : SphereThree := f (Circle.exp q.1, q.2) with hx
  let pr : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := EuclideanSpace.proj (3 : Fin 4)
  have hcoe : MDifferentiableAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      (Subtype.val : SphereThree → EuclideanSpace ℝ (Fin 4)) x :=
    (contMDiff_coe_sphere x).mdifferentiableAt one_ne_zero
  have hF := (hloc.contMDiffAt.mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)).hasMFDerivAt
  have hcF := hcoe.hasMFDerivAt.comp q hF
  have hpcF := HasMFDerivAt.comp q (g := pr) pr.hasFDerivAt.hasMFDerivAt hcF
  let A : ℝ × ℂ →L[ℝ] ℝ := pr.comp ((mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      (Subtype.val : SphereThree → EuclideanSpace ℝ (Fin 4)) x).comp
        (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (fun p : ℝ × ℂ => f (Circle.exp p.1, p.2)) q))
  have hcomp : HasFDerivAt (tubeHeight f) A q := hasMFDerivAt_iff_hasFDerivAt.1 hpcF
  rw [hcomp.fderiv] at h0
  have hx1 : ‖x.1‖ = 1 := norm_eq_of_mem_sphere x
  -- the axis, made orthogonal to the point
  set v : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 3 1 - x.1 3 • x.1 with hv
  have hmem : v ∈ (ℝ ∙ x.1)ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    simp [hv, inner_sub_right, inner_smul_right, hx1, EuclideanSpace.inner_single_right]
  rw [← range_mvfderiv_subtypeVal (n := 3) x] at hmem
  obtain ⟨t, ht⟩ := hmem
  obtain ⟨p, rfl⟩ := (bijective_differential hloc (by simp)).2 t
  have hz : v 3 = 0 := by
    rw [← ht]
    exact DFunLike.congr_fun h0 p
  simp [hv] at hz
  exact hq (by linarith [sq (x.1 3)])

/-- The derivative of the height along a ray of the normal disc at the core. -/
theorem hasDerivAt_tubeHeight_ray (hf : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ f) (s : ℝ)
    (u : ℂ) : HasDerivAt (fun r : ℝ => tubeHeight f (s, r • u))
      (fderiv ℝ (tubeHeight f) (s, 0) (0, u)) 0 := by
  have h : HasDerivAt (fun r : ℝ => ((s, r • u) : ℝ × ℂ)) ((0, u) : ℝ × ℂ) 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) s).prodMk ((hasDerivAt_id (0 : ℝ)).smul_const u)
  exact (((contDiff_tubeHeight hf).differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt_of_eq
    0 h (by simp)

/-- The derivative of the height along the core. -/
theorem hasDerivAt_tubeHeight_core (hf : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ f) (s : ℝ) :
    HasDerivAt (fun s : ℝ => tubeHeight f (s, 0)) (fderiv ℝ (tubeHeight f) (s, 0) (1, 0)) s :=
  (((contDiff_tubeHeight hf).differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt s
    ((hasDerivAt_id s).prodMk (hasDerivAt_const s (0 : ℂ)))

/-- If rays in the directions `Z` are not level at the critical points of the height on the core,
the height has no critical point on the strips they sweep near the core; near the core there is
also no pole. -/
theorem exists_standardEnd (hf : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ f)
    (hpole : ∀ z : Circle, (f (z, 0)).1 3 ^ 2 ≠ 1) {Z : Set ℂ} (hZ : IsCompact Z)
    (h : ∀ s : ℝ, deriv (fun s => tubeHeight f (s, 0)) s = 0 →
      ∀ u ∈ Z, fderiv ℝ (tubeHeight f) (s, 0) (0, u) ≠ 0) :
    ∃ δ > 0, (∀ z : Circle, ∀ w : ℂ, ‖w‖ ≤ δ → (f (z, w)).1 3 ^ 2 ≠ 1) ∧
      ∀ u ∈ Z, ∀ s r : ℝ, |r| ≤ δ →
        fderiv ℝ (fun q : ℝ × ℝ => tubeHeight f (q.1, q.2 • u)) (s, r) ≠ 0 := by
  have hG := contDiff_tubeHeight hf.contMDiff
  set D : ℝ × ℂ → (ℝ × ℂ →L[ℝ] ℝ) := fderiv ℝ (tubeHeight f) with hD
  have hDc : Continuous D := hG.continuous_fderiv (by simp)
  have hDp : ∀ q, D (q + (2 * Real.pi, 0)) = D q := fun q => by
    rw [hD, ← fderiv_comp_add_right (f := tubeHeight f)]
    simp only [tubeHeight_add_two_pi]
  let T : Set (ℝ × ℂ) := Icc 0 (2 * Real.pi) ×ˢ Z
  have key : ∀ᶠ r : ℝ in 𝓝 0, ∀ p ∈ T,
      D (p.1, r • p.2) (1, 0) ≠ 0 ∨ D (p.1, r • p.2) (0, p.2) ≠ 0 := by
    refine (isCompact_Icc.prod hZ).eventually_forall_of_forall_eventually fun p hp => ?_
    have hc : Continuous fun q : ℝ × ℝ × ℂ => D (q.2.1, q.1 • q.2.2) := hDc.comp (by fun_prop)
    have h₁ : Continuous fun q : ℝ × ℝ × ℂ => D (q.2.1, q.1 • q.2.2) (1, 0) :=
      hc.clm_apply continuous_const
    have h₂ : Continuous fun q : ℝ × ℝ × ℂ => D (q.2.1, q.1 • q.2.2) (0, q.2.2) :=
      hc.clm_apply (by fun_prop)
    refine ((isOpen_ne.preimage h₁).union (isOpen_ne.preimage h₂)).mem_nhds ?_
    by_cases h0 : D (p.1, 0) (1, 0) = 0
    · have h' := h p.1 ((hasDerivAt_tubeHeight_core hf.contMDiff p.1).deriv.trans h0) p.2 hp.2
      exact .inr (by simpa using h')
    · exact .inl (by simpa using h0)
  have hpo : ∀ᶠ w : ℂ in 𝓝 0, ∀ z ∈ (univ : Set Circle), (f (z, w)).1 3 ^ 2 ≠ 1 := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun z _ => ?_
    exact (isOpen_ne.preimage ((((EuclideanSpace.proj (3 : Fin 4) :
      EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).continuous).comp (continuous_subtype_val.comp
        (hf.contMDiff.continuous.comp
          (continuous_snd.prodMk continuous_fst)))).pow 2)).mem_nhds (hpole z)
  obtain ⟨δ₁, hδ₁, hkey⟩ := Metric.eventually_nhds_iff.1 key
  obtain ⟨δ₂, hδ₂, hw⟩ := Metric.eventually_nhds_iff.1 hpo
  refine ⟨min δ₁ δ₂ / 2, by positivity, fun z w hwn => hw ?_ z (mem_univ _),
    fun u hu s r hr h0 => ?_⟩
  · rw [dist_zero_right]
    linarith [min_le_right δ₁ δ₂]
  have hd : HasFDerivAt (fun q : ℝ × ℝ => tubeHeight f (q.1, q.2 • u))
      ((D (s, r • u)).comp ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight u))) (s, r) :=
    ((hG.differentiable (by simp) _).hasFDerivAt).comp (f := fun q : ℝ × ℝ => (q.1, q.2 • u))
      (s, r) (hasFDerivAt_fst.prodMk (hasFDerivAt_snd.smul_const u))
  rw [hd.fderiv] at h0
  have h₁ : D (s, r • u) (1, 0) = 0 := by simpa using DFunLike.congr_fun h0 (1, 0)
  have h₂ : D (s, r • u) (0, u) = 0 := by simpa using DFunLike.congr_fun h0 (0, 1)
  have hper : Periodic (fun t => D (t, r • u)) (2 * Real.pi) := fun t => by
    simpa using hDp (t, r • u)
  obtain ⟨t, ht, e⟩ := hper.exists_mem_Ico₀ (by positivity) s
  have hrd : dist r 0 < δ₁ := by
    rw [Real.dist_0_eq_abs]
    linarith [min_le_left δ₁ δ₂]
  rcases hkey hrd (t, u) ⟨⟨ht.1, ht.2.le⟩, hu⟩ with h' | h'
  · exact h' ((DFunLike.congr_fun e _).symm.trans h₁)
  · exact h' ((DFunLike.congr_fun e _).symm.trans h₂)

end Canon.ThinPosition
