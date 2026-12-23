/-
A tube from the pole of a ball to a plane.
-/
import Canon.Lemmas.Bordism.StableInvariance.Radial
import Canon.Lemmas.Manifold.LocalDiffeomorphAtInjOn
import Canon.Lemmas.Manifold.Orientation.EuclideanDet
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A tube from the pole of a ball to a plane

Let `φ` parametrise a neighbourhood of the point `φ 0` of the unit sphere of `V`, and let `G` be the
differential at `(0, 0)` of the rays `(t, w) ↦ (1 + t) φ w`.  In the chart
`x ↦ (2 - (G⁻¹ x)₁, c (G⁻¹ x)₂)` the unit ball is seen in `(0, ∞) × E`, with its pole `φ 0` at
`(1, 0)`.  A tube leads from the pole to the plane `{0} × E`: it starts along the rays and ends
upright.  Its core is straight, and it is thin enough to miss the ball.

## Main definitions

* `Manifold.rayChart G c`: the chart.

## Main results

* `Manifold.exists_ray_tube`: the tube.
* `Manifold.preservesAt_rayChart`: the chart preserves orientation when `φ` reverses it.
-/

open Set Function Filter Topology Metric
open scoped Manifold ContDiff InnerProductSpace

noncomputable section

namespace Manifold

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V]

/-- The chart in which the pole of the unit ball is at height one above the plane and the ball above
its pole; `G` is the differential at the pole of the rays. -/
def rayChart (G : (ℝ × E) ≃L[ℝ] V) (c : ℝ) (x : V) : ℝ × E :=
  (2 - (G.symm x).1, c • (G.symm x).2)

/-- The chart is injective. -/
theorem injective_rayChart (G : (ℝ × E) ≃L[ℝ] V) {c : ℝ} (hc : 0 < c) :
    Injective (rayChart G c) := fun x y h => by
  obtain ⟨h2, h3⟩ := Prod.mk.inj h
  exact G.symm.injective (Prod.ext (sub_right_injective h2) (smul_right_injective _ hc.ne' h3))

/-- The chart is smooth. -/
theorem contDiff_rayChart (G : (ℝ × E) ≃L[ℝ] V) (c : ℝ) : ContDiff ℝ ∞ (rayChart G c) :=
  (contDiff_const.sub (contDiff_fst.comp G.symm.contDiff)).prodMk
    ((contDiff_snd.comp G.symm.contDiff).const_smul c)

/-- **The tube from the pole to the plane.** -/
theorem exists_ray_tube [FiniteDimensional ℝ E] {φ : E → V} (hφ : ContDiff ℝ ∞ φ)
    (h1 : ∀ w, ‖φ w‖ = 1) {G : (ℝ × E) ≃L[ℝ] V}
    (hG : HasFDerivAt (fun q : ℝ × E => (1 + q.1) • φ q.2) (G : (ℝ × E) →L[ℝ] V) 0) :
    ∃ c > (0 : ℝ),
      (∀ x ∈ ball (0 : V) 2, 0 < (rayChart G c x).1 ∧ ‖(rayChart G c x).2‖ < 1) ∧
      ∃ b > 0, ∃ T : ℝ × E → ℝ × E,
        (∀ q ∈ Icc (0 : ℝ) 1 ×ˢ ball (0 : E) b,
          IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × E) 𝓘(ℝ, ℝ × E) ∞ T q) ∧
        InjOn T (Icc (0 : ℝ) 1 ×ˢ ball (0 : E) b) ∧
        (∀ s ≤ 1 / 3, ∀ w, T (s, w) = rayChart G c ((1 + s) • φ w)) ∧
        (∀ s ≥ 2 / 3, ∀ w, T (s, w) = (1 - s, w)) ∧
        ∀ s ∈ Icc (0 : ℝ) 1, ∀ w ∈ ball (0 : E) b, (s < 1 → 0 < (T (s, w)).1) ∧
          ‖(T (s, w)).2‖ < 1 ∧ (0 < s → ∀ x, rayChart G c x = T (s, w) → 1 < ‖x‖) := by
  set p := φ 0 with hp
  set D := fderiv ℝ φ 0 with hD
  have hφ0 : HasFDerivAt φ D 0 := (hφ.differentiable (by simp) 0).hasFDerivAt
  -- the differential of the rays
  have hGD : ∀ t v, G (t, v) = t • p + D v := by
    intro t v
    have h2 : HasFDerivAt (fun q : ℝ × E => φ q.2) (D.comp (ContinuousLinearMap.snd ℝ ℝ E)) 0 :=
      HasFDerivAt.comp (0 : ℝ × E) (g := φ) hφ0 hasFDerivAt_snd
    have h3 := ((hasFDerivAt_fst (𝕜 := ℝ) (p := (0 : ℝ × E))).const_add 1).smul h2
    have h4 := congrArg (fun f : (ℝ × E) →L[ℝ] V => f (t, v)) (hG.unique h3)
    simpa [add_comm] using h4
  have horth : ∀ v, ⟪p, D v⟫_ℝ = 0 := by
    intro v
    have h2 := hφ0.norm_sq
    have h3 : HasFDerivAt (fun w => ‖φ w‖ ^ 2) (0 : E →L[ℝ] ℝ) 0 := by
      simp only [h1]
      exact hasFDerivAt_const _ _
    have h4 := congrArg (fun f : E →L[ℝ] ℝ => f v) (h2.unique h3)
    simpa using h4
  have hfst : ∀ x, (G.symm x).1 = ⟪p, x⟫_ℝ := by
    intro x
    obtain ⟨⟨t, v⟩, rfl⟩ := G.surjective x
    rw [G.symm_apply_apply, hGD, inner_add_right, inner_smul_right, horth,
      real_inner_self_eq_norm_sq, hp, h1]
    norm_num
  -- the chart in which the unit ball is seen, above the plane
  set c : ℝ := 1 / (2 * ‖(G.symm : V →L[ℝ] ℝ × E)‖ + 1) with hc
  have hn : 0 ≤ ‖(G.symm : V →L[ℝ] ℝ × E)‖ := norm_nonneg _
  have hc0 : 0 < c := by positivity
  set l : V → ℝ × E := rayChart G c with hl
  have hls : ContDiff ℝ ∞ l := contDiff_rayChart G c
  have hGp : ∀ t, G.symm (t • p) = (t, 0) := fun t => by
    rw [G.symm_apply_eq, hGD, map_zero, add_zero]
  have hlp : ∀ s : ℝ, l ((1 + s) • p) = (1 - s, 0) := fun s => by
    simp only [hl, rayChart, hGp, smul_zero]
    ring_nf
  have hlinj : Injective l := injective_rayChart G hc0
  -- the tube
  set χ : ℝ → ℝ := fun s => Real.smoothTransition (3 * s - 1) with hχ
  have hχs : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hχ0 : ∀ s ≤ 1 / 3, χ s = 0 := fun s hs =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hχ1 : ∀ s ≥ 2 / 3, χ s = 1 := fun s hs =>
    Real.smoothTransition.one_of_one_le (by linarith)
  set T : ℝ × E → ℝ × E := fun q =>
    (1 - χ q.1) • l ((1 + q.1) • φ q.2) + χ q.1 • (1 - q.1, q.2) with hT
  have hTs : ContDiff ℝ ∞ T :=
    ((contDiff_const.sub (hχs.comp contDiff_fst)).smul (hls.comp
      ((contDiff_const.add contDiff_fst).smul (hφ.comp contDiff_snd)))).add
      ((hχs.comp contDiff_fst).smul ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd))
  have hT0 : ∀ s, T (s, 0) = (1 - s, 0) := fun s => by
    show (1 - χ s) • l ((1 + s) • p) + χ s • (1 - s, (0 : E)) = _
    rw [hlp, ← add_smul, sub_add_cancel, one_smul]
  have hT1 : ∀ s ≤ 1 / 3, ∀ w, T (s, w) = l ((1 + s) • φ w) := fun s hs w => by
    simp only [hT, hχ0 s hs, sub_zero, one_smul, zero_smul, add_zero]
  have hT2 : ∀ s ≥ 2 / 3, ∀ w, T (s, w) = (1 - s, w) := fun s hs w => by
    simp only [hT, hχ1 s hs, sub_self, one_smul, zero_smul, zero_add]
  -- it is a local diffeomorphism along its core
  have hld : ∀ s ∈ Icc (0 : ℝ) 1, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × E) 𝓘(ℝ, ℝ × E) ∞ T (s, 0) := by
    intro s hs
    have hT' : HasFDerivAt T (fderiv ℝ T (s, 0)) (s, 0) :=
      (hTs.differentiable (by simp) _).hasFDerivAt
    have hf : ∀ t, fderiv ℝ T (s, 0) (t, 0) = (-t, 0) := fun t => by
      have h2 : HasFDerivAt (fun s => T (s, 0)) _ s :=
        HasFDerivAt.comp (g := T) s hT' (hasFDerivAt_prodMk_left s 0)
      simp only [hT0] at h2
      have h3 := h2.unique (((hasFDerivAt_id s).const_sub 1).prodMk (hasFDerivAt_const (0 : E) s))
      simpa using congrArg (fun f : ℝ →L[ℝ] ℝ × E => f t) h3
    set μ : ℝ := (1 - χ s) * ((1 + s) * c) + χ s with hμ
    have hμ0 : 0 < μ := by
      have h2 : 0 < (1 + s) * c := mul_pos (by linarith [hs.1]) hc0
      rcases (Real.smoothTransition.nonneg (3 * s - 1)).eq_or_lt with h | h
      · simpa [hμ, hχ, ← h] using h2
      · exact add_pos_of_nonneg_of_pos
          (mul_nonneg (sub_nonneg.2 (Real.smoothTransition.le_one _)) h2.le) h
    have hs' : ∀ v, fderiv ℝ T (s, 0) (0, v) = (0, μ • v) := fun v => by
      have h2 : HasFDerivAt (fun w => T (s, w)) _ 0 :=
        HasFDerivAt.comp (g := T) (0 : E) hT' (hasFDerivAt_prodMk_right s 0)
      have hlx : HasFDerivAt l _ ((1 + s) • φ 0) :=
        (((ContinuousLinearMap.fst ℝ ℝ E).comp
          (G.symm : V →L[ℝ] ℝ × E)).hasFDerivAt.const_sub 2).prodMk
        (((ContinuousLinearMap.snd ℝ ℝ E).comp (G.symm : V →L[ℝ] ℝ × E)).hasFDerivAt.const_smul c)
      have h3 := ((hlx.comp (0 : E) (hφ0.const_smul (1 + s))).const_smul (1 - χ s)).add
        (((hasFDerivAt_const (1 - s) (0 : E)).prodMk (hasFDerivAt_id 0)).const_smul (χ s))
      have hGv : G.symm (D v) = (0, v) := by
        rw [G.symm_apply_eq, hGD, zero_smul, zero_add]
      have h4 := congrArg (fun f : E →L[ℝ] ℝ × E => f v) (h2.unique h3)
      simpa [hGv, hμ, add_smul, mul_smul] using h4
    have hb : ∀ t v, fderiv ℝ T (s, 0) (t, v) = (-t, μ • v) := fun t v => by
      have h2 := map_add (fderiv ℝ T (s, 0)) (t, 0) (0, v)
      rw [hf, hs'] at h2
      simpa using h2
    refine isLocalDiffeomorphAt_of_hasFDerivAt_bijective (.of_forall fun _ => hTs.contDiffAt) hT' ?_
    refine ⟨fun x y h => ?_, fun y => ⟨(-y.1, μ⁻¹ • y.2), ?_⟩⟩
    · rw [← Prod.mk.eta (p := x), ← Prod.mk.eta (p := y), hb, hb] at h
      obtain ⟨h2, h3⟩ := Prod.mk.inj h
      exact Prod.ext (neg_injective h2) (smul_right_injective _ hμ0.ne' h3)
    · rw [hb, neg_neg, smul_inv_smul₀ hμ0.ne']
  -- the good points around the core
  have hmem : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ ({0} : Set E), q = (q.1, 0) := fun q hq => Prod.ext rfl hq.2
  have hinj : InjOn T (Icc (0 : ℝ) 1 ×ˢ ({0} : Set E)) := fun q hq q' hq' h => by
    rw [hmem q hq, hmem q' hq', hT0, hT0] at h
    rw [hmem q hq, hmem q' hq', sub_right_injective (Prod.mk.inj h).1]
  obtain ⟨U, hU, hUi⟩ := hinj.exists_mem_nhdsSet (isCompact_Icc.prod isCompact_singleton)
    (fun _ _ => hTs.continuous.continuousAt) fun q hq => by
      rw [hmem q hq]
      exact (hld q.1 hq.1).exists_injOn
  have hO₁ : IsOpen {q | IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × E) 𝓘(ℝ, ℝ × E) ∞ T q} :=
    isOpen_iff_mem_nhds.2 fun q ⟨Φ, hx, hΦ⟩ =>
      mem_of_superset (Φ.open_source.mem_nhds hx) fun y hy => ⟨Φ, hy, hΦ⟩
  have hO₂ : IsOpen {q : ℝ × E | 2 / 3 < q.1 ∨ 0 < (T q).1} :=
    (isOpen_lt continuous_const continuous_fst).union
      (isOpen_lt continuous_const (continuous_fst.comp hTs.continuous))
  have hO₃ : IsOpen {q : ℝ × E | ‖(T q).2‖ < 1} :=
    isOpen_lt (continuous_snd.comp hTs.continuous).norm continuous_const
  have hO₄ : IsOpen {q : ℝ × E | q.1 < 1 / 3 ∨ 1 < ‖G (2 - (T q).1, c⁻¹ • (T q).2)‖} :=
    (isOpen_lt continuous_fst continuous_const).union (isOpen_lt continuous_const
      (G.continuous.comp ((continuous_const.sub (continuous_fst.comp hTs.continuous)).prodMk
        ((continuous_snd.comp hTs.continuous).const_smul _))).norm)
  obtain ⟨u, v, -, hv, hu, h0, huv⟩ := generalized_tube_lemma isCompact_Icc isCompact_singleton
    (((hO₁.inter isOpen_interior).inter hO₂).inter (hO₃.inter hO₄)) fun q hq => by
      refine ⟨⟨⟨?_, subset_interior_iff_mem_nhdsSet.2 hU hq⟩, ?_⟩, ?_, ?_⟩
      · rw [hmem q hq]
        exact hld q.1 hq.1
      · rw [hmem q hq]
        show 2 / 3 < q.1 ∨ 0 < (T (q.1, 0)).1
        rw [hT0]
        exact (lt_or_ge (2 / 3) q.1).imp_right fun h => by
          show 0 < 1 - q.1
          linarith
      · rw [hmem q hq]
        show ‖(T (q.1, 0)).2‖ < 1
        simp [hT0]
      · rw [hmem q hq]
        show q.1 < 1 / 3 ∨ 1 < ‖G (2 - (T (q.1, 0)).1, c⁻¹ • (T (q.1, 0)).2)‖
        refine (lt_or_ge q.1 (1 / 3)).imp_right fun h => ?_
        rw [hT0, smul_zero, hGD, map_zero, add_zero, norm_smul, hp, h1, mul_one, Real.norm_eq_abs]
        exact lt_of_lt_of_le (by linarith) (le_abs_self _)
  obtain ⟨b, hb, hbv⟩ := Metric.isOpen_iff.1 hv 0 (h0 rfl)
  have hgood : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ ball (0 : E) b, q ∈ u ×ˢ v := fun q hq =>
    ⟨hu hq.1, hbv hq.2⟩
  refine ⟨c, hc0, fun x hx => ?_, b, hb, T, fun q hq => (huv (hgood q hq)).1.1.1,
    hUi.mono fun q hq => interior_subset (huv (hgood q hq)).1.1.2, hT1, hT2, fun s hs w hw => ?_⟩
  · rw [mem_ball_zero_iff] at hx
    constructor
    · refine sub_pos.2 ?_
      rw [hfst]
      refine (real_inner_le_norm p x).trans_lt ?_
      rwa [hp, h1, one_mul]
    · have h2 : ‖(G.symm x).2‖ ≤ ‖(G.symm : V →L[ℝ] ℝ × E)‖ * ‖x‖ :=
        (norm_snd_le _).trans ((G.symm : V →L[ℝ] ℝ × E).le_opNorm x)
      rw [rayChart, norm_smul, Real.norm_of_nonneg hc0.le, hc, one_div,
        inv_mul_lt_iff₀ (by positivity)]
      nlinarith [norm_nonneg x]
  · obtain ⟨⟨-, h2⟩, h3, h4⟩ := huv (hgood (s, w) ⟨hs, hw⟩)
    refine ⟨fun hs1 => h2.elim (fun h => ?_) id, h3, fun hs0 x hx => ?_⟩
    · rw [hT2 s h.le w]
      exact sub_pos.2 hs1
    · rcases h4 with h | h
      · rw [hT1 s h.le w] at hx
        rw [hlinj hx, norm_smul, h1, mul_one, Real.norm_eq_abs]
        exact lt_of_lt_of_le (by linarith) (le_abs_self _)
      · rw [← hx] at h
        simpa [rayChart, inv_smul_smul₀ hc0.ne'] using h

/-- **The chart preserves orientation** when the parametrisation of the sphere reverses it. -/
theorem preservesAt_rayChart
    {φ : EuclideanSpace ℝ (Fin 3) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hφ : MDifferentiableAt (𝓡 3) (𝓡 3) φ 0)
    (ho : (Orientation.euclidean 3).PreservesAt (-sphereOrientation 3) φ 0)
    {G : (ℝ × EuclideanSpace ℝ (Fin 3)) ≃L[ℝ] EuclideanSpace ℝ (Fin 4)}
    (hG : HasFDerivAt (fun q : ℝ × EuclideanSpace ℝ (Fin 3) => (1 + q.1) •
      (φ q.2 : EuclideanSpace ℝ (Fin 4))) (G : (ℝ × EuclideanSpace ℝ (Fin 3)) →L[ℝ] _) 0)
    {c : ℝ} (hc : 0 < c) (x : EuclideanSpace ℝ (Fin 4)) :
    (Orientation.euclidean 4).PreservesAt (lineOrientation.prod (Orientation.euclidean 3))
      (rayChart G c) x := by
  have hd : ∀ (f : ℝ × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 4)) (q),
      (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) f q :
        ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 4)) = fderiv ℝ f q := fun f q => by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact mfderiv_eq_fderiv
  -- the rays reverse orientation at the core
  have h1 : (lineOrientation.prod (Orientation.euclidean 3)).PreservesAt (-Orientation.euclidean 4)
      (radial ∘ Prod.map id φ) (0, 0) := by
    refine Orientation.PreservesAt.comp (o' := lineOrientation.prod (-sphereOrientation 3)) ?_
      (Orientation.PreservesAt.prodMap (lineOrientation.preservesAt_id 0) ho mdifferentiableAt_id
        hφ)
      (contMDiff_radial.mdifferentiableAt (by simp)) (mdifferentiableAt_id.prodMap hφ)
    rw [Orientation.prod_neg]
    exact Orientation.preservesAt_neg_neg_iff.2
      (preservesAt_radial (by norm_num) (show (-1 : ℝ) < 0 by norm_num))
  have h2 : (lineOrientation.prod (Orientation.euclidean 3)).PreservesAt (-Orientation.euclidean 4)
      G (G.symm x) := by
    have e1 := (hd (radial ∘ Prod.map id φ) (0, 0)).trans hG.fderiv
    have e2 := (hd G (G.symm x)).trans G.hasFDerivAt.fderiv
    rw [Orientation.preservesAt_iff_carriesOrientation] at h1 ⊢
    rw [e1] at h1
    rw [e2]
    exact h1
  -- so does the reflected chart
  have h3 : (lineOrientation.prod (Orientation.euclidean 3)).PreservesAt
      (-(lineOrientation.prod (Orientation.euclidean 3)))
      (Prod.map (fun t : ℝ => 2 - t) fun v => c • v) (G.symm x) := by
    have h4 : (Orientation.euclidean 3).PreservesAt (Orientation.euclidean 3)
        (fun v => c • v) (G.symm x).2 := by
      have h5 : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 3) => c • v)
        (c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) (G.symm x).2 :=
        (hasFDerivAt_id _).const_smul c
      rw [Orientation.euclidean_preservesAt_iff_fderiv_det_pos, h5.fderiv,
        ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul,
        ContinuousLinearMap.coe_id, LinearMap.det_smul, LinearMap.det_id, mul_one]
      positivity
    rw [← Orientation.neg_prod]
    exact Orientation.PreservesAt.prodMap (Orientation.preservesAt_neg_ofModel_of_hasDerivAt_neg
      ((hasDerivAt_id _).const_sub 2) (by norm_num) _) h4
      ((differentiableAt_const _).sub differentiableAt_id).mdifferentiableAt
      (differentiableAt_id.const_smul c).mdifferentiableAt
  have hl : MDifferentiableAt (𝓡 4) (𝓘(ℝ, ℝ).prod (𝓡 3)) (rayChart G c) (G (G.symm x)) :=
    MDifferentiableAt.prodMk
      ((differentiableAt_const _).sub (G.symm.differentiableAt.fst)).mdifferentiableAt
      (G.symm.differentiableAt.snd.const_smul c).mdifferentiableAt
  have h5 := Orientation.PreservesAt.of_comp_right (ψ := rayChart G c) h2
    (o'' := -(lineOrientation.prod (Orientation.euclidean 3)))
    (by simpa [Function.comp_def, Prod.map_def, rayChart] using h3) hl (by
      have := G.differentiableAt.mdifferentiableAt (x := G.symm x)
      rwa [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at this)
  rw [G.apply_symm_apply] at h5
  exact Orientation.preservesAt_neg_neg_iff.1 h5

end Manifold
