/-
The height along a knot shifted by any small function.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.Move
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.GeneralPosition.Basic
import Canon.Lemmas.Manifold.LevelBicollar.Fields
import Canon.Lemmas.Manifold.SmoothFlow

/-!
# Shifting the height along a knot

Near an embedded circle on which the height is regular a flow raises the height at unit speed, and
small smooth changes of an embedded circle keep it embedded. So for a smooth function of period
one an isotopy of the manifold adds any small multiple of it to the height along the knot.

## Main results

* `Manifold3.SeifertIsotopy.Thin.eventually_isEmbeddedCircle`
* `Manifold3.SeifertIsotopy.Thin.exists_height_shift`
-/

open Set Function Filter Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy.Thin

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- An embedded circle stays one in a smooth family, for small times. -/
theorem eventually_isEmbeddedCircle [IsManifold (𝓡 3) ∞ M] [T2Space M] {G : ℝ × ℝ → M}
    (hG : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ G) (hper : ∀ s r, G (s, r + 1) = G (s, r))
    (hinj : ∀ r r', G (0, r) = G (0, r') → ∃ k : ℤ, r' = r + k)
    (himm : ∀ r, curveVelocity (fun x => G (0, x)) r ≠ 0) :
    ∀ᶠ s in 𝓝 (0 : ℝ), (∀ r, curveVelocity (fun x => G (s, x)) r ≠ 0) ∧
      ∀ r r', G (s, r) = G (s, r') → ∃ k : ℤ, r' = r + k := by
  have hslice : ∀ s, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun x => G (s, x) := fun s =>
    hG.comp (contDiff_const.prodMk contDiff_id).contMDiff
  have hloc : ∀ r₀ : ℝ, ∃ A ∈ 𝓝 (0 : ℝ), ∃ d > 0, ∀ s ∈ A,
      (∀ r ∈ Metric.ball r₀ d, curveVelocity (fun x => G (s, x)) r ≠ 0) ∧
        InjOn (fun x => G (s, x)) (Metric.ball r₀ d) := by
    intro r₀
    set φ := extChartAt (𝓡 3) (G (0, r₀))
    set O : Set (ℝ × ℝ) := G ⁻¹' (extChartAt (𝓡 3) (G (0, r₀))).source
    have hO : IsOpen O := (isOpen_extChartAt_source _).preimage hG.continuous
    have hr₀ : ((0 : ℝ), r₀) ∈ O := mem_extChartAt_source (I := 𝓡 3) (G (0, r₀))
    have hΦ : ContDiffOn ℝ ∞ (φ ∘ G) O := contMDiffOn_iff_contDiffOn.1
      (contMDiffOn_extChartAt.comp hG.contMDiffOn fun q hq => by
        rw [mem_preimage, extChartAt_source] at hq
        exact hq)
    -- the velocity in the chart
    have hchain : ∀ q : ℝ × ℝ, q ∈ O →
        HasDerivAt (fun x => φ (G (q.1, x))) (fderiv ℝ (φ ∘ G) q (0, 1)) q.2 := fun q hq => by
      have h := ((hΦ.differentiableOn (by simp)).differentiableAt (hO.mem_nhds hq)).hasFDerivAt
      exact h.comp_hasDerivAt q.2 ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2))
    have hv₀ : fderiv ℝ (φ ∘ G) (0, r₀) (0, 1) ≠ 0 := by
      refine ne_of_eq_of_ne ?_ (himm r₀)
      rw [← (hchain (0, r₀) hr₀).deriv, curveVelocity,
        ((hslice 0).mdifferentiableAt (by simp)).mfderiv]
      simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
        PartialEquiv.refl_coe, Function.comp_id, id_eq, modelWithCornersSelf_coe, range_id,
        fderivWithin_univ]
      exact fderiv_apply_one_eq_deriv.symm
    obtain ⟨j, hj⟩ : ∃ j, fderiv ℝ (φ ∘ G) (0, r₀) (0, 1) j ≠ 0 := by
      by_contra hcon
      exact hv₀ (PiLp.ext fun j => not_not.1 fun hne => hcon ⟨j, hne⟩)
    set c := fderiv ℝ (φ ∘ G) (0, r₀) (0, 1) j
    have hcont : ContinuousAt (fun q => fderiv ℝ (φ ∘ G) q (0, 1) j * c) (0, r₀) := by
      have h1 : ContinuousAt (fderiv ℝ (φ ∘ G)) (0, r₀) :=
        (hΦ.continuousOn_fderiv_of_isOpen hO (by simp)).continuousAt (hO.mem_nhds hr₀)
      exact (((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.continuousAt).comp
        (h1.clm_apply continuousAt_const)).mul continuousAt_const
    obtain ⟨A, hA, N, hN, hAN⟩ := mem_nhds_prod_iff.1
      (inter_mem (hO.mem_nhds hr₀) (hcont.eventually (lt_mem_nhds (mul_self_pos.2 hj))))
    obtain ⟨d, hd, hdN⟩ := Metric.mem_nhds_iff.1 hN
    refine ⟨A, hA, d, hd, fun s hs => ?_⟩
    have hmem : ∀ r ∈ Metric.ball r₀ d, ((s, r) : ℝ × ℝ) ∈ O ∧
        0 < fderiv ℝ (φ ∘ G) (s, r) (0, 1) j * c := fun r hr => hAN (mk_mem_prod hs (hdN hr))
    have hcoord : ∀ r ∈ Metric.ball r₀ d,
        HasDerivAt (fun x => φ (G (s, x)) j) (fderiv ℝ (φ ∘ G) (s, r) (0, 1) j) r := fun r hr =>
      (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt r (hchain (s, r) (hmem r hr).1)
    refine ⟨fun r hr h0 => ?_, ?_⟩
    · have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (φ ∘ fun x => G (s, x)) r
          ((mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) φ (G (s, r))).comp
            (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun x => G (s, x)) r)) :=
        ((contMDiffAt_extChartAt' (by
          simpa [O, extChartAt_source] using (hmem r hr).1)).mdifferentiableAt
          (by simp : (∞ : WithTop ℕ∞) ≠ 0)).hasMFDerivAt.comp r
          ((hslice s).mdifferentiableAt (by simp)).hasMFDerivAt
      have hz : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun x => G (s, x)) r = 0 :=
        ContinuousLinearMap.ext_ring (h0.trans rfl)
      rw [hz, ContinuousLinearMap.comp_zero] at h1
      have h1' : HasFDerivAt (fun x => φ (G (s, x))) (0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) r :=
        hasMFDerivAt_iff_hasFDerivAt.1 h1
      have h2 : fderiv ℝ (φ ∘ G) (s, r) (0, 1) = 0 :=
        (hchain (s, r) (hmem r hr).1).unique (by
          simpa using h1'.hasDerivAt)
      have h3 := (hmem r hr).2
      rw [h2] at h3
      simp at h3
    · intro x hx y hy he
      have hinj' : InjOn (fun x => φ (G (s, x)) j) (Metric.ball r₀ d) := by
        have hc : ContinuousOn (fun x => φ (G (s, x)) j) (Metric.ball r₀ d) := fun r hr =>
          (hcoord r hr).continuousAt.continuousWithinAt
        have hpos : ∀ r ∈ Metric.ball r₀ d, 0 < deriv (fun x => φ (G (s, x)) j) r * c := fun r hr =>
          by rw [(hcoord r hr).deriv]; exact (hmem r hr).2
        rcases lt_or_gt_of_ne hj with hneg | hp
        · exact (strictAntiOn_of_deriv_neg (convex_ball _ _) hc fun r hr =>
            neg_of_mul_pos_left (hpos r (interior_subset hr)) hneg.le).injOn
        · exact (strictMonoOn_of_deriv_pos (convex_ball _ _) hc fun r hr =>
            pos_of_mul_pos_left (hpos r (interior_subset hr)) hp.le).injOn
      exact hinj' hx hy (congrArg (fun p => φ p j) he)
  have hperk : ∀ (s r : ℝ) (k : ℤ), G (s, r + k) = G (s, r) := fun s r k => by
    simpa using (show Periodic (fun x => G (s, x)) 1 from hper s).int_mul k r
  have himm' : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ r ∈ Icc (0 : ℝ) 1, curveVelocity (fun x => G (s, x)) r ≠ 0 := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun r₀ _ => ?_
    obtain ⟨A, hA, d, hd, h⟩ := hloc r₀
    filter_upwards [prod_mem_nhds hA (Metric.ball_mem_nhds r₀ hd)] with q hq
    exact (h q.1 hq.1).1 q.2 hq.2
  have hinj' : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      G (s, p.1) = G (s, p.2) → ∃ k : ℤ, p.2 = p.1 + k := by
    refine (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually
      fun p _ => ?_
    by_cases he : G (0, p.1) = G (0, p.2)
    · obtain ⟨k, hk⟩ := hinj _ _ he
      obtain ⟨A, hA, d, hd, h⟩ := hloc p.1
      filter_upwards [prod_mem_nhds hA (prod_mem_nhds (Metric.ball_mem_nhds p.1 hd)
        (Metric.ball_mem_nhds p.2 hd))] with q hq hqe
      refine ⟨k, ?_⟩
      have h2 : q.2.2 - k ∈ Metric.ball p.1 d := by
        have := Metric.mem_ball.1 hq.2.2
        rw [Real.dist_eq, hk] at this
        rw [Metric.mem_ball, Real.dist_eq]
        rwa [show q.2.2 - (k : ℝ) - p.1 = q.2.2 - (p.1 + k) by ring]
      have h3 := (h q.1 hq.1).2 hq.2.1 h2 (show G (q.1, q.2.1) = G (q.1, q.2.2 - k) by
        rw [hqe, ← hperk q.1 (q.2.2 - k) k, sub_add_cancel])
      linarith
    · have hc : ContinuousAt (fun q : ℝ × ℝ × ℝ => (G (q.1, q.2.1), G (q.1, q.2.2))) (0, p) :=
        ((hG.continuous.comp (continuous_fst.prodMk continuous_snd.fst)).prodMk
          (hG.continuous.comp (continuous_fst.prodMk continuous_snd.snd))).continuousAt
      filter_upwards [hc.eventually (isClosed_diagonal.isOpen_compl.mem_nhds he)] with q hq hqe
      exact absurd hqe hq
  filter_upwards [himm', hinj'] with s hs₁ hs₂
  refine ⟨fun r h0 => hs₁ _ ⟨Int.fract_nonneg r, (Int.fract_lt_one r).le⟩ ?_, fun r r' he => ?_⟩
  · have hfun : (fun x => G (s, x)) = (fun x => G (s, x)) ∘ fun x => x + (⌊r⌋ : ℝ) :=
      funext fun x => (hperk s x ⌊r⌋).symm
    have h1 := curveVelocity_comp (Φ := fun x => G (s, x)) (k := fun x => x + (⌊r⌋ : ℝ))
      ((hslice s).mdifferentiableAt (by simp)) ((hasDerivAt_id (Int.fract r)).add_const (⌊r⌋ : ℝ))
    rw [hfun]
    refine h1.trans ?_
    rw [Int.fract_add_floor]
    exact h0
  · obtain ⟨k, hk⟩ := hs₂ (Int.fract r, Int.fract r')
      ⟨⟨Int.fract_nonneg r, (Int.fract_lt_one r).le⟩,
      Int.fract_nonneg r', (Int.fract_lt_one r').le⟩ (by
        show G (s, Int.fract r) = G (s, Int.fract r')
        rw [← hperk s (Int.fract r) ⌊r⌋, Int.fract_add_floor, he,
          ← hperk s (Int.fract r') ⌊r'⌋, Int.fract_add_floor])
    refine ⟨k + ⌊r'⌋ - ⌊r⌋, ?_⟩
    simp only [Int.fract] at hk
    push_cast
    linarith

variable [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {h : M → ℝ} {γ : ℝ → M}

/-- **The height along a regular knot is shifted by an isotopy.** -/
theorem exists_height_shift (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ) (hper : Periodic γ 1)
    (hγi : ∀ s r, γ s = γ r → ∃ k : ℤ, r = s + k) (hγ' : ∀ s, curveVelocity γ s ≠ 0)
    (hreg : ∀ s, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (γ s) ≠ 0) {q : ℝ → ℝ} (hq : ContDiff ℝ ∞ q)
    (hqp : Periodic q 1) :
    ∀ᶠ σ in 𝓝[>] (0 : ℝ), ∃ f : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M,
      Homeomorph.IsotopicThrough ⊤ f.toHomeomorph 1 ∧
      (∀ r, h (f (γ r)) = h (γ r) + σ * q r) ∧
      ∀ r, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (f (γ r)) ≠ 0 := by
  set R := {x | mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0}
  have hR : IsOpen R := Manifold.isOpen_setOf_mfderiv_ne_zero hh
  have hKγ : IsCompact (range γ) := hper.compact_of_continuous one_ne_zero hγ.continuous
  obtain ⟨K, hK, hγK, hKR⟩ := exists_compact_between hKγ hR (range_subset_iff.2 hreg)
  obtain ⟨Y, hY, hY1⟩ := Manifold.exists_field_mfderiv_eq_one hh hK.isClosed fun x hx => hKR hx
  obtain ⟨Θ, hΘ, hΘ0, hint, -, -, -, -⟩ := Manifold.exists_contMDiff_flow hY isCompact_univ
    (fun x _ => BoundarylessManifold.isInteriorPoint) fun x hx => absurd (mem_univ x) hx
  -- the flow raises the height at unit speed near the knot
  have hnear : ∀ᶠ τ in 𝓝 (0 : ℝ), ∀ x ∈ range γ, Θ τ x ∈ interior K :=
    hKγ.eventually_forall_of_forall_eventually fun x hx =>
      (hΘ.continuous.continuousAt (x := ((0 : ℝ), x))).eventually
        (isOpen_interior.mem_nhds (by simpa only [hΘ0] using hγK hx))
  obtain ⟨δ, hδ, hδK⟩ := Metric.eventually_nhds_iff.1 hnear
  have hspeed : ∀ τ ∈ Metric.ball (0 : ℝ) δ, ∀ r,
      h (Θ τ (γ r)) = h (γ r) + τ ∧ mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (Θ τ (γ r)) ≠ 0 := by
    intro τ hτ r
    have hin : ∀ v ∈ Metric.ball (0 : ℝ) δ, Θ v (γ r) ∈ K := fun v hv =>
      interior_subset (hδK (Metric.mem_ball.1 hv) _ (mem_range_self r))
    have hd : ∀ v ∈ Metric.ball (0 : ℝ) δ, HasDerivAt (fun v => h (Θ v (γ r)) - v) 0 v :=
      fun v hv => by
        have h1 := Manifold.hasDerivAt_comp_of_hasMFDerivAt (hh.mdifferentiableAt (by simp))
          (hint (γ r) v)
        exact (h1.sub (hasDerivAt_id v)).congr_deriv
          ((congrArg (fun t : ℝ => t - 1) (hY1 _ (hin v hv))).trans (sub_self 1))
    have h1 := Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℝ) δ).isPreconnected
      (fun v hv => (hd v hv).differentiableAt.differentiableWithinAt)
      (fun v hv => (hd v hv).deriv) hτ (Metric.mem_ball_self hδ)
    simp only [hΘ0, sub_zero] at h1
    exact ⟨by linarith, hKR (hin τ hτ)⟩
  -- the pushed circles
  set G : ℝ × ℝ → M := fun p => Θ (p.1 * q p.2) (γ p.2)
  have hG : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ G :=
    hΘ.comp ((contDiff_fst.mul (hq.comp contDiff_snd)).contMDiff.prodMk
      (hγ.comp contDiff_snd.contMDiff))
  have hG0 : (fun x => G (0, x)) = γ := funext fun x => by simp [G, hΘ0]
  have hGp : ∀ s r, G (s, r + 1) = G (s, r) := fun s r => by simp only [G, hqp r, hper r]
  have hemb := eventually_isEmbeddedCircle hG hGp
    (fun r r' he => hγi r r' (by simpa [G, hΘ0] using he)) (fun r => by rw [hG0]; exact hγ' r)
  have hsmall : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ r, s * q r ∈ Metric.ball (0 : ℝ) δ := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1)
      hq.continuous.continuousOn
    have h0 : ∀ᶠ s in 𝓝 (0 : ℝ), |s| * (|C| + 1) < δ :=
      (continuous_abs.mul continuous_const).continuousAt.eventually_lt continuousAt_const
        (by simpa using hδ)
    filter_upwards [h0] with s hs r
    have hr := hC (Int.fract r) ⟨Int.fract_nonneg r, (Int.fract_lt_one r).le⟩
    rw [apply_fract_of_periodic hqp, Real.norm_eq_abs] at hr
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul_of_nonneg_left (hr.trans ((le_abs_self C).trans (le_add_of_nonneg_right
      zero_le_one))) (abs_nonneg s)).trans_lt hs
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 (hemb.and hsmall)
  filter_upwards [Ioo_mem_nhdsGT hη] with σ hσ
  have hgood : ∀ t : ℝ, dist (σ * Real.smoothTransition t) 0 < η := fun t => by
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hσ.1.le
      (Real.smoothTransition.nonneg t))]
    exact (mul_le_of_le_one_right hσ.1.le (Real.smoothTransition.le_one t)).trans_lt hσ.2
  set R' : ℝ → ℝ → M := fun t r => G (σ * Real.smoothTransition t, r)
  set F : Unit → ℝ → Circle → M := fun _ t x => R' t (Complex.arg (x : ℂ) / (2 * Real.pi))
  have hFR : ∀ t θ, F () t (Circle.exp θ) = R' t (θ / (2 * Real.pi)) := fun t θ => by
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp θ))
    simp only [F, R', hk, add_div, mul_div_assoc, div_self Real.two_pi_pos.ne', mul_one]
    simpa using (show Periodic (fun x => G (σ * Real.smoothTransition t, x)) 1 from
      hGp _).int_mul k (θ / (2 * Real.pi))
  have hsheet : FloerAnalysis.BP.sheet (F ()) = fun p => R' p.1 (p.2 / (2 * Real.pi)) :=
    funext fun p => hFR p.1 p.2
  have hFs : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (FloerAnalysis.BP.sheet (F ())) := by
    rw [hsheet]
    exact hG.comp ((contDiff_const.mul (Real.smoothTransition.contDiff.comp contDiff_fst)).prodMk
      (contDiff_snd.div_const _)).contMDiff
  have hne : ∀ (i : Unit) t θ, mfderiv 𝓘(ℝ, ℝ) (𝓡 3)
      (fun θ' => FloerAnalysis.BP.sheet (F i) (t, θ')) θ (1 : ℝ) ≠ 0 := by
    intro i t θ
    show curveVelocity (fun θ' => FloerAnalysis.BP.sheet (F ()) (t, θ')) θ ≠ 0
    rw [hsheet]
    have h1 := curveVelocity_comp (Φ := R' t) (k := fun r => r / (2 * Real.pi)) (u := θ)
      ((hG.comp (contDiff_const.prodMk contDiff_id).contMDiff).mdifferentiableAt (by simp))
      ((hasDerivAt_id θ).div_const (2 * Real.pi))
    refine ne_of_eq_of_ne (h1.trans ((congrArg _ (show (1 : ℝ) / (2 * Real.pi) =
      (1 / (2 * Real.pi)) • (1 : ℝ) by simp)).trans (map_smul _ _ _))) ?_
    exact smul_ne_zero (by positivity) ((hball (hgood t)).1.1 _)
  have hFi : ∀ (t : ℝ) (i j : Unit) (x y : Circle), F i t x = F j t y → i = j ∧ x = y := by
    intro t i j x y he
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective x
    obtain ⟨θ', rfl⟩ := Circle.exp_surjective y
    simp only [hFR] at he
    obtain ⟨k, hk⟩ := (hball (hgood t)).1.2 _ _ he
    refine ⟨rfl, Circle.exp_eq_exp.2 ⟨-k, ?_⟩⟩
    have h2 := congrArg (· * (2 * Real.pi)) hk
    simp only [add_mul, div_mul_cancel₀ _ Real.two_pi_pos.ne'] at h2
    push_cast
    linarith
  obtain ⟨D, hD, -, hD0, -, hDF⟩ := FloerAnalysis.BP.exists_diffeotopy_of_movingCircles
    (F := F) (A := (∅ : Set M)) (L := univ) isClosed_empty isCompact_univ (subset_univ _)
    (fun _ => hFs) hne hFi fun _ _ _ => notMem_empty _
  have hfin : ∀ r, D 1 (γ r) = Θ (σ * q r) (γ r) := fun r => by
    have h1 := hDF () 1 (Circle.exp (r * (2 * Real.pi)))
    simpa [hFR, R', G, hΘ0, Real.smoothTransition.one_of_one_le le_rfl,
      Real.smoothTransition.zero_of_nonpos le_rfl, mul_div_assoc] using h1
  refine ⟨D 1, Homeomorph.IsotopicThrough.symm (Homeomorph.isotopicThrough_iff.2
    ⟨⟨fun p => D p.1 p.2, hD.continuous.comp ((continuous_subtype_val.comp
      continuous_fst).prodMk continuous_snd)⟩, fun x => hD0 x, fun x => rfl,
      fun t => ⟨(D t).toHomeomorph, trivial, fun x => rfl⟩⟩), fun r => ?_, fun r => ?_⟩
  all_goals
    have hs := (hball (hgood 1)).2 r
    rw [Real.smoothTransition.one_of_one_le le_rfl, mul_one] at hs
    rw [hfin r]
  · exact (hspeed _ hs r).1
  · exact (hspeed _ hs r).2

end Manifold3.SeifertIsotopy.Thin
