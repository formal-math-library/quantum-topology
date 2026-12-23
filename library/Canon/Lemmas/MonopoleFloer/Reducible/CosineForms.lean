/-
The connections below the trajectories on the boundary, for a cosine on a circle of flat
connections.
-/
import Canon.Lemmas.MonopoleFloer.Height
import Canon.Lemmas.MonopoleFloer.Limits.StoppedForms
import Canon.Lemmas.MonopoleFloer.Reducible.HalfTurn
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.ZeroTame

/-!
# Trajectories over a circle of flat connections

Let the harmonic one-forms have dimension one, and let the perturbation be the cosine of the
coordinate on the circle of flat connections. The Chern-Simons functional without perturbation does
not increase along the trajectories on the boundary of the blow-up, and it is the same at both ends.
So the connections below such a trajectory are flat: they do not move, or they move half round the
circle.

## Main results

* `MonopoleFloer.IsTrajectory.starCurvature_eq_zero`: the connections are flat.
* `MonopoleFloer.IsTrajectory.exists_form_eq`: they move half round the circle.
-/

open scoped ContDiff Real
open Set Manifold Manifold.FrameHodge MeasureTheory FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y} {A h : Y → Fin 3 → ℝ}

/-- For a torsion class the curvatures are exact. -/
theorem HasFlatConnection.exists_frameCurl_eq (hf : HasFlatConnection he u)
    (hA : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ A) : ∃ B : Y → Fin 3 → ℝ,
      ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ B ∧
        ∀ y k, frameCurl he (fun i z => B z i) k y = starCurvature he u A y k := by
  obtain ⟨a, ha, h0⟩ := hf
  refine ⟨A - a, hA.sub ha, fun y k => ?_⟩
  rw [frameCurl_sub (u := u) hA ha, h0]
  exact sub_zero _

variable [MeasurableSpace Y] [BorelSpace Y]

/-- The gradient at a connection. -/
theorem IsCosineAt.gradient_eq (hh : IsCosineAt he q h)
    (hA : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ A) : gradient he u q (A, 0) = (starCurvature he u A +
      (4 * π * Real.sin (2 * π * torusCoordinates e ![h] A 0)) • h, 0) := by
  have h1 : fderiv ℝ (fun x : Fin 1 → ℝ => Real.cos (2 * π * x 0)) (torusCoordinates e ![h] A)
      (Pi.single 0 1) = -(2 * π * Real.sin (2 * π * torusCoordinates e ![h] A 0)) := by
    rw [((hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 1) _).const_mul (2 * π)).cos.fderiv]
    simp
    ring
  rw [gradient_eq_add, gradient_form, hh.eq_coordinatePerturbation hA]
  refine Prod.ext (funext fun y => funext fun k => ?_) (add_zero 0)
  simp [coordinatePerturbation, h1]
  ring

variable [CompactSpace Y] [T2Space Y]

/-- The connection below a critical point on the boundary is flat. -/
theorem IsCosineAt.starCurvature_eq_zero (hh : IsCosineAt he q h) (hf : HasFlatConnection he u)
    {c : BlownUp Y} (hc : IsCriticalPoint he u q c) (h0 : c.radius = 0) :
    starCurvature he u c.form = 0 := by
  have h1 := congrArg Prod.fst hc.2
  have h2 : c.blowDown = (c.form, 0) := by simp [BlownUp.blowDown, h0]
  simp only [blownGradient, h2, hh.gradient_eq hc.1.1.1] at h1
  obtain ⟨B, hB, h3⟩ := hf.exists_frameCurl_eq hc.1.1.1
  refine eq_zero_of_frameCurl_eq hB ?_ h3
  rw [eq_neg_of_add_eq_zero_left h1]
  exact neg_mem (Submodule.smul_mem _ _ hh.mem_harmonicForms)

variable [ConnectedSpace Y]
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  (hq : IsTame he u q) {a b : CriticalClass he u q} {γ : ℝ → BlownUp Y}
  (hγ : IsTrajectory he u q a b γ) (hr : ∀ t, (γ t).radius = 0)

include hu hu0 hq hγ hr

omit [ConnectedSpace Y] in
/-- The connections below a trajectory on the boundary form a flow line. -/
private theorem exists_isFlowLine : ∃ c c' : BlownUp Y, (IsCriticalPoint he u q c ∧ c.radius = 0) ∧
    (IsCriticalPoint he u q c' ∧ c'.radius = 0) ∧
      IsFlowLine he u q (c.form, 0) (c'.form, 0) fun t => ((γ t).form, 0) := by
  obtain ⟨c, ⟨hc, -⟩, h0⟩ := id hγ.2.2.2.1
  obtain ⟨c', ⟨hc', -⟩, h1⟩ := id hγ.2.2.2.2
  have hc0 : c.radius = 0 := tendsto_nhds_unique (h0.2.1.congr hr) tendsto_const_nhds
  have hc0' : c'.radius = 0 := tendsto_nhds_unique (h1.2.1.congr hr) tendsto_const_nhds
  refine ⟨c, c', ⟨hc, hc0⟩, ⟨hc', hc0'⟩, ?_⟩
  simpa [BlownUp.blowDown, hr, hc0, hc0'] using isFlowLine_blowDown hu hu0 hq hγ hc.1 hc'.1 h0 h1

/-- **The connections below a trajectory on the boundary are flat.** -/
theorem IsTrajectory.starCurvature_eq_zero (hf : HasFlatConnection he u) (hh : IsCosineAt he q h)
    (t : ℝ) : starCurvature he u (γ t).form = 0 := by
  obtain ⟨c, c', hc, hc', hz⟩ := exists_isFlowLine hu hu0 hq hγ hr
  borelize Y
  let D : SliceDatum := ⟨Y, e, he, u, hu, hu0, 0,
    FramedSlice.isTame_zero (Y := ⟨Y, e, he⟩) hu hu0, univ, fun _ _ _ _ => trivial⟩
  have hs := isSmoothField_slice hz.smooth
  have hx : IsSmoothField ((c.form, 0) : Field Y) := ⟨hc.1.1.1.1, contMDiff_const⟩
  have hx' : IsSmoothField ((c'.form, 0) : Field Y) := ⟨hc'.1.1.1.1, contMDiff_const⟩
  have hL : IsGradientOf e D.functional (gradient he u fun _ => 0) := D.isGradientOf_functional
  have hn := SeibergWitten.contMDiff_direction he u hu hu0
  have hK (t : ℝ) : Continuous (starCurvature he u (γ t).form) := by
    have h2 := (isSmoothField_gradient he hn (hs t)).1.continuous
    rwa [gradient_form] at h2
  -- the derivative of the functional without perturbation
  have hd (t : ℝ) : HasDerivAt (fun t => D.functional ((γ t).form, 0)) (-(1 / 4) *
      ∫ y, ∑ k, starCurvature he u (γ t).form y k * starCurvature he u (γ t).form y k
        ∂frameVolume e) t := by
    refine (hL.hasDerivAt_comp he (isSmoothMap_gradient hn D.isTame.smooth) hz.smooth
      t).congr_deriv ?_
    obtain ⟨B, hB, hBK⟩ := hf.exists_frameCurl_eq (hs t).1
    obtain ⟨h2, h3, -⟩ := (mem_harmonicForms he).1 hh.mem_harmonicForms
    have h4 := integral_sum_frameCurl_mul_eq_zero he hB h2 h3
    simp only [hBK] at h4
    set s := 4 * π * Real.sin (2 * π * torusCoordinates e ![h] (γ t).form 0)
    have h5 := integral_add ((integrable_pairing he (hK t) (hK t)).const_mul (-(1 / 4)))
      ((integrable_pairing he (hK t) h2.continuous).const_mul (-(1 / 4) * s))
    rw [integral_const_mul, integral_const_mul, h4, mul_zero, add_zero] at h5
    rw [hz.flow t, hh.gradient_eq (hs t).1, gradient_form]
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun y => ?_)) h5
    simp [Fin.sum_univ_three]
    ring
  -- its values at the ends
  have hends : D.functional (c'.form, 0) = D.functional (c.form, 0) := by
    have h2 (s : ℝ) := hL.hasDerivAt_line hx (h := (c'.form - c.form, 0))
      ⟨hx'.1.sub hx.1, contMDiff_const⟩ s
    have h3 (s : ℝ) : gradient he u (fun _ => 0) ((c.form, 0) + s • (c'.form - c.form, 0)) = 0 := by
      simpa [gradient_form, hh.starCurvature_eq_zero hf hc.1 hc.2,
        hh.starCurvature_eq_zero hf hc'.1 hc'.2] using
          gradient_form_add_smul he (u := u) hx.1 hx'.1 s
    have h4 := is_const_of_deriv_eq_zero (fun s => (h2 s).differentiableAt)
      (fun s => (h2 s).deriv.trans (by rw [h3]; simp [fieldInner])) 1 0
    simpa using h4
  have hF : Antitone fun t => D.functional ((γ t).form, 0) :=
    antitone_of_deriv_nonpos (fun t => (hd t).differentiableAt) fun t => by
      rw [(hd t).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (by norm_num)
        (integral_nonneg fun y => Finset.sum_nonneg fun k _ => mul_self_nonneg _)
  have h2 := hF.ge_of_tendsto (D.tendsto_functional hs hx
    ((tendsToField_iff he hs hx).1 hz.tendsto_atBot))
  have h3 := hF.le_of_tendsto (D.tendsto_functional hs hx'
    ((tendsToField_iff he hs hx').1 hz.tendsto_atTop))
  have h4 := hd t
  rw [show (fun t => D.functional ((γ t).form, 0)) = fun _ => D.functional (c.form, 0) from
    funext fun t => (h2 t).antisymm (hends ▸ h3 t)] at h4
  exact eq_zero_of_pairing_self he (hK t) (by linarith [h4.unique (hasDerivAt_const t _)])

/-- **The connections below a trajectory on the boundary** do not move, or they move half round the
circle. -/
theorem IsTrajectory.exists_form_eq (hf : HasFlatConnection he u) (hh : IsCosineAt he q h)
    (hne : ∃ t, (γ t).form ≠ (γ 0).form) :
    ∃ (A : Y → Fin 3 → ℝ) (m : ℤ) (τ ς : ℝ), ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ A ∧
      torusCoordinates e ![h] A 0 = m ∧ ς * ς = 1 ∧
      ∀ t, (γ t).form = A + (ς * halfTurn e h (t + τ)) • coordinateForm e h := by
  obtain ⟨c, c', -, -, hz⟩ := exists_isFlowLine hu hu0 hq hγ hr
  have hs := isSmoothField_slice hz.smooth
  have hhs := (contMDiff_and_signature_eq_zero hh.mem_harmonicForms).1
  have hv (t : ℝ) : timeDeriv 1 (fun t => ((γ t).form, 0)) t =
      (-((4 * π * Real.sin (2 * π * torusCoordinates e ![h] (γ t).form 0)) • h), 0) := by
    rw [hz.flow t, hh.gradient_eq (hs t).1, hγ.starCurvature_eq_zero hu hu0 hq hr hf hh, zero_add]
    simp
  -- the coordinate
  have hx (t : ℝ) : HasDerivAt (fun t => torusCoordinates e ![h] (γ t).form 0)
      (2 * π * formLengthSq e h * Real.sin (2 * π * torusCoordinates e ![h] (γ t).form 0)) t := by
    have h1 := (hasDerivAt_fieldInner_path he hz.smooth (w := fun _ => (h, 0))
      ⟨hhs.comp contMDiff_snd, contMDiff_const⟩ t).const_mul (-2)
    have h2 (A : Y → Fin 3 → ℝ) :
        -2 * fieldInner e (A, 0) (h, 0) = torusCoordinates e ![h] A 0 := by
      simp [torusCoordinates, fieldInner, integral_const_mul]
      ring
    have h3 : timeDeriv 1 (fun _ => ((h, 0) : Field Y)) t = 0 := by
      rw [timeDeriv_one]
      exact Prod.ext (funext fun y => deriv_const t _) (funext fun y => deriv_const t _)
    have h4 (s : ℝ) : fieldInner e (-(s • h), 0) (h, 0) = -(s / 4) * formLengthSq e h := by
      rw [formLengthSq, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simp [Fin.sum_univ_three]
      ring
    simp only [h2] at h1
    refine h1.congr_deriv ?_
    rw [hv, h3, h4]
    simp [fieldInner]
    ring
  -- the connections move along the circle
  have hform (t : ℝ) : (γ t).form = (γ 0).form + (torusCoordinates e ![h] (γ t).form 0 -
      torusCoordinates e ![h] (γ 0).form 0) • coordinateForm e h := by
    have h1 (y : Y) (t : ℝ) : HasDerivAt (fun t => (γ t).form y -
        torusCoordinates e ![h] (γ t).form 0 • coordinateForm e h y) 0 t := by
      have h2 := (hasDerivAt_timeDeriv hz.smooth t y).1
      rw [hv t] at h2
      refine (h2.sub ((hx t).smul_const _)).congr_deriv (funext fun k => ?_)
      have h3 := hh.formLengthSq_pos.ne'
      simp [coordinateForm]
      field_simp
      ring
    refine funext fun y => ?_
    have h2 := is_const_of_deriv_eq_zero (fun t => (h1 y t).differentiableAt)
      (fun t => (h1 y t).deriv) t 0
    rw [Pi.add_apply, Pi.smul_apply, sub_eq_iff_eq_add.1 h2]
    module
  obtain hc | ⟨m, τ, ς, hς, hm⟩ := eq_const_or_exists_halfTurn hh.formLengthSq_pos hx
  · obtain ⟨t, ht⟩ := hne
    exact absurd (by rw [hform t, hc t, sub_self, zero_smul, add_zero]) ht
  · have hF : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (coordinateForm e h) :=
      ((-2 / formLengthSq e h) • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)).contMDiff.comp hhs
    refine ⟨(γ 0).form + (m - torusCoordinates e ![h] (γ 0).form 0) • coordinateForm e h, m, τ, ς,
      (hs 0).1.add (((m - torusCoordinates e ![h] (γ 0).form 0) •
        ContinuousLinearMap.id ℝ (Fin 3 → ℝ)).contMDiff.comp hF), ?_, hς, fun t => ?_⟩
    · rw [torusCoordinates_add_smul he (fun i => by simpa using hhs.continuous)
        (hs 0).1.continuous hF.continuous, Pi.add_apply, Pi.smul_apply,
        hh.torusCoordinates_coordinateForm, smul_eq_mul, mul_one, add_sub_cancel]
    · rw [hform t, hm t]
      module

end MonopoleFloer
