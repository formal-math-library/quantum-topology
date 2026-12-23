/-
Radial stretches of a disc of the plane.
-/
import Canon.Lemmas.Manifold.RadialPush
import Mathlib.Analysis.Complex.Basic

/-!
# Stretching a small disc of the plane

For every `ε` in `(0, 1)` a family of diffeomorphisms of the plane supported in the disc of radius
`4` moves every point along its ray from the origin and carries the points of norm at least `ε`
out of the disc of radius `2`.

## Main results

* `Skein.RogerYang.exists_stretch`.
-/

open Set Filter Function Manifold
open scoped ContDiff Topology

noncomputable section

namespace Skein.RogerYang

/-- A radial stretch. -/
theorem exists_stretch {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ Θ : ℝ → ℂ → ℂ, IsSupportedFamily (Metric.ball 0 4) Θ ∧
      (∀ t z, ∃ c : ℝ, 0 < c ∧ Θ t z = (c : ℂ) * z) ∧ ∀ z, ε ≤ ‖z‖ → 2 < ‖Θ 1 z‖ := by
  obtain ⟨μ, hμs, hμd, hμ0, hμ2, hμa⟩ := exists_pushProfile (x₀ := ε / 8) (x₁ := ε / 4)
    (a := 3 / 4) (x₂ := 7 / 8) (by linarith) (by linarith) (by norm_num) (by norm_num)
    (by linarith)
  let μt : ℝ → ℝ → ℝ := fun t x => x + Real.smoothTransition t * (μ x - x)
  have hμts : ContDiff ℝ ∞ (uncurry μt) :=
    contDiff_snd.add ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
      ((hμs.comp contDiff_snd).sub contDiff_snd))
  have h0 : ∀ t, ∀ x ≤ ε / 8, μt t x = x := fun t x hx => by simp [μt, hμ0 x hx]
  have h2 : ∀ t x, 7 / 8 ≤ x → μt t x = x := fun t x hx => by simp [μt, hμ2 x hx]
  have hd : ∀ t x, HasDerivAt (μt t) (1 + Real.smoothTransition t * (deriv μ x - 1)) x :=
    fun t x => (hasDerivAt_id x).add
      ((((hμs.differentiable (by simp)) x).hasDerivAt.sub (hasDerivAt_id x)).const_mul _)
  have hpos : ∀ t x, 0 < 1 + Real.smoothTransition t * (deriv μ x - 1) := fun t x => by
    nlinarith [hμd x, mul_nonneg (Real.smoothTransition.nonneg t) (hμd x).le,
      Real.smoothTransition.le_one t]
  have hmono : ∀ t, StrictMono (μt t) := fun t => strictMono_of_hasDerivAt_pos (hd t) (hpos t)
  have hbij : ∀ t, Bijective (μt t) := fun t => by
    refine ⟨(hmono t).injective,
      (continuous_iff_continuousAt.2 fun x => (hd t x).continuousAt).surjective ?_ ?_⟩
    · exact tendsto_id.congr' ((eventually_ge_atTop _).mono fun x hx => (h2 t x hx).symm)
    · exact tendsto_id.congr' ((eventually_le_atBot _).mono fun x hx => (h0 t x hx).symm)
  obtain ⟨G, hG⟩ := PlaneIsotopy.exists_isotopy_of_bijective hμts hbij fun t x =>
    ⟨_, (hd t x).hasFDerivAt_equiv (hpos t x).ne'⟩
  let νt : ℝ → ℝ → ℝ := fun t x => (G.symm (t, x)).2
  have hνμ : ∀ t x, νt t (μt t x) = x := fun t x => by
    simp only [νt, ← hG t x, Diffeomorph.symm_apply_apply]
  have hμν : ∀ t x, μt t (νt t x) = x := fun t x => by
    obtain ⟨z, rfl⟩ := (hbij t).2 x
    rw [hνμ]
  have hνs : ContDiff ℝ ∞ (uncurry νt) := by
    obtain ⟨g', hg', hgs⟩ : ∃ g', (G.symm : ℝ × ℝ → ℝ × ℝ) = g' ∧
        ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞ g' :=
      ⟨_, rfl, G.symm.contMDiff⟩
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiff_iff_contDiff, ← hg'] at hgs
    exact contDiff_snd.comp hgs
  have h0' : ∀ t, ∀ x ≤ ε / 8, νt t x = x := fun t x hx => by
    simpa [h0 t x hx] using hνμ t x
  have hp : ∀ t x, 0 < x → 0 < μt t x := fun t x hx => by
    simpa [h0 t 0 (by linarith)] using hmono t hx
  have hp' : ∀ t x, 0 < x → 0 < νt t x := fun t x hx => by
    by_contra hle
    have := (hmono t).monotone (not_lt.1 hle)
    rw [hμν, h0 t 0 (by linarith)] at this
    linarith
  let p : ℂ → ℝ := fun z => ‖z‖ / 4
  have hp0 : ∀ z, 0 ≤ p z := fun z => by positivity
  have hpeq : ∀ z, p z = 0 → z = 0 := fun z hz => by simpa [p] using hz
  have hps : ∀ s : ℝ, 0 ≤ s → ∀ z, p (s • z) = s * p z := fun s hs z => by
    simp only [p, norm_smul, Real.norm_of_nonneg hs]; ring
  have hpd : ∀ z, z ≠ 0 → ContDiffAt ℝ ∞ p z := fun z hz => (contDiffAt_norm ℝ hz).div_const 4
  have hpc : Continuous p := continuous_norm.div_const 4
  have hval : ∀ t z, p (radialAlong p (μt t) z) = μt t (p z) := fun t z =>
    apply_radialAlong hp0 hpeq hps (h0 t 0 (by linarith)) (hp t) z
  refine ⟨fun t => radialAlong p (μt t),
    ⟨contDiff_radialAlong hpd hpc (by simp [p]) hpeq hμts (by linarith) h0, fun z => ?_,
      ⟨fun t => radialAlong p (νt t),
        contDiff_radialAlong hpd hpc (by simp [p]) hpeq hνs (by linarith) h0', fun t z => ⟨?_, ?_⟩⟩,
      Metric.closedBall 0 (7 / 2), isCompact_closedBall _ _,
      Metric.closedBall_subset_ball (by norm_num), fun t z hz => ?_⟩, fun t z => ?_, fun z hz => ?_⟩
  · simp [radialAlong, μt, Real.smoothTransition.zero]
  · exact radialAlong_radialAlong hp0 hpeq hps (h0 t 0 (by linarith)) (hp t) (hνμ t) z
  · exact radialAlong_radialAlong hp0 hpeq hps (h0' t 0 (by linarith)) (hp' t) (hμν t) z
  · have : μt t (p z) = p z := h2 t _ (by
      simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hz
      simp only [p]; linarith)
    simp [radialAlong, this]
  · rcases eq_or_ne z 0 with rfl | hz
    · exact ⟨1, one_pos, by simp [radialAlong]⟩
    · refine ⟨1 + (μt t (p z) - p z) / p z, ?_, Complex.real_smul⟩
      have hpz : 0 < p z := lt_of_le_of_ne (hp0 z) fun h => hz (hpeq z h.symm)
      field_simp
      linarith [hp t _ hpz]
  · have h : 3 / 4 ≤ p (radialAlong p (μt 1) z) := by
      rw [hval]
      simp only [μt, Real.smoothTransition.one, one_mul, add_sub_cancel]
      exact hμa _ (by simp only [p]; linarith)
    simp only [p] at h
    linarith

end Skein.RogerYang
