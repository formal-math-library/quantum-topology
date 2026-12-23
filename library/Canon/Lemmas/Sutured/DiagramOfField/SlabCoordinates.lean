/-
The coordinates height and crossing point in a slab of a height flow without zeros.
-/
import Canon.Lemmas.Sutured.DiagramOfField.LevelTime

/-!
# Slab coordinates of a height flow

In a slab of heights without zeros a point is given by its height and by the point where its
orbit crosses a fixed level.  The point where the orbit of a point crosses a level depends
smoothly on the level and the point together, and as the level moves it runs along the field at
unit speed of the height.

## Main definitions

* `Sutured.levelPoint g Θ c q`: the point where the orbit of `q` crosses the level `c`.

## Main results

* `Sutured.IsHeightFlow.contMDiffAt_levelPoint`: smoothness in level and point.
* `Sutured.IsHeightFlow.hasMFDerivAt_levelPoint`: the velocity in the level.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

namespace Sutured

variable {M : Type*} [TopologicalSpace M]

/-- The point at which the orbit of `q` crosses the level `c`; some point of the orbit if it does
not. -/
def levelPoint (g : M → ℝ) (Θ : ℝ → M → M) (c : ℝ) (q : M) : M :=
  Θ (levelTime g Θ c q) q

variable [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

namespace IsHeightFlow

variable [T2Space M] {v : ∀ q : M, TangentSpace (𝓡∂ 3) q} {g : M → ℝ} {Θ : ℝ → M → M}
  (h : IsHeightFlow v g Θ) {c : ℝ} {q : M}

omit [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [TopologicalSpace M] in
/-- The crossing point is at the level. -/
theorem height_levelPoint (hex : ∃ t, g (Θ t q) = c) : g (levelPoint g Θ c q) = c :=
  apply_levelTime hex

include h

/-- A point is its own crossing point at its level. -/
theorem levelPoint_self (hq : v q ≠ 0) (hc : g q = c) : levelPoint g Θ c q = q := by
  rw [levelPoint, h.levelTime_eq hq (t := 0) (by rw [h.map_zero, hc]), h.map_zero]

/-- The crossing point is one along an orbit. -/
theorem levelPoint_flow (hq : v q ≠ 0) (hex : ∃ t, g (Θ t q) = c) (s : ℝ) :
    levelPoint g Θ c (Θ s q) = levelPoint g Θ c q := by
  rw [levelPoint, levelPoint, h.levelTime_flow hq hex, ← h.map_add, sub_add_cancel]

/-- The crossing point of a crossing point is the crossing point. -/
theorem levelPoint_levelPoint (hq : v q ≠ 0) (hex : ∃ t, g (Θ t q) = c) (b : ℝ) :
    levelPoint g Θ c (levelPoint g Θ b q) = levelPoint g Θ c q :=
  h.levelPoint_flow hq hex _

omit [T2Space M] in
/-- The crossing point of an interior point is interior. -/
theorem levelPoint_mem_interior (hq : q ∈ (𝓡∂ 3).interior M) :
    levelPoint g Θ c q ∈ (𝓡∂ 3).interior M :=
  (h.mem_interior_iff _ q).2 hq

/-- Near a crossing, levels and points close to it have crossings at nearby times. -/
theorem eventually_levelTime_mem₂ (hq : v q ≠ 0) (hex : ∃ t, g (Θ t q) = c) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ y : ℝ × M in 𝓝 (c, q), (∃ t, g (Θ t y.2) = y.1) ∧
      levelTime g Θ y.1 y.2 ∈ Icc (levelTime g Θ c q - ε) (levelTime g Θ c q + ε) := by
  set τ := levelTime g Θ c q
  have hτ : g (Θ τ q) = c := apply_levelTime hex
  have hc : ∀ s, Continuous fun y : ℝ × M => g (Θ s y.2) - y.1 := fun s =>
    (h.contMDiff_height.continuous.comp ((h.continuous_time s).comp continuous_snd)).sub
      continuous_fst
  have h1 : g (Θ (τ - ε) q) - c < 0 :=
    sub_neg.2 (hτ ▸ h.strictMono_height hq (by linarith))
  have h2 : 0 < g (Θ (τ + ε) q) - c := sub_pos.2 (hτ ▸ h.strictMono_height hq (by linarith))
  filter_upwards [(hc (τ - ε)).continuousAt.eventually (eventually_lt_nhds h1),
    (hc (τ + ε)).continuousAt.eventually (eventually_gt_nhds h2),
    (continuous_snd.tendsto (c, q)).eventually (h.eventually_field_ne_zero hq)] with y hy1 hy2 hy
  obtain ⟨t, ht, htc⟩ := intermediate_value_Icc (by linarith : τ - ε ≤ τ + ε)
    (h.contMDiff_height.continuous.comp (h.continuous_orbit y.2)).continuousOn
    ⟨(sub_neg.1 hy1).le, (sub_pos.1 hy2).le⟩
  exact ⟨⟨t, htc⟩, (h.levelTime_eq hy htc).symm ▸ ht⟩

/-- The crossing time is continuous in level and point. -/
theorem continuousAt_levelTime₂ (hq : v q ≠ 0) (hex : ∃ t, g (Θ t q) = c) :
    ContinuousAt (fun y : ℝ × M => levelTime g Θ y.1 y.2) (c, q) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [h.eventually_levelTime_mem₂ hq hex (half_pos hε)] with y ⟨_, hy1, hy2⟩
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (abs_le.2 ⟨by linarith, by linarith⟩) (half_lt_self hε)

variable [CompactSpace M]

/-- The crossing time is smooth in level and point in the interior. -/
theorem contMDiffAt_levelTime₂ (hqi : q ∈ (𝓡∂ 3).interior M) (hq : v q ≠ 0)
    (hex : ∃ t, g (Θ t q) = c) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) 𝓘(ℝ, ℝ) ∞
      (fun y : ℝ × M => levelTime g Θ y.1 y.2) (c, q) := by
  set e := extChartAt (𝓡∂ 3) q with he
  have hint : e q ∈ interior e.target := (𝓡∂ 3).isInteriorPoint_iff.1 hqi
  have heq : e.symm (e q) = q := extChartAt_to_inv q
  have hsymm : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡∂ 3) ∞ e.symm (e q) :=
    (contMDiffOn_extChartAt_symm q).contMDiffAt (mem_interior_iff_mem_nhds.1 hint)
  -- the point in coordinates
  set E := ℝ × EuclideanSpace ℝ (Fin 3)
  set P : E → ℝ × M := fun y => (y.1, e.symm y.2) with hP
  have hPy : P (c, e q) = (c, q) := Prod.ext rfl heq
  have hPs : ContMDiffAt 𝓘(ℝ, E) (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) ∞ P (c, e q) :=
    contDiffAt_fst.contMDiffAt.prodMk (hsymm.comp (c, e q) contDiffAt_snd.contMDiffAt)
  set T : E → ℝ := fun y => levelTime g Θ (P y).1 (P y).2 with hTdef
  have hTc : ContinuousAt T (c, e q) :=
    ContinuousAt.comp (g := fun y : ℝ × M => levelTime g Θ y.1 y.2)
      (hPy.symm ▸ h.continuousAt_levelTime₂ hq hex) hPs.continuousAt
  have hT : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ T (c, e q) := by
    refine Manifold.contMDiffAt_root (F := fun t y => g (Θ t (e.symm y.2)) - y.1) ?_
      (d := (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g (Θ (T (c, e q)) (e.symm (e q)))
        (v (Θ (T (c, e q)) (e.symm (e q))))))
      ((h.hasDerivAt_height _ _).sub_const c) ?_ hTc ?_
    · have hΘ : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓡∂ 3) ∞
          (fun p : ℝ × E => Θ p.1 (e.symm p.2.2)) (T (c, e q), (c, e q)) := by
        have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) (𝓡∂ 3) ∞ (fun p : ℝ × M => Θ p.1 p.2)
            (T (c, e q), e.symm (e q)) := h.contMDiffAt_flow (heq.symm ▸ hqi)
        exact h1.comp (T (c, e q), (c, e q)) (contMDiffAt_fst.prodMk
          (hsymm.comp (T (c, e q), (c, e q))
            ((contDiffAt_snd (𝕜 := ℝ)).contMDiffAt.comp _ contMDiffAt_snd)))
      exact ((h.contMDiff_height.contMDiffAt).comp _ hΘ).sub
        ((contDiffAt_fst (𝕜 := ℝ)).contMDiffAt.comp _ contMDiffAt_snd)
    · rw [heq]
      exact (h.mfderiv_pos _ (h.field_flow_ne_zero hq _)).ne'
    · filter_upwards [hPs.continuousAt.eventually
        (hPy.symm ▸ h.eventually_levelTime_mem₂ hq hex one_pos)] with y hy
      exact sub_eq_zero.2 (apply_levelTime hy.1)
  refine (hT.comp (I := 𝓘(ℝ, ℝ).prod (𝓡∂ 3)) (f := fun y : ℝ × M => (y.1, e y.2)) (c, q)
    ((contMDiffAt_fst.prodMk_space (contMDiffAt_extChartAt.comp (c, q) contMDiffAt_snd)))
    ).congr_of_eventuallyEq ?_
  filter_upwards [(continuous_snd.tendsto (c, q)).eventually
    (extChartAt_source_mem_nhds (I := 𝓡∂ 3) q)] with y hy
  simp only [comp_apply, hTdef, hP]
  exact congrArg (levelTime g Θ y.1) (e.left_inv hy).symm

/-- The crossing point is smooth in level and point in the interior. -/
theorem contMDiffAt_levelPoint (hqi : q ∈ (𝓡∂ 3).interior M) (hq : v q ≠ 0)
    (hex : ∃ t, g (Θ t q) = c) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) (𝓡∂ 3) ∞
      (fun y : ℝ × M => levelPoint g Θ y.1 y.2) (c, q) :=
  ContMDiffAt.comp (g := fun p : ℝ × M => Θ p.1 p.2)
    (f := fun y : ℝ × M => (levelTime g Θ y.1 y.2, y.2)) (c, q)
    (h.contMDiffAt_flow hqi) ((h.contMDiffAt_levelTime₂ hqi hq hex).prodMk contMDiffAt_snd)

/-- As the level moves the crossing point runs along the field at unit speed of the height. -/
theorem hasMFDerivAt_levelPoint (hqi : q ∈ (𝓡∂ 3).interior M) (hq : v q ≠ 0)
    (hex : ∀ᶠ b in 𝓝 c, ∃ t, g (Θ t q) = b) :
    HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun b => levelPoint g Θ b q) c
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        ((show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g (levelPoint g Θ c q)
          (v (levelPoint g Θ c q)))⁻¹ • v (levelPoint g Θ c q))) := by
  set T : ℝ → ℝ := fun b => levelTime g Θ b q
  have hT : DifferentiableAt ℝ T c :=
    ((h.contMDiffAt_levelTime₂ hqi hq hex.self_of_nhds).comp c
      (f := fun b : ℝ => (b, q))
      (contMDiffAt_id.prodMk contMDiffAt_const)).mdifferentiableAt (by simp) |>.differentiableAt
  set a : ℝ := (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g (Θ (T c) q) (v (Θ (T c) q)))
  have h1 : HasDerivAt (fun b => g (Θ (T b) q)) (a * deriv T c) c :=
    HasDerivAt.comp c (h₂ := fun t => g (Θ t q)) (h.hasDerivAt_height q (T c)) hT.hasDerivAt
  have h2 : HasDerivAt (fun b => g (Θ (T b) q)) 1 c :=
    (hasDerivAt_id c).congr_of_eventuallyEq (hex.mono fun b hb => apply_levelTime hb)
  have h3 : deriv T c = a⁻¹ := eq_inv_of_mul_eq_one_right (h1.unique h2)
  refine ((h.isMIntegralCurve q (T c)).comp c hT.hasDerivAt.hasFDerivAt.hasMFDerivAt).congr_mfderiv
    ?_
  refine ContinuousLinearMap.ext_ring ?_
  show (ContinuousLinearMap.toSpanSingleton ℝ (deriv T c) 1) • v (Θ (T c) q) =
    (1 : ℝ) • (a⁻¹ • v (Θ (T c) q))
  rw [one_smul, ContinuousLinearMap.toSpanSingleton_apply, one_smul, h3]

end IsHeightFlow

end Sutured
