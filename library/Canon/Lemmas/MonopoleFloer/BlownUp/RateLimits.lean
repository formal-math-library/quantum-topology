/-
The rate at limits of points of the blow-up.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.Rate
import Canon.Lemmas.MonopoleFloer.Push.Basic

/-!
# The rate is continuous

The rate `Λ` is continuous on the blow-up, along paths and along sequences.

## Main results

* `MonopoleFloer.tendsto_rate_of_isConfiguration`: the rate along paths.
* `MonopoleFloer.TendsToPair.tendsto_rate`: the rate along sequences.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.MonopoleKnot
open SeibergWitten (contMDiff_direction)

noncomputable section

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)

include hu hu0 hq

/-- The rate is continuous off the boundary of the blow-up. -/
private theorem tendsto_rate_of_pos {l : Filter ℝ} [l.IsCountablyGenerated] {γ : ℝ → BlownUp Y}
    {c : BlownUp Y} (hγ : ∀ t, IsSmoothField ((γ t).form, (γ t).spinor))
    (hc : IsSmoothField (c.form, c.spinor)) (hr : 0 < c.radius) (h : TendsToPoint e l γ c) :
    Tendsto (fun t => rate he u q (γ t)) l (𝓝 (rate he u q c)) := by
  have hG := isSmoothMap_gradient (he := he) (contMDiff_direction he u hu hu0) hq.smooth
  have hb {c : BlownUp Y} (hc : IsSmoothField (c.form, c.spinor)) : IsSmoothField c.blowDown :=
    ⟨hc.1, ((c.radius • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff (n := ∞)).comp hc.2⟩
  have h1 {c : BlownUp Y} (hc : IsSmoothField (c.form, c.spinor)) (hr : c.radius ≠ 0) :
      rate he u q c = c.radius⁻¹ * ∫ y, ⟪c.spinor y, (gradient he u q c.blowDown).2 y⟫
        ∂frameVolume e := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun y => ?_)
    have h2 := congrArg (fun x : Field Y => x.2 y)
      (pushTangent_blownGradient_of_isTame hu hu0 hq hc)
    simp only [pushTangent, blownGradient, Pi.add_apply, Pi.smul_apply] at h2
    beta_reduce
    rw [← h2, ← real_inner_smul_right]
    congr 1
    rw [eq_inv_smul_iff₀ hr]
    module
  have h2 : TendsToField e l (fun t => (γ t).blowDown) c.blowDown :=
    ⟨h.1, tendsSmoothly_smul he (fun t => (hγ t).2) hc.2 h.2.1 h.2.2⟩
  have h3 := (tendsToField_iff he (fun t => hb (hγ t)) (hb hc)).1 h2
  have h4 : TendsToField e l (fun t => gradient he u q (γ t).blowDown)
      (gradient he u q c.blowDown) := by
    refine (tendsToField_iff he (fun t => isSmoothField_apply hG (hb (hγ t)))
      (isSmoothField_apply hG (hb hc))).2 fun k => ?_
    obtain ⟨ε, hε, C, -, hC⟩ := exists_fieldNorm_gradient_near hu hu0 hq (k := k + 2) (by omega)
      (hb hc)
    refine squeeze_zero' (.of_forall fun t => Real.sqrt_nonneg _) ?_
      (by simpa using (h3 (k + 2 + 1)).const_mul C)
    filter_upwards [(h3 (k + 2)).eventually_le_const hε] with t ht
    exact (fieldNorm_mono (k.le_add_right 2) _).trans (hC _ (hb (hγ t)) ht)
  rw [h1 hc hr.ne']
  refine ((h.2.1.inv₀ hr.ne').mul (tendsto_integral_inner he (fun t => (hγ t).2.continuous)
    (fun t => (isSmoothField_apply hG (hb (hγ t))).2.continuous) hc.2.continuous
      (isSmoothField_apply hG (hb hc)).2.continuous h.2.2 h4.2)).congr' ?_
  filter_upwards [h.2.1.eventually_ne hr.ne'] with t ht using (h1 (hγ t) ht).symm

/-- **The rate is continuous** on the blow-up. -/
theorem tendsto_rate_of_isConfiguration {l : Filter ℝ} [l.IsCountablyGenerated]
    {γ : ℝ → BlownUp Y} {c : BlownUp Y} (hγ : ∀ t, IsConfiguration e (γ t))
    (hc : IsConfiguration e c) (h : TendsToPoint e l γ c) :
    Tendsto (fun t => rate he u q (γ t)) l (𝓝 (rate he u q c)) := by
  rcases hc.2.1.eq_or_lt with h0 | h0
  · exact tendsto_rate hu hu0 hq (fun t => (hγ t).1) (fun t => (hγ t).2.1) hc.1 h0.symm h
  · exact tendsto_rate_of_pos hu hu0 hq (fun t => (hγ t).1) hc.1 h0 h

/-- The rate is continuous, also for sequences. -/
theorem TendsToPair.tendsto_rate {c : ℕ → BlownUp Y} {c₀ : BlownUp Y} (h : TendsToPair e c c₀)
    (hc : ∀ᶠ n in atTop, IsConfiguration e (c n)) (hc₀ : IsConfiguration e c₀) :
    Tendsto (fun n => rate he u q (c n)) atTop (𝓝 (rate he u q c₀)) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hc
  have h0 {f : BlownUp Y → ℝ} {b : ℝ} : Tendsto (fun t : ℝ => f (c (max N ⌊t⌋₊)))
      (map (Nat.cast : ℕ → ℝ) atTop) (𝓝 b) ↔ Tendsto (fun n => f (c n)) atTop (𝓝 b) := by
    refine tendsto_map'_iff.trans (tendsto_congr' ?_)
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [Function.comp_apply, Nat.floor_natCast, max_eq_right hn]
  have h1 (t : ℝ) := hN _ (le_max_left N ⌊t⌋₊)
  have h2 := (tendsToField_iff (l := map (Nat.cast : ℕ → ℝ) atTop) he (fun t => (h1 t).1)
    hc₀.1).2 fun k => (h0 (f := fun c => fieldNorm e k ((c.form, c.spinor) -
      (c₀.form, c₀.spinor)))).2 (h.tendsto_fieldNorm k)
  exact h0.1 (tendsto_rate_of_isConfiguration hu hu0 hq h1 hc₀ ⟨h2.1, h0.2 h.tendsto_radius, h2.2⟩)

end MonopoleFloer
