/-
A cusp in the coordinates of the model.
-/
import Canon.Lemmas.Diagram.RegularArc
import Canon.Lemmas.Reidemeister.Smooth.CuspCap
import Canon.Lemmas.Reidemeister.Smooth.CuspModel

/-!
# A cusp in the coordinates of the model

Near a nondegenerate cusp of a smooth family of plane curves `c u` the fingers on one side of
the time of the cusp have a kink and those on the other side have none.  This file puts the two
sides together: a family of capped fingers which are regular at all times near the time of the
cusp and start as the fingers without kink, and affine coordinates of the plane in which a
finger with a kink and its capped finger are the data of a kink in the sense of
`Diagram.IsKinkData`.

## Main results

* `Reidemeister.Smooth.exists_cusp_data`: a cusp in the coordinates of the model.
-/

open scoped Topology ContDiff
open Set Filter
open Diagram (planeDet IsKinkData IsRegularArc)

namespace Reidemeister.Smooth

/-- **A cusp in the coordinates of the model.**  Let `c u` be a jointly smooth
family of plane curves such that the velocity of `c e` vanishes at `t₀`, with
`S = planeDet w v₂ ≠ 0` and `B = planeDet v₂ v₃ ≠ 0` (`v₂` the acceleration, `v₃` the third
derivative of `c e` at `t₀`, `w` the time derivative of the velocity).  Then there are
arbitrarily small windows `|s - t₀| < ρ` such that for every `ε > 0` there are `ρ' < ρ` and
`δ > 0` for which: all arcs of the window at the times within `δ` of `e` stay within `1` of the
cusp, and for all times `u₀`, `u₁` within `δ` of `e`, with
`S * B * (u₀ - e) < 0 < S * B * (u₁ - e)`, there are

* a jointly smooth family `W u` of capped arcs, equal to `c u` near the ends of the window
  (`ρ' ≤ |s - t₀|`), with inner parts within `ε` of the cusp, regular at all times between `u₀`
  and `u₁`, and equal to `c u₀` at the time `u₀`;
* affine coordinates `x ↦ L (x - q)` of the plane, preserving the orientation, in which the box
  `-7 < x < 30`, `|y| < 34` lies within `ε` of the cusp, and in which the arc `c u₁` and the
  capped arc `W u₁`, which have the same first coordinate, are the data of a kink in the sense of
  `Diagram.IsKinkData`, with the sign `τ` opposite to the sign of `B`;

and the inner part of the arc `c u₁` lies within `ε` of the cusp. -/
theorem exists_cusp_data {c : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)}
    (hc : ContDiff ℝ ∞ (Function.uncurry c)) {e t₀ : ℝ} (h0 : deriv (c e) t₀ = 0)
    (hnd : planeDet (deriv (fun u => deriv (c u) t₀) e) (iteratedDeriv 2 (c e) t₀) ≠ 0)
    (hcusp : planeDet (iteratedDeriv 2 (c e) t₀) (iteratedDeriv 3 (c e) t₀) ≠ 0) :
    ∀ ρ₀ > 0, ∃ ρ, 0 < ρ ∧ ρ ≤ ρ₀ ∧ ∀ ε > 0, ∃ ρ' δ : ℝ, 0 < ρ' ∧ ρ' < ρ ∧ 0 < δ ∧
      (∀ u s, |u - e| < δ → |s - t₀| < ρ → dist (c u s) (c e t₀) ≤ 1) ∧
      ∀ u₀ u₁ : ℝ, |u₀ - e| < δ → |u₁ - e| < δ →
        planeDet (deriv (fun u => deriv (c u) t₀) e) (iteratedDeriv 2 (c e) t₀) *
          planeDet (iteratedDeriv 2 (c e) t₀) (iteratedDeriv 3 (c e) t₀) * (u₀ - e) < 0 →
        0 < planeDet (deriv (fun u => deriv (c u) t₀) e) (iteratedDeriv 2 (c e) t₀) *
          planeDet (iteratedDeriv 2 (c e) t₀) (iteratedDeriv 3 (c e) t₀) * (u₁ - e) →
        ∃ (W : ℝ → ℝ → EuclideanSpace ℝ (Fin 2))
          (L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
          (q : EuclideanSpace ℝ (Fin 2)) (σ a b : ℝ) (τ : ℤ),
          ContDiffOn ℝ ∞ (Function.uncurry W) (Set.univ ×ˢ Metric.ball t₀ ρ) ∧
          (∀ u ∈ Set.uIcc u₀ u₁, ∀ s, ρ' ≤ |s - t₀| → |s - t₀| < ρ → W u s = c u s) ∧
          (∀ u ∈ Set.uIcc u₀ u₁, ∀ s, |s - t₀| ≤ ρ' → dist (W u s) (c e t₀) ≤ ε) ∧
          (∀ u ∈ Set.uIcc u₀ u₁, IsRegularArc (W u) (Metric.ball t₀ ρ)) ∧
          (∀ s, |s - t₀| < ρ → W u₀ s = c u₀ s) ∧
          0 < planeDet (L (EuclideanSpace.single 0 1)) (L (EuclideanSpace.single 1 1)) ∧
          (∀ z : EuclideanSpace ℝ (Fin 2), -7 < z 0 → z 0 < 30 → |z 1| < 34 →
            dist (q + L.symm z) (c e t₀) ≤ ε) ∧
          (∀ s, |s - t₀| ≤ ρ' → dist (c u₁ s) (c e t₀) ≤ ε) ∧
          (τ = 1 ∨ τ = -1) ∧
          (τ : ℝ) * planeDet (iteratedDeriv 2 (c e) t₀) (iteratedDeriv 3 (c e) t₀) < 0 ∧
          (∀ s, |s - t₀| < ρ → (L (W u₁ s - q)) 0 = (L (c u₁ s - q)) 0) ∧
          IsKinkData (fun s => (L (c u₁ s - q)) 0) (fun s => (L (c u₁ s - q)) 1)
            (fun s => (L (W u₁ s - q)) 1) (t₀ - ρ) (t₀ + ρ) (t₀ - ρ') (t₀ + ρ') σ a b τ := by
  intro ρ₀ hρ₀
  obtain ⟨ρ₁, hρ₁, hcap⟩ := exists_cusp_cap hc h0 hnd hcusp
  have hcc : ContDiff ℝ ∞ fun p : ℝ × ℝ => c p.1 p.2 := hc
  -- a window in which the curves stay within `1` of the cusp
  have hev : ∀ᶠ p in 𝓝 ((e, t₀) : ℝ × ℝ), dist (c p.1 p.2) (c e t₀) < 1 := by
    have h1 : ContinuousAt (fun p : ℝ × ℝ => dist (c p.1 p.2) (c e t₀)) (e, t₀) :=
      (hcc.continuous.dist continuous_const).continuousAt
    refine h1.eventually (gt_mem_nhds ?_)
    simp
  obtain ⟨r₀, hr₀, hbox₀⟩ := exists_forall_abs_lt_of_eventually hev
  obtain ⟨ρ, hρ, hρle, hmodel⟩ := exists_cusp_model hc h0 hnd hcusp (min (min ρ₀ ρ₁) r₀)
    (lt_min (lt_min hρ₀ hρ₁) hr₀)
  have hρρ₀ : ρ ≤ ρ₀ := hρle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hρρ₁ : ρ ≤ ρ₁ := hρle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hρr₀ : ρ ≤ r₀ := hρle.trans (min_le_right _ _)
  refine ⟨ρ, hρ, hρρ₀, fun ε hε => ?_⟩
  obtain ⟨ρ', δc, hρ', hρ'ρ, hδc, hcε, hW⟩ := hcap ρ hρ hρρ₁ ε hε
  obtain ⟨δm, hδm, hM⟩ := hmodel ε hε ρ' hρ' hρ'ρ
  refine ⟨ρ', min (min δc δm) r₀, hρ', hρ'ρ, lt_min (lt_min hδc hδm) hr₀, fun u s hu hs =>
    (hbox₀ u s (hu.trans_le (min_le_right _ _)) (hs.trans_le hρr₀)).le,
    fun u₀ u₁ hu₀ hu₁ hside₀ hside₁ => ?_⟩
  have hu₀c : |u₀ - e| < δc := hu₀.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hu₁c : |u₁ - e| < δc := hu₁.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hu₁m : |u₁ - e| < δm := hu₁.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  obtain ⟨W, hWs, hWout, hWin, hWpos, hWstart, hWξ⟩ := hW u₀ u₁ hu₀c hu₁c hside₀ hside₁
  obtain ⟨L, q, σ, a, b, τ, lam, hLdet, hLbox, hτ, hτB, -, hL0, hdata⟩ := hM u₁ hu₁m hside₁
  have hmem : ∀ s, s ∈ Ioo (t₀ - ρ) (t₀ + ρ) → |s - t₀| < ρ := fun s hs => by
    rw [abs_lt]
    constructor <;> linarith [hs.1, hs.2]
  have hWu : ∀ u, ContDiff ℝ ∞ (W u) := fun u =>
    hWs.comp (contDiff_const.prodMk contDiff_id)
  refine ⟨W, L, q, σ, a, b, τ, hWs.contDiffOn, fun u _ s hs _ => hWout u s hs, hWin,
    fun u hu => ?_, fun s _ => hWstart s, hLdet, hLbox, fun s hs => hcε u₁ s hu₁c hs, hτ, hτB,
    fun s _ => ?_, hdata (W u₁) (hWu u₁).contDiffOn fun s hs =>
      hWpos u₁ right_mem_uIcc s (hmem s hs)⟩
  · -- the capped arcs are graphs over the coordinate `planeDet v₂ ·`
    have hp : ∀ s ∈ Metric.ball t₀ ρ,
        0 < (planeDet (iteratedDeriv 2 (c e) t₀) (iteratedDeriv 3 (c e) t₀) •
          planeDetL (iteratedDeriv 2 (c e) t₀)) (deriv (W u) s) := by
      intro s hs
      rw [Metric.mem_ball, Real.dist_eq] at hs
      simpa using hWpos u hu s hs
    have h1 := Diagram.isRegularArc_segment_of_pos Metric.isOpen_ball (convex_ball t₀ ρ)
      ((hWu u).differentiable (by simp)).differentiableOn
      ((hWu u).differentiable (by simp)).differentiableOn hp hp
      (t := 0) ⟨le_refl 0, zero_le_one⟩
    exact h1.congr Metric.isOpen_ball fun s _ => by simp
  · rw [hL0, hL0, inner_sub_right, inner_sub_right, hWξ]

end Reidemeister.Smooth
