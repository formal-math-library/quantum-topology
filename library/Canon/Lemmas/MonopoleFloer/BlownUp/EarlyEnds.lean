/-
Early ends of trajectories off the boundary of the blow-up.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.Rate

/-!
# Early ends off the boundary

The distance from the boundary changes along a trajectory at the rate `-Λ`.  Near a boundary stable
point `Λ` is positive, so a trajectory off the boundary cannot start there.

## Main results

* `MonopoleFloer.CriticalClass.IsRepresentedBy.rate_eq`: the rate of a class.
* `MonopoleFloer.IsTrajectory.notMem_stableClasses`: the early end.
-/

open scoped Manifold ContDiff
open Set Filter

noncomputable section

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
  {a b : CriticalClass he u q}

include hu hu0 hq

/-- The distance from the boundary and the rate are the same for all representatives of a class. -/
theorem CriticalClass.IsRepresentedBy.rate_eq {c c' : BlownUp Y} (hc : a.IsRepresentedBy he u q c)
    (hc' : a.IsRepresentedBy he u q c') :
    c'.radius = c.radius ∧ rate he u q c' = rate he u q c := by
  obtain ⟨hc, rfl⟩ := hc
  obtain ⟨hc', h⟩ := hc'
  have h1 := congrArg (Quot.lift (fun c : {c // IsCriticalPoint he u q c} =>
    (c.1.radius, rate he u q c.1)) (by
      rintro ⟨c, hc⟩ ⟨_, hc'⟩ ⟨g, hg, rfl⟩
      exact Prod.ext rfl (rate_gauge hu hu0 hq hg hc.1.1).symm)) h
  exact ⟨congrArg Prod.fst h1, congrArg Prod.snd h1⟩

/-- **Trajectories off the boundary** do not start at boundary stable classes. -/
theorem IsTrajectory.notMem_stableClasses [ConnectedSpace Y] {γ : ℝ → BlownUp Y}
    (h : IsTrajectory he u q a b γ) {t₀ : ℝ} (h0 : 0 < (γ t₀).radius) :
    a ∉ stableClasses he u q := by
  rintro ⟨c', hc', hr', hΛ'⟩
  obtain ⟨c, hc, h1⟩ := h.2.2.2.1
  obtain ⟨hr, hΛ⟩ := hc'.rate_eq hu hu0 hq hc
  rw [hr'] at hr
  rw [← hΛ] at hΛ'
  obtain ⟨T, hT⟩ := eventually_atBot.1 ((tendsto_rate hu hu0 hq (fun t => (h.2.1 t).1)
    (fun t => (h.2.1 t).2.1) hc.1.1.1 hr h1).eventually_const_lt hΛ')
  have hd : Differentiable ℝ fun t => (γ t).radius := h.1.2.differentiable (by simp)
  have h2 : AntitoneOn (fun t => (γ t).radius) (Iic T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Iic T) hd.continuous.continuousOn
      hd.differentiableOn fun t ht => ?_
    rw [interior_Iic] at ht
    have h3 : deriv (fun t => (γ t).radius) t = -(rate he u q (γ t) * (γ t).radius) :=
      congrArg (fun v : Tangent Y => v.2.1) (h.2.2.1 t)
    rw [h3, neg_nonpos]
    exact mul_nonneg (hT t (le_of_lt ht)).le (h.2.1 t).2.1
  exact (h.radius_pos hu hu0 hq h0 T).not_ge (hr ▸ ge_of_tendsto h1.2.1
    ((eventually_le_atBot T).mono fun t ht => h2 ht (mem_Iic.2 le_rfl) ht))

end MonopoleFloer
