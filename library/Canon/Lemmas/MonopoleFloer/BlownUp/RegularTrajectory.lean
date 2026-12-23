/-
Trajectories of regular data are regular.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.EarlyEnds
import Canon.Lemmas.MonopoleFloer.Reducible.Hessian

/-!
# Trajectories of regular data

For regular data a trajectory is regular, and if it is boundary-obstructed it is regular in the
boundary of the blow-up.  A trajectory off the boundary is never boundary-obstructed, and a regular
trajectory in the boundary is regular in the boundary.

## Main results

* `MonopoleFloer.IsRegularWithin.boundary_of_univ`: regular trajectories in the boundary.
* `MonopoleFloer.IsAdmissiblePerturbation.isRegularWithin`: the trajectories of regular data.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
  {γ : ℝ → BlownUp Y}

include hu hu0 hq

/-- **Regular trajectories in the boundary** of the blow-up are regular in the boundary. -/
theorem IsRegularWithin.boundary_of_univ (hγ : ∀ t, IsSmoothField ((γ t).form, (γ t).spinor))
    (hr : ∀ t, (γ t).radius = 0) (h : IsRegularWithin he u q univ γ) :
    IsRegularWithin he u q boundaryVariations γ := by
  rintro w hwT hw hR
  obtain ⟨v, -, hv, hvw⟩ := h w (mem_univ _) hw hR
  refine ⟨fun t => ((v t).1, 0, (v t).2.2), fun _ => rfl,
    ⟨⟨⟨hv.1.1.1, contDiff_const⟩, hv.1.2⟩, ?_, ?_⟩, funext fun t => ?_⟩
  · obtain ⟨c, z, h1, ⟨f, hf, rfl⟩, h2⟩ := hv.2.1
    exact ⟨c, _, h1, ⟨f, hf, rfl⟩, h2.1, tendsto_const_nhds, h2.2.2⟩
  · obtain ⟨c, z, h1, ⟨f, hf, rfl⟩, h2⟩ := hv.2.2
    exact ⟨c, _, h1, ⟨f, hf, rfl⟩, h2.1, tendsto_const_nhds, h2.2.2⟩
  · have h1 : γ t = ⟨(γ t).form, 0, (γ t).spinor⟩ := BlownUp.ext rfl (hr t) rfl
    have h2 := hessian_boundary hu hu0 hq (hγ t).1 (hv.1.2 t).1.1 (hγ t).2 (hv.1.2 t).1.2
    rw [← h1] at h2
    have h3 := congrFun hvw t
    have h4 : hessian he u q (γ t) (v t) = _ := h2 (v t).2.1
    rw [linearisedFlow, h4] at h3
    rw [linearisedFlow, h2]
    refine Prod.ext (congrArg Prod.fst h3 :) (Prod.ext ?_ (congrArg (fun v => v.2.2) h3 :))
    exact (congrArg₂ (· + ·) (deriv_const t (0 : ℝ)) (mul_zero _)).trans
      ((add_zero _).trans (hwT t).symm)

/-- **The trajectories of regular data** are regular: off the boundary of the blow-up among all
variations, and in the boundary among the variations in the boundary. -/
theorem IsAdmissiblePerturbation.isRegularWithin [ConnectedSpace Y]
    (ha : IsAdmissiblePerturbation he u q) {a b : CriticalClass he u q}
    (hγ : IsTrajectory he u q a b γ) {T : Set (ℝ → Tangent Y)}
    (hT : (∀ t, 0 < (γ t).radius) ∧ T = univ ∨
      (∀ t, (γ t).radius = 0) ∧ T = boundaryVariations) : IsRegularWithin he u q T γ := by
  have h := ha.2.1 a b γ hγ
  rcases hT with ⟨hr, rfl⟩ | ⟨hr, rfl⟩
  · exact h.2 fun h1 => hγ.notMem_stableClasses hu hu0 hq (hr 0) h1.1
  · by_cases h1 : a ∈ stableClasses he u q ∧ b ∈ unstableClasses he u q
    · exact h.1 h1
    · exact (h.2 h1).boundary_of_univ hu hu0 hq (fun t => (hγ.2.1 t).1) hr

end MonopoleFloer
