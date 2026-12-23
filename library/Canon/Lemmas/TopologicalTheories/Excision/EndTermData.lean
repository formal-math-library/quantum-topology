import Canon.TopologicalTheories.Excision.CylindricalEnd
import Mathlib.Topology.Order.NhdsSet

/-!
# The data of the perturbation on an end

The data of a perturbation on an end are a smooth cut-off function on the line that vanishes near
the negative half line and is `1` from `1` on, a smooth bump function with support in `[0, 1]`, and
a perturbation.

## Main results

* `FarTopology.Excision.exists_endTerm_iff`: the data that occur.
* `FarTopology.Excision.EndTerm.term_eq`: the term at the compact part and far out.
-/

open scoped ContDiff Manifold Topology
open Set InstantonWeb

namespace FarTopology.Excision

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {S w : Set M}
  {A₃ : BifoldAtlas 3 (𝓡 3) M S} {φ ψ : ℝ → ℝ} {π : Perturbation A₃ univ w}

/-- **The data of the perturbation on an end** are a smooth cut-off function that vanishes near the
negative half line and is `1` from `1` on, a smooth function supported in `[0, 1]`, and a
perturbation. -/
theorem exists_endTerm_iff :
    (∃ η : EndTerm A₃ w, η.cutoff = φ ∧ η.bump = ψ ∧ η.auxiliary = π) ↔
      ContDiff ℝ ∞ φ ∧ φ =ᶠ[𝓝ˢ (Iic 0)] 0 ∧ EqOn φ 1 (Ici 1) ∧
        ContDiff ℝ ∞ ψ ∧ tsupport ψ ⊆ Icc 0 1 := by
  constructor
  · rintro ⟨η, rfl, rfl, rfl⟩
    obtain ⟨δ, hδ, h⟩ := η.cutoff_near
    refine ⟨η.contDiff.1, ?_, fun s hs => (η.far s hs).1, η.contDiff.2,
      closure_minimal (fun s hs => ?_) isClosed_Icc⟩
    · exact Filter.mem_of_superset ((isOpen_Iio.mem_nhdsSet).2 fun s hs => lt_of_le_of_lt hs hδ)
        fun s hs => h s (le_of_lt hs)
    · by_contra hn
      rw [mem_Icc, not_and_or, not_le, not_le] at hn
      exact hs (hn.elim (fun h => η.bump_near s h.le) fun h => (η.far s h.le).2)
  · rintro ⟨hφ, h0, h1, hψ, hs⟩
    have hψ0 : ∀ s ∉ Icc (0 : ℝ) 1, ψ s = 0 := fun s h =>
      image_eq_zero_of_notMem_tsupport fun h' => h (hs h')
    have hl : EqOn ψ 0 (Iic 0) := by
      rw [← closure_Iio]
      exact EqOn.closure (fun s hs => hψ0 s fun h => h.1.not_gt hs) hψ.continuous continuous_const
    have hr : EqOn ψ 0 (Ici 1) := by
      rw [← closure_Ioi]
      exact EqOn.closure (fun s hs => hψ0 s fun h => h.2.not_gt hs) hψ.continuous continuous_const
    rw [nhdsSet_Iic, Filter.EventuallyEq, Filter.eventually_sup] at h0
    obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 h0.1
    refine ⟨⟨φ, ψ, π, ⟨hφ, hψ⟩, ⟨δ / 2, half_pos hδ, fun s hs => ?_⟩, fun s hs => hl hs,
      fun s hs => ⟨h1 hs, hr hs⟩⟩, rfl, rfl, rfl⟩
    rcases lt_or_ge s 0 with h' | h'
    · exact Filter.eventually_principal.1 h0.2 s h'
    · refine h ?_
      rw [Real.dist_0_eq_abs, abs_of_nonneg h']
      linarith

/-- At the compact part the equation is not perturbed, and far out it has the given perturbation. -/
theorem EndTerm.term_eq (η : EndTerm A₃ w) (g₃ : BifoldMetric A₃)
    {P : BifoldBundle A₃} (L : SpinLift P (univ \ (S ∪ w))) (B : FrameOneForm A₃) :
    η.term g₃ π L 0 B = 0 ∧ ∀ s, 1 ≤ s → η.term g₃ π L s B = π.gradient g₃ L B := by
  obtain ⟨δ, hδ, h⟩ := η.cutoff_near
  refine ⟨?_, fun s hs => ?_⟩
  · ext i z μ
    simp [EndTerm.term, h 0 hδ.le, η.bump_near 0 le_rfl]
  · ext i z μ
    simp [EndTerm.term, η.far s hs]

end FarTopology.Excision
