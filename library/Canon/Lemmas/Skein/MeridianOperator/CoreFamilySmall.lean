/-
A core family keeps a thin tube around a link away from a closed set that misses the link.
-/
import Canon.Lemmas.Knot.TubeFamily
import Canon.Lemmas.Knot.TubeTopology
import Canon.Lemmas.Knot.TubeUnique

/-!
# Uniform smallness of a core family

A core family `Γ u` of self-maps of the open solid torus fixes the core.  Carried into a
3-manifold by a tube of a link, it moves the points of a thin solid torus around a component
inside any given neighbourhood of the link, uniformly for the parameters `u` of the unit
interval: a closed set that misses the link misses all the images `T i (Γ u (t, w))` with
`‖w‖ ≤ ρ`, for some `ρ > 0`.

## Main result

* `Knot.Tube.exists_pos_forall_apply_isCoreFamily_notMem`: the uniform radius `ρ`.
-/

open scoped Manifold ContDiff
open Set Metric

namespace Knot.Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Link (𝓡 3) M n}

/-- **Uniform smallness of a core family.**  Let `T` be a tube of a link, `Γ` a core family and
`C` a closed set that misses the link.  There is a radius `ρ > 0` such that, for every parameter
`u` of the unit interval, the image under `Γ u` of the solid torus of radius `ρ` is carried by
the `i`-th parametrization of the tube into the complement of `C`. -/
theorem exists_pos_forall_apply_isCoreFamily_notMem (T : Tube L) (i : Fin n)
    {Γ : ℝ → ℝ × ℂ → ℝ × ℂ} (hΓ : IsCoreFamily Γ) {C : Set M} (hC : IsClosed C)
    (hCK : Disjoint C L.carrier) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ (t : ℝ) (w : ℂ), ‖w‖ ≤ ρ →
      T i (Γ u (t, w)) ∉ C := by
  have hf : Continuous fun x : (ℝ × ℝ) × ℂ => T i (Γ x.1.1 (x.1.2, x.2)) :=
    (T.continuous i).comp (hΓ.contDiff.continuous.comp
      (by fun_prop : Continuous fun x : (ℝ × ℝ) × ℂ => (x.1.1, x.1.2, x.2)))
  have hsub : (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)) ×ˢ ({0} : Set ℂ) ⊆
      (fun x : (ℝ × ℝ) × ℂ => T i (Γ x.1.1 (x.1.2, x.2))) ⁻¹' Cᶜ := by
    rintro ⟨⟨u, t⟩, w⟩ ⟨-, hw⟩
    obtain rfl : w = 0 := hw
    show T i (Γ u (t, 0)) ∉ C
    rw [hΓ.core, T.core]
    exact fun h => disjoint_left.1 hCK h (mem_iUnion.2 ⟨i, t, rfl⟩)
  obtain ⟨U, W, -, hW, hU, h0W, hUW⟩ := generalized_tube_lemma
    (isCompact_Icc.prod isCompact_Icc) isCompact_singleton (hC.isOpen_compl.preimage hf) hsub
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hW 0 (h0W rfl)
  refine ⟨ε / 2, half_pos hε, fun u hu t w hw => ?_⟩
  obtain ⟨t₀, ht₀, k, rfl⟩ := exists_mem_Icc_add_int_mul t
  rw [hΓ.map_add_int, T.apply_add_int_mul]
  have hmem : ((u, t₀), w) ∈ U ×ˢ W :=
    ⟨hU ⟨hu, ht₀⟩, hball (by rw [mem_ball, dist_zero_right]; linarith)⟩
  exact hUW hmem

end Knot.Tube
