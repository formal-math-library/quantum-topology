/-
A contact form on a closed three-manifold has a Reeb flow, whose closed trajectories are orbits.
-/
import Canon.Lemmas.Manifold.SmoothFlow
import Canon.Lemmas.Manifold3.ReebClosed

/-!
# The Reeb flow of a closed three-manifold

## Main results

* `Manifold3.Reeb.exists_isReebFlow`: on a closed manifold there is a Reeb flow.
* `Manifold3.Reeb.exists_isReebOrbit`: a trajectory that returns to its starting point is an orbit.
-/

universe u

open scoped Manifold ContDiff Topology
open Filter Set

noncomputable section

namespace Manifold3.Reeb

variable {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- **The Reeb flow exists.**  A contact form on a closed manifold has a Reeb flow. -/
theorem exists_isReebFlow (h : IsContactForm o α) : ∃ φ, IsReebFlow α φ := by
  obtain ⟨Θ, hΘ, h0, hcurve, -⟩ := Manifold.exists_contMDiff_flow
    (contMDiff_field_of_compactSpace h) (K := univ) isCompact_univ
    (fun _ _ => BoundarylessManifold.isInteriorPoint) fun x hx => (hx (mem_univ x)).elim
  refine ⟨Θ, hΘ, h0, fun x => ⟨fun t => (hcurve x t).mdifferentiableAt, fun t => ?_⟩⟩
  rw [(hcurve x t).mfderiv]
  have e : ((1 : ℝ →L[ℝ] ℝ).smulRight (field h (Θ t x))) (1 : ℝ) = field h (Θ t x) := one_smul ℝ _
  exact e.symm ▸ (existsUnique_isReebVector h (Θ t x)).choose_spec.1

/-- **Closed trajectories are orbits.**  A Reeb trajectory that returns to its starting point at the
time `τ` runs round an embedded closed orbit, whose period is at most `τ`. -/
theorem exists_isReebOrbit (h : IsContactForm o α) {γ : ℝ → M} {τ : ℝ}
    (hγ : IsReebTrajectory α γ) (hτ : 0 < τ) (hγτ : γ τ = γ 0) :
    ∃ T ∈ Ioc 0 τ, IsReebOrbit α γ T := by
  have hv : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ 0 (1 : ℝ) ≠ 0 := fun h0 => by
    have h1 := (hγ.2 0).1
    rw [h0] at h1
    exact zero_ne_one (((α (γ 0)).map_coord_zero 0 rfl).symm.trans h1)
  -- there are no short periods
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ 0
  have hd : HasFDerivWithinAt (fun t => extChartAt (𝓡 3) (γ 0) (γ t)) L univ 0 := by
    have h1 := (hγ.1 0).hasMFDerivAt.2
    rwa [ModelWithCorners.range_eq_univ] at h1
  obtain ⟨δ, hδ, h1⟩ : ∃ δ > 0, ∀ t ∈ Ioo 0 δ, γ t ≠ γ 0 := by
    have h1 := ((hd.hasFDerivAt univ_mem).hasDerivAt.eventually_ne hv
      (c := extChartAt (𝓡 3) (γ 0) (γ 0))).filter_mono
      (nhdsWithin_mono 0 fun t (ht : t ∈ Ioi 0) => ne_of_gt ht)
    obtain ⟨δ, hδ, h1⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h1
    exact ⟨δ, hδ, fun t ht h2 => h1 ht (congrArg _ h2)⟩
  set P := {t | 0 < t ∧ γ t = γ 0}
  have hP : BddBelow P := ⟨0, fun t ht => ht.1.le⟩
  have hPτ : τ ∈ P := ⟨hτ, hγτ⟩
  have h2 : γ (sInf P) = γ 0 := closure_minimal (fun t ht => ht.2)
    (isClosed_eq hγ.1.continuous continuous_const) (csInf_mem_closure ⟨τ, hPτ⟩ hP)
  have h3 : 0 < sInf P := hδ.trans_le (le_csInf ⟨τ, hPτ⟩ fun t ht =>
    not_lt.1 fun h => h1 t ⟨ht.1, h⟩ ht.2)
  have h4 {a b : ℝ} (ha : 0 ≤ a) (hb : b < sInf P) (hab : γ a = γ b) : b ≤ a :=
    not_lt.1 fun h5 => by
      have h6 := trajectory_add_eq h hγ hγ hab (-a)
      rw [add_neg_cancel, ← sub_eq_add_neg] at h6
      linarith [csInf_le hP ⟨sub_pos.2 h5, h6.symm⟩]
  refine ⟨sInf P, ⟨h3, csInf_le hP hPτ⟩, h3, hγ, fun t => ?_, fun a ha b hb hab =>
    le_antisymm (h4 hb.1 ha.2 hab.symm) (h4 ha.1 hb.2 hab)⟩
  have h5 := trajectory_add_eq h hγ hγ h2 t
  rwa [zero_add, add_comm] at h5

end Manifold3.Reeb
