/-
Solutions of the linearised flow at negative times along a regular trajectory.
-/
import Canon.Lemmas.MonopoleFloer.Moduli.Regular
import Canon.Lemmas.MonopoleFloer.Reversal.Trajectory
import Canon.Lemmas.MonopoleFloer.StableManifold.HalfLines
import Canon.Lemmas.MonopoleFloer.StableManifold.Velocities

/-!
# The tangent vectors of the unstable manifold

Along a regular trajectory, the values at time zero of the solutions of the linearised equation at
negative times which decay modulo gauge are tangent to the unstable manifold.

## Main results

* `MonopoleFloer.mem_unstableTangentSpace`
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter FurtherProofs.MonopoleKnot
open InstantonFloer.Closed (OrientedFrame)

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) {q : Field Y → Field Y}

include hu hu0

/-- **Tangent vectors of the unstable manifold.**  Along a regular trajectory, the values at time
zero of the solutions of the linearised equation at negative times which decay modulo gauge are
tangent to the unstable manifold. -/
theorem mem_unstableTangentSpace {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} (hq : IsTame he u q)
    (hc : ∀ c, IsCriticalPoint he u q c → IsNondegenerate he u q c) {a b : CriticalClass he u q}
    {γ : ℝ → BlownUp Y} (hγ : IsTrajectory he u q a b γ) (hr : IsRegularAt he u q a b γ)
    {v : ℝ → Tangent Y} (hv : IsTangentAlong e γ v) (hv0 : ∀ t ≤ 0, linearisedFlow he u q γ v t = 0)
    (hvl : ∃ c z, TendsToPoint e atBot γ c ∧ IsOrbitTangent he u c z ∧
      TendsToTangent e atBot v z) : v 0 ∈ unstableTangentSpace he u q a (γ 0) := by
  obtain ⟨o, e, rfl⟩ := FurtherProofs.PropertyP.exists_orientedFrame he
  by_cases h0 : 0 < (γ 0).radius
  · have hab : ¬(a ∈ stableClasses he u q ∧ b ∈ unstableClasses he u q) := fun h =>
      h0.ne' (radius_eq_zero_of_isTrajectory hu hu0 hq (.inl h.1) hγ 0)
    exact mem_unstableTangentSpace_of_isRegularWithin hu hu0 hq hc hγ (.inl ⟨rfl, rfl⟩) (hr.2 hab)
      (mem_univ v) hv hv0 hvl (.inr (.inl h0))
  have h1 (t : ℝ) : (γ t).radius = 0 :=
    ((hγ.2.1 t).2.1.eq_of_not_lt fun h => h0 (hγ.radius_pos hu hu0 hq h 0)).symm
  have h2 := isSplitAlong_of_isTame hu hu0 hq hγ.1 h1
  have h3 (t : ℝ) (ht : t ≤ 0) := (h2.linearisedFlow_eq hv.2 t).symm.trans (hv0 t ht)
  have h4 (t : ℝ) : (linearisedFlow he u q γ (boundaryPart v) t).2.1 = 0 := by
    simp [linearisedFlow, tangentTimeDeriv, boundaryPart, hessian, blownGradient, BlownUp.move, h1]
  -- solutions tangent to the boundary
  have key (h5 : (v 0).2.1 = 0) (hb : IsRegularWithin he u q boundaryVariations γ) :
      v 0 ∈ unstableTangentSpace he u q a (γ 0) := by
    obtain ⟨c, z, hz, ⟨f, hf, rfl⟩, hl⟩ := hvl
    have h6 := mem_unstableTangentSpace_of_isRegularWithin hu hu0 hq hc hγ (.inr ⟨rfl, h1, rfl⟩) hb
      (v := boundaryPart v) (fun _ => rfl) ⟨⟨hv.1.1, contDiff_const⟩, hv.2⟩ (fun t ht => ?_)
      ⟨c, _, hz, ⟨f, hf, rfl⟩, hl.1, tendsto_const_nhds, hl.2.2⟩ (.inl rfl)
    · rwa [show v 0 = boundaryPart v 0 from Prod.ext rfl (Prod.ext h5 rfl)]
    · exact Prod.ext (by simpa using congrArg (fun v : Tangent Y => v.1) (h3 t ht))
        (Prod.ext (h4 t) (by simpa using congrArg (fun v : Tangent Y => v.2.2) (h3 t ht)))
  by_cases hab : a ∈ stableClasses he u q ∧ b ∈ unstableClasses he u q
  · refine key ?_ (hr.1 hab)
    obtain ⟨c, z, -, ⟨f, hf, rfl⟩, hl⟩ := hvl
    refine radial_eq_zero_of_tendsto (r := fun t => (v t).2.1) h2.contDiff_rate.continuous
      (fun t ht => ?_) hl.2.1 (.inl ⟨rfl, rfl, (exists_tendsto_rate hu hu0 hq hγ.2.1
        hγ.2.2.2.1).1 hab.1⟩) (mem_Iic.2 le_rfl)
    refine (hv.1.2.differentiable (by simp) t).hasDerivAt.congr_deriv ?_
    have h5 := congrArg (fun v : Tangent Y => v.2.1) (h3 t ht)
    simp only [Prod.snd_add, Prod.fst_add, h4, zero_add] at h5
    rw [neg_mul]
    exact eq_neg_of_add_eq_zero_left h5
  · have hu1 := hr.2 hab
    rcases lt_trichotomy (v 0).2.1 0 with h5 | h5 | h5
    · obtain ⟨c, z, hz, ho, hl⟩ := hvl
      have h6 := mem_unstableTangentSpace_of_isRegularWithin hu hu0 hq hc hγ (.inl ⟨rfl, rfl⟩) hu1
        (v := -v) (mem_univ _) hv.neg (fun t ht => ?_) ⟨c, _, hz, ho.neg he u,
          tendsSmoothly_neg_map.2 hl.1, hl.2.1.neg, tendsSmoothly_neg_map.2 hl.2.2⟩
        (.inr (.inr ⟨h1, neg_pos.2 h5⟩))
      · exact neg_mem_iff.1 h6
      · have h7 := linearisedFlow_smul (he := he) (u := u) (q := q) γ (χ := fun _ => -1)
          contDiff_const hv.1 t
        rw [hv0 t ht, deriv_const, zero_smul, smul_zero, add_zero] at h7
        simp only [neg_one_smul] at h7
        exact h7
    · exact key h5 (h2.isRegularWithin_boundaryVariations hu1)
    · exact mem_unstableTangentSpace_of_isRegularWithin hu hu0 hq hc hγ (.inl ⟨rfl, rfl⟩) hu1
        (mem_univ v) hv hv0 hvl (.inr (.inr ⟨h1, h5⟩))

end MonopoleFloer
