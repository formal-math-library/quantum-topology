/-
Generic sections of the basepoint bundle are those transverse to zero on each moduli space and on its
boundary.
-/
import Canon.Lemmas.MonopoleFloer.Reducible.Ends

/-!
# Transverse sections on moduli spaces with boundary

A moduli space of trajectories of monopole Floer theory is a manifold with boundary only if it leads
from a boundary unstable to a boundary stable class, and its boundary consists of the reducible
trajectories.  In all other cases a reducible trajectory has no neighbours off the boundary of the
blow-up.  So the genericity of a section, which asks for transversality among the reducible
trajectories, is transversality on the moduli spaces and on their boundaries.

## Main results

* `Supplements.Monopole.isTransverseAt_univ_iff`: transversality at a reducible trajectory out of a
  boundary stable or into a boundary unstable class.
* `Supplements.Monopole.isGenericSection_iff_boundary`: **generic sections** are those transverse to
  zero on each moduli space and on its boundary.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory MonopoleFloer

noncomputable section

namespace Supplements.Monopole

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
  {a b : CriticalClass he u q} {γ : ℝ → BlownUp Y} (hγ : IsTrajectory he u q a b γ)

include hu hu0 hq hγ

/-- **Solutions are tangent to the boundary** along a trajectory out of a boundary stable or into a
boundary unstable class. -/
theorem mem_boundaryVariations (h : a ∈ stableClasses he u q ∨ b ∈ unstableClasses he u q)
    {v : ℝ → Tangent Y} (hv : IsDecaying he u γ v) (hv0 : linearisedFlow he u q γ v = 0) :
    v ∈ boundaryVariations := by
  have hs := isSplitAlong_of_isTame hu hu0 hq hγ.1
    (radius_eq_zero_of_isTrajectory hu hu0 hq h hγ)
  obtain ⟨-, -, h1, h2⟩ := isDecaying_iff.1 hv
  have h3 := ((hs.linearisedFlow_eq_zero_iff hv.1).1 hv0).2
  rcases h with ha | hb
  · obtain ⟨L, hL, hl⟩ := (exists_tendsto_rate hu hu0 hq hγ.2.1 hγ.2.2.2.1).1 ha
    exact radial_eq_zero_of_tendsto_atBot hs.contDiff_rate.continuous hl hL h3 h1
  · obtain ⟨L, hL, hl⟩ := (exists_tendsto_rate hu hu0 hq hγ.2.1 hγ.2.2.2.2).2 hb
    exact radial_eq_zero_of_tendsto_atTop hs.contDiff_rate.continuous hl hL h3 h2

/-- **Transversality in the moduli space and among the reducible trajectories** is the same out of a
boundary stable and into a boundary unstable class. -/
theorem isTransverseAt_univ_iff (h : a ∈ stableClasses he u q ∨ b ∈ unstableClasses he u q)
    {σ : BlownUp Y → ℂ} :
    IsTransverseAt he u q σ univ γ ↔ IsTransverseAt he u q σ boundaryVariations γ :=
  forall_congr' fun _ => exists_congr fun _ => and_congr_left fun hv =>
    iff_of_true (mem_univ _) (mem_boundaryVariations hu hu0 hq hγ h hv.1 hv.2.1)

omit hγ in
/-- **Generic sections** are those transverse to zero on each moduli space and on its boundary.  Only
the moduli spaces from a boundary unstable to a boundary stable class have a boundary, the reducible
trajectories. -/
theorem isGenericSection_iff_boundary
    (hn : ∀ c, IsCriticalPoint he u q c → IsNondegenerate he u q c) {p : Y} {σ : BlownUp Y → ℂ} :
    IsGenericSection he u q p σ ↔ IsBasepointSection e (SeibergWitten.direction he u) p σ ∧
      ∀ (a b : CriticalClass he u q) (γ : ℝ → BlownUp Y), IsTrajectory he u q a b γ →
        σ (γ 0) = 0 → IsTransverseAt he u q σ univ γ ∧
          (a ∈ unstableClasses he u q → b ∈ stableClasses he u q → (∀ t, (γ t).radius = 0) →
            IsTransverseAt he u q σ boundaryVariations γ) := by
  refine and_congr_right fun _ => forall₄_congr fun a b γ hγ => forall_congr' fun _ =>
    and_congr_right fun h => ⟨fun h _ _ => h, fun h' hr => ?_⟩
  -- the ends are reducible
  have hk {a : CriticalClass he u q} {l : Filter ℝ} [l.NeBot]
      (ha : ∃ c, a.IsRepresentedBy he u q c ∧ TendsToPoint e l γ c) :
      a ∈ stableClasses he u q ∨ a ∈ unstableClasses he u q := by
    obtain ⟨c, hc, -, hl, -⟩ := ha
    have h0 : c.radius = 0 := tendsto_nhds_unique hl (by simp [hr])
    exact ((hn c hc.choose).rate_ne_zero hu hu0 hq h0).lt_or_gt.symm.imp
      (fun h => ⟨c, hc, h0, h⟩) fun h => ⟨c, hc, h0, h⟩
  rcases hk hγ.2.2.2.1 with ha | ha
  · exact (isTransverseAt_univ_iff hu hu0 hq hγ (.inl ha)).1 h
  rcases hk hγ.2.2.2.2 with hb | hb
  · exact h' ha hb hr
  · exact (isTransverseAt_univ_iff hu hu0 hq hγ (.inr hb)).1 h

end Supplements.Monopole
