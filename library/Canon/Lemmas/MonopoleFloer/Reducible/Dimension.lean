/-
The dimensions of the moduli spaces at reducible trajectories.
-/
import Canon.Lemmas.MonopoleFloer.Reducible.Hessian
import Canon.Lemmas.MonopoleFloer.Reducible.Rate
import Canon.Lemmas.MonopoleFloer.Reducible.Split

/-!
# The dimensions at reducible trajectories

Along a reducible trajectory the linearised flow splits into its part tangent to the boundary of the
blow-up and an equation for the normal component.  The latter has a decaying solution exactly if the
trajectory leads from a boundary unstable to a boundary stable class.  So in this case the
trajectory lies on the boundary of a moduli space of one dimension more, and in all other cases the
moduli space is reducible near the trajectory.

## Main results

* `MonopoleFloer.isSplitAlong_of_isTame`: this holds for tame perturbations.
* `MonopoleFloer.hasDimension_add_one_iff`: the dimensions from an unstable to a stable class.
* `MonopoleFloer.hasDimension_iff_hasReducibleDimension`: the dimensions in all other cases.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory Filter FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y} {γ : ℝ → BlownUp Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)

include hu hu0 hq

/-- The rate is smooth along smooth paths. -/
theorem contDiff_rate_path (hγ : IsSmoothTangentPath (coordinates γ)) :
    ContDiff ℝ ∞ fun t => rate he u q (γ t) := by
  have h1 : IsSmoothFamily fun t => ((0, (γ t).spinor) : Field Y) := ⟨contMDiff_const, hγ.1.2⟩
  have h2 : IsSmoothFamily fun t => ((0, spinorGradient he u q (γ t)) : Field Y) :=
    ⟨contMDiff_const, contMDiff_spinorGradient_family hu hu0 hq hγ.1 hγ.2⟩
  simpa [fieldInner, rate] using contDiff_fieldInner he h1 h2

/-- **The vector field of a tame perturbation splits** along smooth paths on the boundary. -/
theorem isSplitAlong_of_isTame (hγ : IsSmoothTangentPath (coordinates γ))
    (h0 : ∀ t, (γ t).radius = 0) : IsSplitAlong he u q γ where
  radius_eq_zero := h0
  contDiff_rate := contDiff_rate_path hu hu0 hq hγ
  hessian_eq t v hv := by
    have h1 : γ t = ⟨(γ t).form, 0, (γ t).spinor⟩ := BlownUp.ext rfl (h0 t) rfl
    have h2 := isSmoothField_slice hγ.1 t
    have h3 (s : ℝ) : hessian he u q ⟨(γ t).form, 0, (γ t).spinor⟩ (v.1, s, v.2.2) = _ :=
      hessian_boundary hu hu0 hq h2.1 hv.1.1 h2.2 hv.1.2 s
    rw [h1]
    refine (h3 v.2.1).trans (Eq.trans ?_ (congrArg (· + _) (h3 0).symm))
    simp [coordinates]

variable {a b : CriticalClass he u q} (hγ : IsTrajectory he u q a b γ)
  (h0 : ∀ t, (γ t).radius = 0) {n : ℕ}

include hγ h0

/-- **At a reducible trajectory out of a stable or into an unstable class** the moduli space and its
reducible part have the same dimension. -/
theorem hasDimension_iff_hasReducibleDimension
    (h : a ∈ stableClasses he u q ∨ b ∈ unstableClasses he u q) :
    HasDimension he u q γ n ↔ HasReducibleDimension he u q γ n :=
  (isSplitAlong_of_isTame hu hu0 hq hγ.1 h0).hasDimension_iff
    (h.imp (exists_tendsto_rate hu hu0 hq hγ.2.1 hγ.2.2.2.1).1
      (exists_tendsto_rate hu hu0 hq hγ.2.1 hγ.2.2.2.2).2)

/-- **At a reducible trajectory from an unstable to a stable class** the moduli space has one
dimension more than its reducible part. -/
theorem hasDimension_add_one_iff (ha : a ∈ unstableClasses he u q)
    (hb : b ∈ stableClasses he u q) :
    HasDimension he u q γ (n + 1) ↔ HasReducibleDimension he u q γ n := by
  obtain ⟨L, hL, hl⟩ := (exists_tendsto_rate hu hu0 hq hγ.2.1 hγ.2.2.2.1).2 ha
  obtain ⟨L', hL', hl'⟩ := (exists_tendsto_rate hu hu0 hq hγ.2.1 hγ.2.2.2.2).1 hb
  obtain ⟨c, -, hc⟩ := hγ.2.2.2.1
  obtain ⟨c', -, hc'⟩ := hγ.2.2.2.2
  exact (isSplitAlong_of_isTame hu hu0 hq hγ.1 h0).hasDimension_add_one_iff hc hc' hL hl hL' hl'

end MonopoleFloer
