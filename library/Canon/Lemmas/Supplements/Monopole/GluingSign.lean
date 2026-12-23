/-
The sign with which a path in the blow-up compares framings of its ends.
-/
import Canon.Lemmas.AdditionalLemmas.MonopoleSigns.FewestUnknowns

/-!
# The sign of a path for borders

The sign of a trajectory is found by gluing: framings of its operator and of its start are carried
to a complex framing and a framing of its end.  This makes sense for all paths in the blow-up and
all borders, so that it can be followed in families.  On trajectories with framed ends and borders
with as few unknowns as possible it is the sign.

## Main definition

* `Supplements.IsGluingSign he u q γ b fα fβ σ`: gluing along the path `γ` has the sign `σ` only.

## Main result

* `Supplements.OrientsTrajectory.isTrajectorySign_iff`: it is the sign of an oriented trajectory.
-/

open scoped Manifold ContDiff
open Set Manifold MonopoleFloer AdditionalLemmas
open SingularInstanton (Border)

noncomputable section

namespace Supplements

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}

/-- Gluing along the path `γ` takes the borders `b` and `fα` to `σ` times some complex framing and
`fβ`, where `σ` is a unit, and to no other unit times one. -/
def IsGluingSign (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (x : Y) → TangentSpace (𝓡 3) x) (q : MonopoleFloer.Field Y → MonopoleFloer.Field Y)
    (γ : ℝ → BlownUp Y) (b fα fβ : Border (ExtendedPath Y) (ExtendedPath Y)) (σ : ℤ) : Prop :=
  IsUnit σ ∧ (∃ c, IsComplexEndFraming he u q γ c ∧ GluesWithSign he u q γ b c fα fβ σ) ∧
    ∀ c τ, IsComplexEndFraming he u q γ c → IsUnit τ →
      GluesWithSign he u q γ b c fα fβ τ → τ = σ

variable {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  {γ : ℝ → BlownUp Y} {b fα fβ : Border (ExtendedPath Y) (ExtendedPath Y)} {σ : ℤ}

/-- **The sign of a trajectory** with an oriented start and end is found by gluing, if its border
has the fewest unknowns. -/
theorem OrientsTrajectory.isTrajectorySign_iff (h : OrientsTrajectory he u q γ b fα fβ)
    (hb : IsLeastBorder he u q γ b) :
    IsTrajectorySign he u q γ b fα fβ σ ↔ IsGluingSign he u q γ b fα fβ σ := by
  simp only [IsTrajectorySign, h, hb.spareSign_eq_one, one_mul, true_and, exists_eq_left',
    IsGluingSign]

end Supplements
