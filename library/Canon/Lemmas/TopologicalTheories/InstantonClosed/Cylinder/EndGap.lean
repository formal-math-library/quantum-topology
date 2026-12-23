/-
End operators with a gap of weights.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.EndOperator

/-!
# End operators with a gap of weights

An end has the gap `μ` when every shift of its constant term by less than `μ` has a Green
operator and the bounded solutions of two shifts differ by the exponential of their difference,
so that a bounded solution decays as fast as its right hand side, up to the rate `μ`.

## Main definitions

* `FarTopology.InstantonClosed.Cylinder.IsEndGap i A B₀ μ`: the end has the gap `μ`.
-/

open scoped RealInnerProductSpace BoundedContinuousFunction

noncomputable section

namespace FarTopology.InstantonClosed.Cylinder

variable {S H : Type*} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H]

/-- The end `v' + A v + B₀ v = f` has the gap `μ`. -/
structure IsEndGap (i A : S →ₗ[ℝ] H) (B₀ : H →L[ℝ] H) (μ : ℝ) : Prop where
  /-- The gap is positive. -/
  pos : 0 < μ
  /-- Every shift inside the gap has a Green operator. -/
  exists_end : ∀ τ : ℝ, |τ| < μ →
    ∃ G, IsEndOperator i A (B₀ + τ • ContinuousLinearMap.id ℝ H) G
  /-- Bounded solutions for two shifts differ by an exponential. -/
  eq_exp_smul : ∀ τ σ : ℝ, |τ| < μ → |σ| < μ → ∀ g h v w : ℝ →ᵇ H,
    IsWeak i A (fun _ => B₀ + τ • ContinuousLinearMap.id ℝ H) g v →
    IsWeak i A (fun _ => B₀ + σ • ContinuousLinearMap.id ℝ H) h w →
    (∀ t, h t = Real.exp ((τ - σ) * t) • g t) → ∀ t, w t = Real.exp ((τ - σ) * t) • v t

end FarTopology.InstantonClosed.Cylinder

end
