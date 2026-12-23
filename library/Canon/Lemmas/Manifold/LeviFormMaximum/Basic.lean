/-
The second derivative test.
-/
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique

/-!
# The second derivative test

* `IsLocalMax.eq_zero_and_nonpos_of_hasDerivAt`: the second derivative test at a local maximum: the
  first derivative vanishes and the second is nonpositive.
-/

open Bundle Set  Filter
open scoped Manifold ContDiff Topology

noncomputable section

/-- The second derivative test at a local maximum: the first derivative vanishes and the second
is nonpositive. -/
theorem IsLocalMax.eq_zero_and_nonpos_of_hasDerivAt {g g' : ℝ → ℝ} {g'' t₀ : ℝ}
    (hmax : IsLocalMax g t₀) (hg : ∀ᶠ t in 𝓝 t₀, HasDerivAt g (g' t) t)
    (hg' : HasDerivAt g' g'' t₀) : g' t₀ = 0 ∧ g'' ≤ 0 := by
  have h0 : g' t₀ = 0 := hmax.hasDerivAt_eq_zero hg.self_of_nhds
  refine ⟨h0, ?_⟩
  by_contra hpos
  rw [not_le] at hpos
  have hderiv : deriv g =ᶠ[𝓝 t₀] g' := hg.mono fun t ht => ht.deriv
  have hdd : deriv (deriv g) t₀ = g'' := by
    rw [hderiv.deriv_eq]
    exact hg'.deriv
  have hmin : IsLocalMin g t₀ :=
    isLocalMin_of_deriv_deriv_pos (by rw [hdd]; exact hpos)
      (by rw [hderiv.self_of_nhds]; exact h0) hg.self_of_nhds.continuousAt
  have hconst : g =ᶠ[𝓝 t₀] fun _ => g t₀ := by
    filter_upwards [hmax, hmin] with t h1 h2 using le_antisymm h1 h2
  have hzero : deriv g =ᶠ[𝓝 t₀] fun _ => 0 := by
    filter_upwards [hconst.eventually_nhds] with t ht
    rw [Filter.EventuallyEq.deriv_eq ht]
    simp
  have : deriv (deriv g) t₀ = 0 := by
    rw [hzero.deriv_eq]
    simp
  exact hpos.not_ge (hdd.symm.trans_le this.le)

end
