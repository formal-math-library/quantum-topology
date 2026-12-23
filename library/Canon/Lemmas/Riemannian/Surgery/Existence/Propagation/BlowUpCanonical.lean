/-
Canonical neighbourhoods at the points of blow-up sequences.
-/
import Canon.Lemmas.Riemannian.Surgery.Existence.Propagation.BaseDistance
import Canon.Lemmas.Riemannian.Surgery.Existence.Propagation.CapNearby
import Canon.Lemmas.Riemannian.Surgery.Existence.Propagation.Core

/-!
# Canonical neighbourhoods at the points of blow-up sequences

* `Riemannian.Surgery.exists_eventually_isCanonicalAt`: along a blow-up sequence the base points
  have canonical neighbourhoods in the end.

Route: without new points near them the sequences converge to kappa solutions along a subsequence,
as the backward induction starts from the bound at the last time; with new points near them the
caps that made these persist up to their age and converge to standard solutions.
-/

open Bundle Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Riemannian.Surgery

universe u

/-- **Canonical neighbourhoods along blow-up sequences.** For small `ε` the base points have them
in the end, with a constant that depends on `ε` and the non-collapsing but not on that of the
sequence. -/
theorem exists_eventually_isCanonicalAt :
    ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioc 0 ε₀, ∀ κ > (0 : ℝ), ∃ C' > (0 : ℝ), ∀ C > C',
      ∀ B : BlowUpSequence.{u} ε C κ, ∀ᶠ k in atTop,
        IsCanonicalAt ((B.S k).metric (B.S k).finish) (ε / 2) C' (B.x k) :=
  exists_eventually_isCanonicalAt_of_limit (exists_limit_of_base_bound exists_isBoundedBack_zero)
    exists_frequently_isCanonicalAt_of_newPoints

end Riemannian.Surgery

end
