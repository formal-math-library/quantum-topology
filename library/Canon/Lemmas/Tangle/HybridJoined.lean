/-
The hybrid of a family of tangles at an event point is joined to the later member of the family
by a family of parametrised tangles in generic position.
-/
import Canon.Lemmas.Tangle.HybridIsotopy
import Canon.Lemmas.Tangle.LocalChange

/-!
# The hybrid and the later member of a family, as parametrised tangles

`TangleB.eventually_exists_isHybrid` says that the diagram of the hybrid of a smooth family of
tangles at an event point is isotopic to the diagram of the later member of the family.  The
isotopy is the freeze family, which starts at the hybrid and arrives at the later member itself,
so that it also carries the parametrisations: the hybrid is `TangleB.GenericJoined` to the later
member.

## Main results

* `TangleB.eventually_exists_isHybrid_genericJoined`: for pairs of times near an event, the
  hybrid is a tangle in generic position joined to the later member of the family by a smooth
  family of tangles in generic position with fixed end points.
-/

open Set Filter Topology
open scoped ContDiff

namespace TangleB

variable {k l : ℕ}

/-- **The hybrid at an event point, with its parametrisation.**  Let `F` be a smooth family of
tangles with fixed end points, `χ` a smooth function of the plane that is `1` on the open square
of radius `ρ` around the point `x₀`, and suppose that the projection of `F e` is generic away
from `x₀`.  Then for all pairs of times `p` near `(e, e)` such that `F p.2` is in generic
position, the hybrid curves form a tangle in generic position which a smooth family of tangles
in generic position, with fixed end points, carries to `F p.2`. -/
theorem eventually_exists_isHybrid_genericJoined {F : ℝ → TangleB k l} (hF : IsSmoothFamily F)
    (hE : HasFixedEnds F) {e : ℝ} {x₀ : ℝ × ℝ} {ρ : ℝ} (hρ : 0 < ρ) {χ : ℝ × ℝ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχ1 : ∀ x ∈ Metric.ball x₀ ρ, χ x = 1)
    (hgen : (F e).GenericOff x₀) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (e, e), (F p.2).HasGenericProjection →
      ∃ H : TangleB k l, IsHybrid F e χ p H ∧ H.HasGenericProjection ∧
        H.GenericJoined (F p.2) := by
  filter_upwards [eventually_exists_isHybrid_family hF hE hρ hχ hχ1 hgen] with p hp hgt
  obtain ⟨G, hG, hGE, hGgen, hH, h1⟩ := hp hgt
  exact ⟨G 0, hH, hGgen 0, G, hG, hGE, fun u _ => hGgen u, IsReparam.refl _,
    h1 ▸ IsReparam.refl _⟩

end TangleB
