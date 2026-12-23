import Canon.Lemmas.FundamentalGroup.FreeLoopHomotopy
import Canon.Lemmas.SimplyConnectedFour.Position.CrossedPlanes
import Canon.Published3.Topology.PlaneChart

/-!
# Charts of crossing surfaces and their meridians

The charts of two crossing surfaces that the proofs use are the official ones, and a chart gives
the same classes of meridians.

## Main statements

* `Published3.Links.PlaneChart.isPlaneChart_iff`: charts of one surface away from the other.
* `Published3.Links.PlaneChart.isCrossChart_iff`: charts at a crossing.
* `Published3.Links.PlaneChart.meridianClasses_eq`: the classes of the meridians.
-/

open Topology unitInterval FundamentalGroup

namespace Published3.Links.PlaneChart

variable {M : Type*} [TopologicalSpace M] {K L : Set M} {e : ℂ × ℂ → M}

/-- **Plane charts.** A chart of `K` off `L` in the sense of the proofs is an official plane chart
of `K` that misses `L`. -/
theorem isPlaneChart_iff :
    SimplyConnectedFour.IsPlaneChart K L e ↔ IsPlaneChart K e ∧ ∀ z, e z ∉ L :=
  ⟨fun h => ⟨⟨h.1, h.2⟩, h.3⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩

/-- **Crossing charts** in the sense of the proofs are the official ones. -/
theorem isCrossChart_iff : SimplyConnectedFour.IsCrossChart K L e ↔ IsCrossingChart K L e :=
  ⟨fun h => ⟨⟨h.1, h.2⟩, h.3⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩

/-- **Meridians.** The classes of the meridians of a chart are the official ones over the origin,
for every set `S` and base point. -/
theorem meridianClasses_eq (S : Set M) (x : S) (e : ℂ × ℂ → M) :
    SimplyConnectedFour.meridianClasses S x e = meridianClasses e 0 S x := by
  have hexp (t : I) : (Circle.exp (2 * Real.pi * t) : ℂ) =
      Complex.exp (2 * Real.pi * t * Complex.I) := by simp [Circle.coe_exp]
  ext g
  constructor
  · rintro ⟨b, p, γ, hp, rfl⟩
    have hS : ∀ u : Circle, e (u, 0) ∈ S := fun u => by
      obtain ⟨t, rfl⟩ := exists_unitInterval_exp_eq u
      rw [hexp, ← hp]
      exact (p t).2
    have hc (t : I) : (⟨_, hS (Circle.exp (2 * Real.pi * t))⟩ : S) = p t :=
      Subtype.ext (by rw [hp, ← hexp])
    have hq : IsQuotientMap fun t : I => Circle.exp (2 * Real.pi * t) :=
      (Continuous.isClosedMap (by fun_prop)).isQuotientMap (by fun_prop) exists_unitInterval_exp_eq
    exact ⟨⟨fun u => ⟨_, hS u⟩, hq.continuous_iff.2 (p.continuous.congr fun t => (hc t).symm)⟩,
      fun _ => rfl, (representsLoop_mulEquivOfPath_iff γ).2 (representsLoop_fromPath p _ hc)⟩
  · rintro ⟨c, hc, q, hq⟩
    exact ⟨c 1, circleLoop c, q.symm, fun t => (hc _).trans (by rw [hexp]),
      by rw [← hq, fundamentalGroupMulEquivOfPath_symm_apply]⟩

end Published3.Links.PlaneChart
