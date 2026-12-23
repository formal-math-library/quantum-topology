/-
Isotopies in other coordinates.
-/
import Canon.Topology.IsotopyClasses

/-!
# Isotopies in other coordinates

A homeomorphism of a space to itself becomes one of every space homeomorphic to it, and stays
isotopic to the identity.

## Main results

* `Homeomorph.IsotopicThrough.transport`: this statement.
-/

namespace Homeomorph

/-- A homeomorphism that is isotopic to the identity is so in other coordinates. -/
theorem IsotopicThrough.transport {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X ≃ₜ X} (h : IsotopicThrough ⊤ 1 f) (e : X ≃ₜ Y) :
    IsotopicThrough ⊤ 1 ((e.symm.trans f).trans e) := by
  obtain ⟨F, h₀, h₁, hF⟩ := isotopicThrough_iff.1 h
  refine isotopicThrough_iff.2 ⟨⟨fun p => e (F (p.1, e.symm p.2)), by fun_prop⟩,
    fun x => (congrArg e (h₀ _)).trans (e.apply_symm_apply x), fun x => congrArg e (h₁ _),
    fun t => ?_⟩
  obtain ⟨k, -, hk⟩ := hF t
  exact ⟨(e.symm.trans k).trans e, trivial, fun x => congrArg e (hk _)⟩

end Homeomorph
