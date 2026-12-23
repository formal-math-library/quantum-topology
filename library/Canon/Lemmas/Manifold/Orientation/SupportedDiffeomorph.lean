/-
Diffeomorphisms that are the identity off a closed part of a connected set preserve orientation.
-/
import Canon.Lemmas.Manifold.Orientation.CollarTwist

/-!
# Diffeomorphisms supported in a connected set

A diffeomorphism of a manifold which is the identity outside a closed set `C`, contained in a
preconnected set `D` that is not exhausted by `C`, preserves every orientation: it does so near
the points where it is the identity, and the condition propagates along `D`.  This applies to
Dehn twists and to their extensions to a handlebody, which are supported in an annulus or in a
solid cylinder.

## Main results

* `Manifold.Orientation.preservesAt_of_eventuallyEq_id`: a map that is the identity near a point
  preserves orientation there.
* `Manifold.Orientation.preserves_diffeomorph_of_eq_off`: the statement above.
-/

open Set Filter Topology
open scoped Manifold

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- A self-map of a manifold which is the identity near a point preserves every orientation at
that point. -/
theorem Orientation.preservesAt_of_eventuallyEq_id (o : Orientation I M) {f : M → M} {x : M}
    (h : f =ᶠ[𝓝 x] id) : o.PreservesAt o f x :=
  (o.preservesAt_id x).congr_of_eventuallyEq h.symm

/-- **Diffeomorphisms supported in a connected set preserve orientation.**  Let `Φ` be a
diffeomorphism of a manifold which fixes every point outside a closed set `C`, and let `D` be a
preconnected set containing `C` and a point outside `C`.  Then `Φ` preserves every orientation
of the manifold. -/
theorem Orientation.preserves_diffeomorph_of_eq_off [FiniteDimensional ℝ E] {n : WithTop ℕ∞}
    (hn : 1 ≤ n) (o : Orientation I M) (Φ : M ≃ₘ^n⟮I, I⟯ M) {D C : Set M}
    (hD : IsPreconnected D) (hC : IsClosed C) (hCD : C ⊆ D) (hid : ∀ x, x ∉ C → Φ x = x)
    {x₀ : M} (hx₀ : x₀ ∈ D) (hx₀C : x₀ ∉ C) : o.Preserves o Φ := by
  have hnear : ∀ x, x ∉ C → o.PreservesAt o Φ x := fun x hx =>
    o.preservesAt_of_eventuallyEq_id
      (Filter.eventually_of_mem (hC.isOpen_compl.mem_nhds hx) fun y hy => hid y hy)
  intro x
  by_cases hx : x ∈ D
  · exact Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt hn hD
      (fun y _ => Φ.isLocalDiffeomorph y) hx₀ (hnear x₀ hx₀C) hx
  · exact hnear x fun h => hx (hCD h)

end Manifold
