/-
Circle valued maps on spaces with perfect fundamental group lift to the line.
-/
import Canon.Lemmas.FundamentalGroup.Circle
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.Topology.Homotopy.Lifting

/-!
# Circle valued maps over a perfect fundamental group

The fundamental group of the circle is commutative, so a map to the circle from a space with
perfect fundamental group induces the trivial map of fundamental groups and lifts through
`Circle.exp`.
-/

/-- A map to the circle from a path connected, locally path connected space with perfect
fundamental group is `exp (i G)` for a continuous real function `G`. -/
theorem Circle.exists_lift_of_perfect {X : Type*} [TopologicalSpace X] [PathConnectedSpace X]
    [LocallyPathConnectedSpace X] {x₀ : X} (hπ : _root_.commutator (FundamentalGroup X x₀) = ⊤)
    (f : C(X, Circle)) : ∃ G : C(X, ℝ), ∀ x, f x = Circle.exp (G x) := by
  have htriv : FundamentalGroup.map f x₀ = 1 := by
    have h : _root_.commutator (FundamentalGroup X x₀) ≤ (FundamentalGroup.map f x₀).ker := by
      refine Subgroup.commutator_le.2 fun a _ b _ => ?_
      rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_commute]
      exact (Circle.fundamentalGroupEquiv (f x₀)).injective (by rw [map_mul, map_mul, mul_comm])
    refine MonoidHom.ext fun a => ?_
    exact MonoidHom.mem_ker.1 (h (hπ ▸ Subgroup.mem_top a))
  obtain ⟨G, ⟨-, hG⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts_of_range_le
    (f := f) (a₀ := x₀) (e₀ := Complex.arg (f x₀)) (Circle.exp_arg _) (by
      rw [htriv]
      rintro _ ⟨a, rfl⟩
      exact one_mem _)
  exact ⟨G, fun x => (congrFun hG x).symm⟩
