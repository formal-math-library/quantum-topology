/-
Lifting a free homotopy of loops through a covering map.
-/
import Mathlib.Topology.Homotopy.Lifting

/-!
# Lifts of freely homotopic loops

* `IsCoveringMap.exists_lift_of_loop_homotopy`: along a homotopy of loops, a lift of the first
  loop whose end point is the image of its starting point under a map over the identity is
  carried to a lift of the last loop with the same property.
-/

open scoped unitInterval

/-- Transport of a lifted loop along a free homotopy: let `p` be a covering map, `K` a homotopy
of loops (`K (t, 0) = K (t, 1)` for all `t`), `a` a lift of the loop `K (0, ·)` and `g` a
continuous map over the identity with `a 1 = g (a 0)`. Then the loop `K (1, ·)` has a lift `b`
with `b 1 = g (b 0)`. -/
theorem IsCoveringMap.exists_lift_of_loop_homotopy {E X : Type*} [TopologicalSpace E]
    [TopologicalSpace X] {p : E → X} (cov : IsCoveringMap p) (K : C(I × I, X))
    (hK : ∀ t, K (t, 0) = K (t, 1)) (a : C(I, E)) (ha : ∀ s, K (0, s) = p (a s))
    {g : E → E} (hg : Continuous g) (hpg : ∀ e, p (g e) = p e) (h : a 1 = g (a 0)) :
    ∃ b : C(I, E), (∀ s, p (b s) = K (1, s)) ∧ b 1 = g (b 0) := by
  set L : C(I × I, E) := cov.liftHomotopy K a ha with hL
  have hLp : ∀ x, p (L x) = K x := fun x => congr_fun (cov.liftHomotopy_lifts K a ha) x
  have hL0 : ∀ s, L (0, s) = a s := fun s => cov.liftHomotopy_zero K a ha s
  refine ⟨L.comp ((ContinuousMap.const I 1).prodMk (ContinuousMap.id I)), fun s => hLp _, ?_⟩
  have key : (fun t : I => L (t, 1)) = fun t : I => g (L (t, 0)) := by
    refine cov.eq_of_comp_eq (by fun_prop) (by fun_prop) ?_ 0 ?_
    · funext t
      simp only [Function.comp_apply, hLp, hpg, hK]
    · simp only [hL0, h]
  exact congr_fun key 1
