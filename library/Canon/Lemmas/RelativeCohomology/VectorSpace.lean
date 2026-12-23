/-
The cohomology of a space that contracts to a point.
-/
import Canon.Lemmas.RelativeCohomology.Discrete
import Canon.Lemmas.RelativeCohomology.Homotopy
import Mathlib.Topology.Algebra.Module.Basic

/-!
# The cohomology of a contractible space

A space that contracts to one of its points has the cohomology of a point: it vanishes in
positive degrees.  A real topological vector space contracts to its origin along the
multiplication by the scalars of `[0, 1]`.

## Main results

* `AlgebraicTopology.relativeCohomology.subsingleton_of_contraction`: the cohomology of a space
  with a contraction to a point vanishes in positive degrees.
* `AlgebraicTopology.relativeCohomology.subsingleton_of_continuousSMul`: the cohomology of a real
  topological vector space vanishes in positive degrees.
-/

universe u v w

namespace AlgebraicTopology

variable (R : Type w) [CommRing R] (A : Type v) [AddCommGroup A] [Module R A]

/-- **The cohomology of a contractible space.**  If a homotopy `H : [0, 1] × X → X` starts at the
identity and ends at the constant map with value `x₀`, the cohomology of `X`, relative to a
subset without points, vanishes in positive degrees. -/
theorem relativeCohomology.subsingleton_of_contraction {X : Type u} [TopologicalSpace X]
    {S : Set X} (hS : S = ∅) (H : C(unitInterval × X, X)) (x₀ : X) (h0 : ∀ x, H (0, x) = x)
    (h1 : ∀ x, H (1, x) = x₀) {n : ℕ} (hn : n ≠ 0) :
    Subsingleton (relativeCohomology R X A S n) := by
  subst hS
  let p : C(X, PUnit.{u + 1}) := ContinuousMap.const X PUnit.unit
  let ι : C(PUnit.{u + 1}, X) := ContinuousMap.const _ x₀
  have key := relativeCohomology.map_eq_of_homotopy R A n (f := ContinuousMap.id X)
    (g := ι.comp p) (S := ∅) (T := ∅) (Set.mapsTo_empty _ _) (Set.mapsTo_empty _ _) H h0 h1
    (fun _ _ hx => hx.elim)
  have hpt := relativeCohomology.subsingleton_of_discreteTopology (R := R) (A := A)
    (X := PUnit.{u + 1}) ∅ hn
  refine subsingleton_of_forall_eq 0 fun x => ?_
  have hx : x = relativeCohomology.map R A n (ContinuousMap.id X) (Set.mapsTo_empty _ _) x := by
    rw [relativeCohomology.map_id, LinearMap.id_apply]
  rw [hx, key, relativeCohomology.map_comp R A n ι p (Set.mapsTo_empty _ _)
    (Set.mapsTo_empty _ _), LinearMap.comp_apply,
    Subsingleton.elim (relativeCohomology.map R A n ι (Set.mapsTo_empty _ _) x) 0, map_zero]

/-- **The cohomology of a vector space.**  A real topological vector space contracts to its
origin, so its cohomology vanishes in positive degrees. -/
theorem relativeCohomology.subsingleton_of_continuousSMul (V : Type u) [AddCommGroup V]
    [Module ℝ V] [TopologicalSpace V] [ContinuousSMul ℝ V] {n : ℕ} (hn : n ≠ 0) :
    Subsingleton (relativeCohomology R V A ∅ n) :=
  relativeCohomology.subsingleton_of_contraction R A rfl
    ⟨fun p => (1 - (p.1 : ℝ)) • p.2, by fun_prop⟩ 0 (fun x => by simp) (fun x => by simp) hn

end AlgebraicTopology
