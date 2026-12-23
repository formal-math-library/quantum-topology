/-
A map which kills first homology raises the derived series by one.
-/
import Canon.Lemmas.SingularHomology.HurewiczCovering
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.GroupTheory.Solvable

/-!
# Depth gained along a map which kills first homology

If a map into a path connected space is zero on first integral homology, then it carries the
fundamental group into the commutator subgroup, so the `n`-th term of the derived series into the
`(n + 1)`-st.

## Main results

* `FarTopology.Rank.map_derivedSeries_le_succ`.
-/

open CategoryTheory AlgebraicTopology

noncomputable section

namespace FarTopology.Rank

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- A map which is zero on first homology carries loops to products of commutators. -/
theorem map_mem_commutator [PathConnectedSpace Y] (f : C(X, Y))
    (hf : ∀ v, (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom f)).hom v = 0)
    (x : X) (p : FundamentalGroup X x) :
    FundamentalGroup.map f x p ∈ commutator (FundamentalGroup Y (f x)) := by
  rw [← Hurewicz.loopClass_eq_zero_iff (B₀ := ModuleCat.of ℤ (ULift.{0} ℤ))
    (ULift.moduleEquiv (R := ℤ) (M := ℤ)) (f x)]
  exact (Hurewicz.loopClass_map _ f x (Additive.ofMul p)).symm.trans (hf _)

/-- **Depth gained.** A map which is zero on first homology carries the `n`-th derived term into
the `(n + 1)`-st. -/
theorem map_derivedSeries_le_succ [PathConnectedSpace Y] (f : C(X, Y))
    (hf : ∀ v, (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom f)).hom v = 0)
    (x : X) (n : ℕ) :
    (derivedSeries (FundamentalGroup X x) n).map (FundamentalGroup.map f x) ≤
      derivedSeries (FundamentalGroup Y (f x)) (n + 1) := by
  induction n with
  | zero =>
    rintro _ ⟨p, -, rfl⟩
    rw [derivedSeries_one]
    exact map_mem_commutator f hf x p
  | succ n ih =>
    rw [derivedSeries_succ, derivedSeries_succ _ (n + 1), Subgroup.map_commutator]
    exact Subgroup.commutator_mono ih ih

end FarTopology.Rank

end
