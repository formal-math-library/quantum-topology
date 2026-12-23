/-
Complete hyperbolic structures on orientable 3-manifolds.
-/
import Canon.Lemmas.Hyperbolic.MoebiusAction
import Canon.Lemmas.Hyperbolic.Orientation.Manifold

/-!
# Complete hyperbolic structures on orientable 3-manifolds

A complete hyperbolic structure on a space is given by a group of isometries of hyperbolic 3-space,
which may reverse orientation. On an orientable 3-manifold the group is that of the Möbius
transformations of a discrete subgroup of `SL(2, ℂ)` without elliptic elements, and only there.

## Main results

* `Supplements.Hyperbolic.nonempty_orientation_iff_exists_discrete`
-/

open Hyperbolic Matrix

namespace Supplements.Hyperbolic

/-- **The group of a complete hyperbolic structure on an orientable 3-manifold.** A space with a
complete hyperbolic structure is an orientable 3-manifold if and only if the group of the structure
is the group of the Möbius transformations of a discrete subgroup of `SL(2, ℂ)` without elliptic
elements, that is, without elements whose trace is real of absolute value less than `2`. -/
theorem nonempty_orientation_iff_exists_discrete {X : Type} [TopologicalSpace X]
    (S : CompleteStructure X) :
    Nonempty (TopManifold.Orientation 3 X) ↔
      ∃ G : Subgroup (SpecialLinearGroup (Fin 2) ℂ), DiscreteTopology G ∧
        (∀ g ∈ G, ¬ ((g 0 0 + g 1 1).im = 0 ∧ |(g 0 0 + g 1 1).re| < 2)) ∧
        S.Γ = G.map moebius := by
  rw [← S.isOriented_iff_nonempty_orientation]
  constructor
  · intro h
    have hG : S.Γ = (S.Γ.comap moebius).map moebius :=
      (Subgroup.map_comap_eq_self h).symm
    refine ⟨S.Γ.comap moebius, ?_, ?_, hG⟩
    · exact (discreteTopology_iff_finite_closedBall_inter _).2 (hG ▸ S.properlyDiscontinuous)
    · exact (forall_fixed_eq_one_iff_forall_not_elliptic _).1 (hG ▸ S.free)
  · rintro ⟨G, -, -, hG⟩
    exact hG.trans_le (Subgroup.map_le_range _ _)

end Supplements.Hyperbolic
