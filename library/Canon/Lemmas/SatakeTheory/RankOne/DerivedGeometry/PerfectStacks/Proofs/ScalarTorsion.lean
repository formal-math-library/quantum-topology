import Canon.Lemmas.DerivedGeometry.DGModule.HomotopyLinear
import Canon.Lemmas.SatakeTheory.RankOne.Bridge.Proofs.DerivedGeometry.ModuleCyclicFibre

/-!
# Torsion homology kills maps out of the unit

In the homotopy category of modules over a semifree algebra, a map out of the unit into a module
whose homology in degree zero is torsion for `f` is killed by a power of `f`.

See more: Ben-Zvi–Francis–Nadler, Proposition 3.19.

## Main results

* `DerivedGeometry.PerfectStacks.exists_pow_scalarEnd_comp_eq_zero`: torsion of maps.
-/

universe u

open CategoryTheory Limits SSet InfinityCat

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry.PerfectStacks

open _root_.DerivedGeometry

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  [Preadditive (hoFunctor.obj (moduleCategory R))]
  [HasBinaryBiproducts (hoFunctor.obj (moduleCategory R))]

/-- **A map out of the unit into torsion homology is killed by a scalar.** -/
theorem exists_pow_scalarEnd_comp_eq_zero {X : hoFunctor.obj (moduleCategory R)}
    (i : X ≅ hoObj (moduleObject R (SemifreeModule.unit R.1.obj))) {f : R.1.zeroHomology}
    {M : SemifreeModule R.1.obj} (h : ∀ x : M.toDGModule.homology 0, ∃ N : ℕ, f ^ N • x = 0)
    (v : X ⟶ hoObj (moduleObject R M)) : ∃ N : ℕ, scalarEnd (f ^ N) X ≫ v = 0 := by
  let := moduleCategoryLinear R
  obtain ⟨j⟩ := nonempty_unit_iso_shift_zero (R := R)
  let L := hoUnitHomologyEquiv (R := R) 0 M
  obtain ⟨N, hN⟩ := h (L (j.hom ≫ i.inv ≫ v))
  rw [← map_smul, LinearEquiv.map_eq_zero_iff] at hN
  refine ⟨N, (cancel_epi (j.hom ≫ i.inv)).1 ?_⟩
  rw [comp_zero, ← hN, ← Category.assoc _ (scalarEnd _ X), scalarEnd_naturality, Category.assoc,
    Category.assoc]
  rfl

end SatakeTheory.RankOne.DerivedGeometry.PerfectStacks

end
