/-
The periods of a map of a torus to the circle are the values of its class on the coordinate loops.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.TorusChart.Periods
import Canon.Lemmas.Topology.CircleClass
import Canon.Topology.ThreeManifold.FiberedClass

/-!
# The periods of a map to the circle

A torus is covered by the plane, and a loop on it runs along the image of a segment between two
points that differ by a Gaussian integer.  `LowDimensionalTopology.Tower.periods` are the values of the class
`Circle.inducedClassOfMap` of a map to the circle on the loops in the two coordinate directions.

## Main result

* `Published3.Links.TorusPeriods.periods_eq`
-/

open Complex LowDimensionalTopology.Tower

noncomputable section

namespace Published3.Links.TorusPeriods

variable {X : Type*} [TopologicalSpace X] {c : C(ℂ, X)}

/-- The loop on a torus that runs along the image of the segment from `z` to `z + a + b i`. -/
def latticeLoop (hc : IsLatticeCover c) (z : ℂ) (a b : ℤ) : Path (c z) (c z) where
  toFun t := c (z + ((t : ℝ) : ℂ) * (a + b * I))
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp [hc.apply_add]

/-- The class of a map to the circle on the loops of the lattice. -/
theorem toAdd_inducedClassOfMap_latticeLoop (hc : IsLatticeCover c) (f : C(X, Circle)) (z : ℂ)
    (a b : ℤ) : Multiplicative.toAdd (Circle.inducedClassOfMap f (c z)
      (FundamentalGroup.Concat.mk (latticeLoop hc z a b))) =
        a * (periods c f).1 + b * (periods c f).2 := by
  obtain ⟨G, hG, hG'⟩ := hc.exists_lift_periods f
  let Γ : C(unitInterval, ℝ) :=
    ⟨fun t => 2 * Real.pi * G (z + ((t : ℝ) : ℂ) * (a + b * I)), by fun_prop⟩
  refine Multiplicative.ofAdd.injective ((Circle.ofAdd_round_monodromy_exp (f (c z)) _).trans
    ((Circle.fundamentalGroupEquiv_apply_eq_iff ((latticeLoop hc z a b).map f.continuous) Γ
      (fun t => hG _) _).2 ?_))
  have h := hG' z a b
  simp only [Γ, ContinuousMap.coe_mk, Set.Icc.coe_one, Set.Icc.coe_zero, ofReal_one, ofReal_zero,
    one_mul, zero_mul, add_zero, h]
  push_cast
  ring

/-- **The periods** of a map of a torus to the circle are the values of its class on the loops in
the two coordinate directions. -/
theorem periods_eq (hc : IsLatticeCover c) (f : C(X, Circle)) (z : ℂ) :
    periods c f =
      (Multiplicative.toAdd (Circle.inducedClassOfMap f (c z)
        (FundamentalGroup.Concat.mk (latticeLoop hc z 1 0))),
      Multiplicative.toAdd (Circle.inducedClassOfMap f (c z)
        (FundamentalGroup.Concat.mk (latticeLoop hc z 0 1)))) := by
  rw [toAdd_inducedClassOfMap_latticeLoop, toAdd_inducedClassOfMap_latticeLoop]
  simp

end Published3.Links.TorusPeriods
