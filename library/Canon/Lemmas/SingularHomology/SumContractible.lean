/-
The singular homology of a disjoint union of two contractible spaces.
-/
import Canon.Lemmas.SingularHomology.Basic
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.Homotopy.Contractible

/-!
# Disjoint unions of two contractible spaces

The disjoint union of two contractible spaces deforms onto two points, so its singular homology
vanishes in positive degrees although the space is not connected.  Two disjoint closed balls, or
two disjoint intervals, are the examples: they show that a space whose homology vanishes in
positive degrees need not have the homology of a point.

## Main results

* `AlgebraicTopology.nonempty_homotopyEquiv_sum_bool`: the disjoint union of two contractible
  spaces is homotopy equivalent to the discrete two-point space.
* `AlgebraicTopology.subsingleton_singularHomology_sum_of_contractibleSpace`: its singular
  homology vanishes in positive degrees.
-/

open CategoryTheory

namespace AlgebraicTopology

universe w t

/-- The disjoint union of two contractible spaces is homotopy equivalent to the discrete
two-point space: each summand is contracted to a point of its own. -/
theorem nonempty_homotopyEquiv_sum_bool {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]
    [ContractibleSpace X] [ContractibleSpace Y] :
    Nonempty (ContinuousMap.HomotopyEquiv (X ⊕ Y) Bool) := by
  obtain ⟨eX⟩ := ContractibleSpace.hequiv_unit X
  obtain ⟨eY⟩ := ContractibleSpace.hequiv_unit Y
  obtain ⟨F⟩ := eX.left_inv
  obtain ⟨G⟩ := eY.left_inv
  let f : C(X ⊕ Y, Bool) := ⟨Sum.elim (fun _ => false) (fun _ => true), by fun_prop⟩
  let g : C(Bool, X ⊕ Y) :=
    ⟨fun b => cond b (Sum.inr (eY.invFun ())) (Sum.inl (eX.invFun ())),
      continuous_of_discreteTopology⟩
  -- the two contractions, side by side, on the product with the interval
  refine ⟨⟨f, g, ⟨⟨⟨fun p => Sum.elim (fun q : unitInterval × X => Sum.inl (F q))
    (fun q : unitInterval × Y => Sum.inr (G q)) (Homeomorph.prodSumDistrib p), by fun_prop⟩,
    ?_, ?_⟩⟩, ?_⟩⟩
  · rintro (x | y)
    · change Sum.inl (F (0, x)) = _
      simp [f, g]
    · change Sum.inr (G (0, y)) = _
      simp [f, g]
  · rintro (x | y)
    · change Sum.inl (F (1, x)) = _
      simp
    · change Sum.inr (G (1, y)) = _
      simp
  · have h : f.comp g = ContinuousMap.id Bool := by
      ext b
      cases b <;> rfl
    rw [h]

/-- The singular homology of the disjoint union of two contractible spaces vanishes in positive
degrees. -/
theorem subsingleton_singularHomology_sum_of_contractibleSpace {R : Type t} [CommRing R]
    (A : ModuleCat.{max w t} R) {n : ℕ} (hn : n ≠ 0) (X Y : Type w) [TopologicalSpace X]
    [TopologicalSpace Y] [ContractibleSpace X] [ContractibleSpace Y] :
    Subsingleton (((singularHomologyFunctor (ModuleCat.{max w t} R) n).obj A).obj
      (TopCat.of (X ⊕ Y))) := by
  obtain ⟨e⟩ := nonempty_homotopyEquiv_sum_bool (X := X) (Y := Y)
  have := subsingleton_singularHomology_of_totallyDisconnectedSpace A hn (ULift.{w} Bool)
  exact (singularHomologyLinearEquivOfHomotopyEquiv A n
    (e.trans Homeomorph.ulift.symm.toHomotopyEquiv)).toEquiv.subsingleton

end AlgebraicTopology
