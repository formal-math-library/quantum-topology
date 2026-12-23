import Canon.Other.Proofs.Lemmas.FiniteType.Colour.Spread
import Canon.Other.Proofs.Lemmas.FiniteType.Strut.OperatorMul
import Canon.Other.Proofs.Lemmas.FiniteType.Wheeling.Map

/-!
# Maps that commute with the wheeling map

A linear map that carries the operators of the wheels on one colour to those on another carries
the wheeling map of the first colour to that of the second. So wheeling maps of different colours
commute, the wheeling map of a colour commutes with the disjoint union by diagrams without that
colour, and it commutes with the spreading of colours.
-/

noncomputable section

namespace Canon.FiniteType

open JacobiDiagram

variable {R : Type*} [CommRing R] [Algebra ℚ R] {C C' : Type*} [DecidableEq C] [DecidableEq C']

/-- The exponent of the wheeling map cut at any number of spokes above the number of legs. -/
theorem wheelsLogOperator_eq_sum {y : C} {v : OpenJacobiSpace R C} {N : ℕ}
    (hv : v ∈ legsBelow R C N) : wheelsLogOperator R y v =
      ∑ n ∈ Finset.range N,
        algebraMap ℚ R (modifiedBernoulli n) • diagrammaticOperator R (wheel n) y v := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨D, hD, hl, rfl⟩ := hv
    rw [wheelsLogOperator, JacobiModule.legwise_mk, LinearMap.sum_apply, legRange]
    refine Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun n _ hn ↦ ?_
    rw [LinearMap.smul_apply, diagrammaticOperator_eq_zero (wheel n) y hD
      (show D.numLegs < n by simpa using hn), smul_zero]
  | zero => simp
  | add a b _ _ ha hb =>
    simp only [map_add, smul_add, Finset.sum_add_distrib, ha, hb]
  | smul c a _ ha =>
    rw [map_smul, ha, Finset.smul_sum]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [map_smul, smul_comm]

/-- The wheeling map cut at any power above the number of legs. -/
theorem wheelingMap_eq_sum {y : C} {v : OpenJacobiSpace R C} {N : ℕ}
    (hv : v ∈ legsBelow R C N) : wheelingMap R y v =
      ∑ j ∈ Finset.range N,
        algebraMap ℚ R (1 / (Nat.factorial j : ℚ)) • (wheelsLogOperator R y ^ j) v := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨D, hD, hl, rfl⟩ := hv
    rw [wheelingMap, JacobiModule.legwise_mk, LinearMap.sum_apply, legRange]
    refine Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun j _ hj ↦ ?_
    rw [LinearMap.smul_apply, wheelsLogOperator_pow_eq_zero hD
      (show D.numLegs < j by simpa using hj), smul_zero]
  | zero => simp
  | add a b _ _ ha hb =>
    simp only [map_add, smul_add, Finset.sum_add_distrib, ha, hb]
  | smul c a _ ha =>
    rw [map_smul, ha, Finset.smul_sum]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [map_smul, smul_comm]

variable {y : C} {y' : C'} {T : OpenJacobiSpace R C →ₗ[R] OpenJacobiSpace R C'}

/-- A map that commutes with the wheels commutes with their series. -/
theorem map_wheelsLogOperator
    (hT : ∀ n v, T (diagrammaticOperator R (wheel n) y v) =
      diagrammaticOperator R (wheel n) y' (T v))
    (v : OpenJacobiSpace R C) : T (wheelsLogOperator R y v) = wheelsLogOperator R y' (T v) := by
  obtain ⟨N, hN⟩ := exists_mem_legsBelow v
  obtain ⟨M, hM⟩ := exists_mem_legsBelow (T v)
  rw [wheelsLogOperator_eq_sum (legsBelow_mono (le_max_left N M) hN),
    wheelsLogOperator_eq_sum (legsBelow_mono (le_max_right N M) hM), map_sum]
  exact Finset.sum_congr rfl fun n _ ↦ by rw [map_smul, hT]

/-- A map that carries the operators of the wheels on `y` to those on `y'` carries the wheeling
map on `y` to that on `y'`. -/
theorem map_wheelingMap
    (hT : ∀ n v, T (diagrammaticOperator R (wheel n) y v) =
      diagrammaticOperator R (wheel n) y' (T v))
    (v : OpenJacobiSpace R C) : T (wheelingMap R y v) = wheelingMap R y' (T v) := by
  have hpow : ∀ (j : ℕ) v, T ((wheelsLogOperator R y ^ j) v) =
      (wheelsLogOperator R y' ^ j) (T v) := fun j ↦ by
    induction j with
    | zero => exact fun v ↦ rfl
    | succ j ih =>
      intro v
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply,
        map_wheelsLogOperator hT, ih]
  obtain ⟨N, hN⟩ := exists_mem_legsBelow v
  obtain ⟨M, hM⟩ := exists_mem_legsBelow (T v)
  rw [wheelingMap_eq_sum (legsBelow_mono (le_max_left N M) hN),
    wheelingMap_eq_sum (legsBelow_mono (le_max_right N M) hM), map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, hpow]

variable {z : C}

/-- Wheeling maps of different colours commute. -/
theorem wheelingMap_comm (hyz : y ≠ z) (v : OpenJacobiSpace R C) :
    wheelingMap R y (wheelingMap R z v) = wheelingMap R z (wheelingMap R y v) :=
  map_wheelingMap (T := wheelingMap R y) (fun n u ↦
    (map_wheelingMap (T := diagrammaticOperator R (wheel n) z)
      (fun _ w ↦ LinearMap.congr_fun (diagrammaticOperator_comm hyz.symm) w) u).symm) v

/-- The wheeling map of a colour commutes with the disjoint union by a diagram without legs of
that colour. -/
theorem wheelingMap_mk_mul {E : JacobiDiagram (Skeleton.strands 0) C}
    (hE : E.HasNoClosedComponent) (hEy : ∀ j, E.colour j ≠ y)
    (v : StarredSpace R (Skeleton.strands 0) C) :
    wheelingMap R y (JacobiModule.mk E hE * v) =
      JacobiModule.mk E hE * (wheelingMap R y v : StarredSpace R (Skeleton.strands 0) C) :=
  (map_wheelingMap (T := (LinearMap.mulLeft R
    (JacobiModule.mk E hE : StarredSpace R (Skeleton.strands 0) C) :
      OpenJacobiSpace R C →ₗ[R] OpenJacobiSpace R C))
    (fun _ w ↦ (diagrammaticOperator_mk_mul hE hEy w).symm) v).symm

/-- The wheeling map commutes with the spreading of colours. -/
theorem wheelingMap_pullColour [Fintype C] (f : C → C') (v : OpenJacobiSpace R C') :
    wheelingMap R y (OpenJacobiSpace.pullColour R f v) =
      OpenJacobiSpace.pullColour R f (wheelingMap R (f y) v) :=
  (map_wheelingMap (T := OpenJacobiSpace.pullColour R f)
    (fun _ w ↦ (diagrammaticOperator_pullColour f y w).symm) v).symm

end Canon.FiniteType
