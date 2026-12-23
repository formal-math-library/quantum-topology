/-
Charts of a manifold modelled on `ℝ³` with two coordinates exchanged.
-/
import Canon.Lemmas.Manifold.ChartLinearChange

/-!
# Exchanging two coordinates of a chart

The exchange of two coordinates of `ℝ³` is a linear equivalence, so a chart of the maximal atlas
followed by it is again a chart of the maximal atlas
(`Manifold.trans_continuousLinearEquiv_mem_maximalAtlas`).  A condition on a subset of a manifold
that asks for a chart in which the subset is cut out by two named coordinates therefore does not
depend on which two coordinates are named.

## Main definitions and results

* `Manifold.exchangeZeroOne`, `Manifold.exchangeZeroTwo`: the exchanges of the first coordinate
  of `ℝ³` with the second and with the third.
* `Manifold.exists_chart_comp_continuousLinearEquiv`: a chart of the maximal atlas followed by a
  linear equivalence, as a chart with the same domain.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

/-- The exchange `(y₀, y₁, y₂) ↦ (y₁, y₀, y₂)` of the first two coordinates of `ℝ³`. -/
def exchangeZeroOne : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun y => WithLp.toLp 2 ![y 1, y 0, y 2]
      invFun := fun y => WithLp.toLp 2 ![y 1, y 0, y 2]
      map_add' := by
        intro x y; ext i; fin_cases i <;> simp
      map_smul' := by
        intro c x; ext i; fin_cases i <;> simp
      left_inv := by
        intro y; ext i; fin_cases i <;> simp
      right_inv := by
        intro y; ext i; fin_cases i <;> simp }

/-- The first coordinate after the exchange is the second one before it. -/
@[simp] theorem exchangeZeroOne_apply_zero (y : EuclideanSpace ℝ (Fin 3)) :
    exchangeZeroOne y 0 = y 1 := rfl

/-- The second coordinate after the exchange is the first one before it. -/
@[simp] theorem exchangeZeroOne_apply_one (y : EuclideanSpace ℝ (Fin 3)) :
    exchangeZeroOne y 1 = y 0 := rfl

/-- The exchange of the first two coordinates keeps the third one. -/
@[simp] theorem exchangeZeroOne_apply_two (y : EuclideanSpace ℝ (Fin 3)) :
    exchangeZeroOne y 2 = y 2 := rfl

/-- The exchange `(y₀, y₁, y₂) ↦ (y₂, y₁, y₀)` of the first and the third coordinate of `ℝ³`. -/
def exchangeZeroTwo : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun y => WithLp.toLp 2 ![y 2, y 1, y 0]
      invFun := fun y => WithLp.toLp 2 ![y 2, y 1, y 0]
      map_add' := by
        intro x y; ext i; fin_cases i <;> simp
      map_smul' := by
        intro c x; ext i; fin_cases i <;> simp
      left_inv := by
        intro y; ext i; fin_cases i <;> simp
      right_inv := by
        intro y; ext i; fin_cases i <;> simp }

/-- The first coordinate after the exchange is the third one before it. -/
@[simp] theorem exchangeZeroTwo_apply_zero (y : EuclideanSpace ℝ (Fin 3)) :
    exchangeZeroTwo y 0 = y 2 := rfl

/-- The exchange of the first and the third coordinate keeps the second one. -/
@[simp] theorem exchangeZeroTwo_apply_one (y : EuclideanSpace ℝ (Fin 3)) :
    exchangeZeroTwo y 1 = y 1 := rfl

/-- The third coordinate after the exchange is the first one before it. -/
@[simp] theorem exchangeZeroTwo_apply_two (y : EuclideanSpace ℝ (Fin 3)) :
    exchangeZeroTwo y 2 = y 0 := rfl

/-- A chart of the maximal atlas followed by a linear equivalence `R` of the model space is a
chart of the maximal atlas with the same domain, whose value at a point is the image under `R`
of the value of the given chart. -/
theorem exists_chart_comp_continuousLinearEquiv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M] {n : WithTop ℕ∞}
    {φ : OpenPartialHomeomorph M E} (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) n M)
    (R : E ≃L[ℝ] E) :
    ∃ φ' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) n M, φ'.source = φ.source ∧ ∀ y, φ' y = R (φ y) :=
  ⟨φ.trans R.toHomeomorph.toOpenPartialHomeomorph,
    trans_continuousLinearEquiv_mem_maximalAtlas hφ R, by simp, fun _ => rfl⟩

end Manifold
