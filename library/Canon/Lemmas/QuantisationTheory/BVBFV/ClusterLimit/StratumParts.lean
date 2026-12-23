/-
The kinds of flat parts of the factors at a stratum of configurations at a seam.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.FlatShear
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.StratumNegligible

/-!
# The parts of flat factors

At a point `x` of a stratum a flat factor is a sum of parts.  A base part does not see the
relative coordinates.  A pair part is the pull-back of a kernel on motions of the normal vectors
and velocities of a pair by motions of the seam point and a shear; the pair is read by the
difference of its points and the height of the second.  The kernels of image, charge and cross
propagators are odd under the reflections of horizontal axes, and on motions equal to zero those
of a seam surface are round forms.

## Main definitions

* `QuantisationTheory.BVBFV.ClusterLimit.seamPairMap`: the coordinates of a pair.
* `QuantisationTheory.BVBFV.ClusterLimit.IsReflectionOdd`, `IsRoundKernel`: the conditions.
* `QuantisationTheory.BVBFV.ClusterLimit.IsBasePart`, `IsPairPart`: the kinds.
* `QuantisationTheory.BVBFV.ClusterLimit.HasLowLoops`: the bound of the edges inside a block.

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Module Matrix
open scoped RealInnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.ClusterLimit

variable {n N : ℕ}

/-- Pairs at a seam: the difference and the height of the second point. -/
abbrev PairSpace (n : ℕ) : Type :=
  Coord (n + 2) × ℝ

/-- Motions of the normal vectors. -/
abbrev NormalMotions (n N : ℕ) : Type :=
  Coord N →L[ℝ] Coord (n + 2)

/-- Kernels on a pair at a seam. -/
abbrev PairKernel (n N : ℕ) : Type :=
  PairSpace n → (NormalMotions n N × PairSpace n) [⋀^Fin (n + 1)]→L[ℝ] ℝ

/-- The coordinates of the pair `(u, v)` of a configuration. -/
def seamPairMap {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype V]
    (l : Coord (n + 2) →L[ℝ] ℝ) (u v : V) : (V → Coord (n + 2)) × E →L[ℝ] PairSpace n :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V => Coord (n + 2)) u -
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V => Coord (n + 2)) v).prod
    (l.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V => Coord (n + 2)) v))).comp
      (ContinuousLinearMap.fst ℝ (V → Coord (n + 2)) E)

theorem seamPairMap_apply {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype V]
    (l : Coord (n + 2) →L[ℝ] ℝ) (u v : V) (y : (V → Coord (n + 2)) × E) :
    seamPairMap l u v y = (y.1 u - y.1 v, l (y.1 v)) :=
  rfl

/-- The reflection of the axis `a` in the metric of `A`. -/
def axisReflection (A : Coord (n + 2) →L[ℝ] Coord N) (a : Coord (n + 2)) :
    Coord (n + 2) →L[ℝ] Coord (n + 2) :=
  ContinuousLinearMap.id ℝ _ - (((2 : ℝ) • innerSL ℝ (A a)).comp A).smulRight a

theorem axisReflection_apply (A : Coord (n + 2) →L[ℝ] Coord N) (a x : Coord (n + 2)) :
    axisReflection A a x = x - (2 * ⟪A a, A x⟫) • a := by
  simp [axisReflection]

/-- **Odd kernels**: reflecting a horizontal axis in pairs and motions changes the sign. -/
def IsReflectionOdd (A : Coord (n + 2) →L[ℝ] Coord N) (l : Coord (n + 2) →L[ℝ] ℝ)
    (F : PairKernel n N) : Prop :=
  ∀ a, l a = 0 → ‖A a‖ = 1 → ∀ p : PairSpace n,
    (F (axisReflection A a p.1, p.2)).compContinuousLinearMap
        ((ContinuousLinearMap.compL ℝ (Coord N) (Coord (n + 2)) (Coord (n + 2))
            (axisReflection A a)).prodMap
          ((axisReflection A a).prodMap (ContinuousLinearMap.id ℝ ℝ))) = -F p

/-- The vector of a pair in two horizontal axes and a normal function `τ` of the two heights. -/
def roundVector (A : Coord (n + 2) →L[ℝ] Coord N) (l : Coord (n + 2) →L[ℝ] ℝ)
    (a₀ a₁ : Coord (n + 2)) (τ : ℝ × ℝ → ℝ) (p : PairSpace n) : Fin 3 → ℝ :=
  ![⟪A a₀, A p.1⟫, ⟪A a₁, A p.1⟫, τ (l p.1 + p.2, p.2)]

/-- **Round kernels** of a seam surface: on motions equal to zero, a multiple of the round form of
the vector in two orthonormal horizontal axes and a normal function of the heights. -/
def IsRoundKernel (A : Coord (n + 2) →L[ℝ] Coord N) (l : Coord (n + 2) →L[ℝ] ℝ)
    (F : PairKernel n N) : Prop :=
  n = 1 → ∀ a₀ a₁, l a₀ = 0 → l a₁ = 0 → ‖A a₀‖ = 1 → ‖A a₁‖ = 1 → ⟪A a₀, A a₁⟫ = 0 →
    ∃ (c : ℝ) (τ : ℝ × ℝ → ℝ) (τ' : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ), Measurable τ ∧
      ∀ (p : PairSpace n) (β : Fin (n + 1) → PairSpace n) (i j : Fin (n + 1)),
        (i : ℕ) = 0 → (j : ℕ) = 1 →
          F p (fun k => (0, β k)) =
            c / √(∑ k, roundVector A l a₀ a₁ τ p k ^ 2) ^ 3 *
              Matrix.det (Matrix.of ![roundVector A l a₀ a₁ τ p,
                ![⟪A a₀, A (β i).1⟫, ⟪A a₁, A (β i).1⟫,
                  τ' (l p.1 + p.2, p.2) (l (β i).1 + (β i).2, (β i).2)],
                ![⟪A a₀, A (β j).1⟫, ⟪A a₁, A (β j).1⟫,
                  τ' (l p.1 + p.2, p.2) (l (β j).1 + (β j).2, (β j).2)]])

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {k : ℕ}

/-- A part which does not see the relative coordinates. -/
def IsBasePart (R : Z →L[ℝ] Z) (x : Z) (f : Z → (Z × ℝ) [⋀^Fin k]→L[ℝ] ℝ) : Prop :=
  ∀ y, R y = y → ∀ u : Fin k → Z,
    f (x + y) (fun i => (u i, 0)) = f x fun i => (u i - R (u i), 0)

/-- A part of degree `n + 1` which is the kernel `F` on the pair `p`, after motions `M` and the
shear `S`. -/
def IsPairPart (R : Z →L[ℝ] Z) (x : Z) (p : Z →L[ℝ] PairSpace n)
    (M : Z →L[ℝ] NormalMotions n N) (S : Coord (n + 2) →L[ℝ] Z →L[ℝ] Coord (n + 2))
    (F : PairKernel n N) (f : Z → (Z × ℝ) [⋀^Fin k]→L[ℝ] ℝ) : Prop :=
  ∃ hk : n + 1 = k, ∀ y, R y = y → ∀ u : Fin k → Z,
    f (x + y) (fun i => (u i, 0)) = F (p y) fun i =>
      (M (u (Fin.cast hk i)), p (R (u (Fin.cast hk i))) + (S (p y).1 (u (Fin.cast hk i)), 0))

open Classical in
/-- **Few loops in a block**: no more edges between two of its points than points, or, at a seam
surface, fewer than three halves of their number. -/
def HasLowLoops {ι V : Type*} (L : List ι) (ends : ι → V × V) (n : ℕ) (β : Finset V) : Prop :=
  let m := L.countP fun i => decide ((ends i).1 ≠ (ends i).2 ∧ (ends i).1 ∈ β ∧ (ends i).2 ∈ β)
  m ≤ β.card ∨ (n = 1 ∧ 2 * m < 3 * β.card)

end QuantisationTheory.BVBFV.ClusterLimit

end
