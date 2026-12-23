/-
The linear algebra of one-forms, functions and self-dual two-forms in dimension four.
-/
import Canon.Lemmas.Manifold.HodgeDecomposition.Coefficients

/-!
# The symbol of `d⁺ ⊕ d*` in a positive orthonormal frame

In a frame a one-form has four coefficients, and so has a pair of a function `f` and a self-dual
two-form `β`, namely `f`, `2 β₀₁`, `2 β₀₂`, `2 β₀₃`.  In these coordinates the symbol of
`a ↦ (d*a, (da)⁺)` is multiplication by quaternions, so it is conformal.

## Main definitions

* `FormCoeff.oneEmbed`, `FormCoeff.oneProj`: one-forms among the coefficients.
* `FormCoeff.selfDualEmbed`, `FormCoeff.selfDualProj`: functions and self-dual two-forms.
* `FormCoeff.halfDiracUnit k`: the symbol on the covector of index `k`.

## Main result

* `FormCoeff.inner_halfDiracUnit_add`: the symbol is conformal.
-/

open Module Finset
open scoped RealInnerProductSpace

noncomputable section

namespace FormCoeff

/-- Euclidean four-space. -/
private abbrev V4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The coefficients of a one-form. -/
def oneEmbed : V4 →L[ℝ] Coeff 4 :=
  ∑ k, (EuclideanSpace.proj k).smulRight (EuclideanSpace.single ({k} : Finset (Fin 4)) (1 : ℝ))

/-- The one-form part of coefficients. -/
def oneProj : Coeff 4 →L[ℝ] V4 :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 => ℝ).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi fun k => EuclideanSpace.proj ({k} : Finset (Fin 4))

/-- The coefficients of a function and a self-dual two-form given by `f`, `2 β₀₁`, `2 β₀₂`,
`2 β₀₃`. -/
def selfDualEmbed : V4 →L[ℝ] Coeff 4 :=
  (EuclideanSpace.proj (0 : Fin 4)).smulRight (EuclideanSpace.single ∅ (1 : ℝ)) +
    (1 / 2 : ℝ) • ((EuclideanSpace.proj (1 : Fin 4)).smulRight
      (EuclideanSpace.single {0, 1} (1 : ℝ) + EuclideanSpace.single {2, 3} 1) +
    (EuclideanSpace.proj (2 : Fin 4)).smulRight
      (EuclideanSpace.single {0, 2} (1 : ℝ) - EuclideanSpace.single {1, 3} 1) +
    (EuclideanSpace.proj (3 : Fin 4)).smulRight
      (EuclideanSpace.single {0, 3} (1 : ℝ) + EuclideanSpace.single {1, 2} 1))

/-- The function part and twice the self-dual part of coefficients. -/
def selfDualProj : Coeff 4 →L[ℝ] V4 :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 => ℝ).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi
      ![EuclideanSpace.proj (∅ : Finset (Fin 4)),
        EuclideanSpace.proj ({0, 1} : Finset (Fin 4)) + EuclideanSpace.proj {2, 3},
        EuclideanSpace.proj ({0, 2} : Finset (Fin 4)) - EuclideanSpace.proj {1, 3},
        EuclideanSpace.proj ({0, 3} : Finset (Fin 4)) + EuclideanSpace.proj {1, 2}]

/-- The symbol of `a ↦ (d*a, (da)⁺)` on the covector of index `k`. -/
def halfDiracUnit (k : Fin 4) : V4 →L[ℝ] V4 :=
  selfDualProj ∘L (wedge k - star ∘L wedge k ∘L star) ∘L oneEmbed

@[simp]
theorem oneProj_apply (u : Coeff 4) (k : Fin 4) : oneProj u k = u {k} := rfl

/-- The coefficients of a one-form. -/
theorem oneEmbed_apply (p : V4) (S : Finset (Fin 4)) :
    oneEmbed p S = ∑ k, if S = {k} then p k else 0 := by
  simp [oneEmbed, Pi.single_apply]

@[simp]
theorem oneProj_oneEmbed (p : V4) : oneProj (oneEmbed p) = p := by
  ext k
  simp [oneEmbed_apply]

/-- The embedding of one-forms preserves inner products. -/
theorem inner_oneEmbed (p q : V4) : ⟪oneEmbed p, oneEmbed q⟫ = ⟪p, q⟫ := by
  simp [oneEmbed, sum_inner, inner_sum, inner_smul_left, inner_smul_right, PiLp.inner_apply]

/-- The components of the projection to functions and self-dual two-forms. -/
theorem selfDualProj_apply (u : Coeff 4) :
    selfDualProj u = !₂[u ∅, u {0, 1} + u {2, 3}, u {0, 2} - u {1, 3}, u {0, 3} + u {1, 2}] := by
  ext k
  fin_cases k <;> rfl

/-- The coefficients of a function and a self-dual two-form. -/
theorem selfDualEmbed_apply (p : V4) (S : Finset (Fin 4)) :
    selfDualEmbed p S = (if S = ∅ then p 0 else 0) +
      (1 / 2) * ((if S = {0, 1} then p 1 else 0) + (if S = {2, 3} then p 1 else 0) +
        ((if S = {0, 2} then p 2 else 0) - (if S = {1, 3} then p 2 else 0)) +
        ((if S = {0, 3} then p 3 else 0) + (if S = {1, 2} then p 3 else 0))) := by
  simp [selfDualEmbed, mul_add, mul_sub]

@[simp]
theorem selfDualProj_selfDualEmbed (p : V4) : selfDualProj (selfDualEmbed p) = p := by
  rw [selfDualProj_apply]
  ext k
  fin_cases k <;> simp +decide [selfDualEmbed_apply] <;> ring

/-- The inner product of functions and self-dual two-forms from their coefficients. -/
theorem inner_selfDualEmbed (p q : V4) :
    2 * ⟪selfDualEmbed p, selfDualEmbed q⟫ - p 0 * q 0 = ⟪p, q⟫ := by
  simp +decide [selfDualEmbed, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, EuclideanSpace.inner_single_left]
  rw [PiLp.inner_apply, Fin.sum_univ_four]
  simp only [Real.inner_apply]
  ring

/-- The symbol on a basis covector is left multiplication by a quaternion. -/
theorem halfDiracUnit_apply (k : Fin 4) (p : V4) :
    halfDiracUnit k p = ![!₂[-p 0, p 1, p 2, p 3], !₂[-p 1, -p 0, -p 3, p 2],
      !₂[-p 2, p 3, -p 0, -p 1], !₂[-p 3, -p 2, p 1, -p 0]] k := by
  have hs : ∀ S : Finset (Fin 4), starSign S =
      ((∏ a ∈ S, HodgeRiemann.Coord.placeSign a Sᶜ : ℤ) : ℝ) := fun S => by
    simp [starSign, shuffleSign, posSign]
  simp only [halfDiracUnit, ContinuousLinearMap.comp_apply, sub_apply, selfDualProj_apply,
    PiLp.sub_apply, wedge_apply, star_apply, oneEmbed_apply, posSign, hs]
  fin_cases k <;> ext l <;> fin_cases l <;>
    simp +decide [Fin.sum_univ_four, HodgeRiemann.Coord.placeSign]

/-- **The symbol is conformal.** -/
theorem inner_halfDiracUnit_add (k l : Fin 4) (p q : V4) :
    ⟪halfDiracUnit k p, halfDiracUnit l q⟫ + ⟪halfDiracUnit l p, halfDiracUnit k q⟫ =
      if k = l then 2 * ⟪p, q⟫ else 0 := by
  simp only [halfDiracUnit_apply]
  fin_cases k <;> fin_cases l <;> simp [PiLp.inner_apply, Fin.sum_univ_four] <;> ring

end FormCoeff

end
