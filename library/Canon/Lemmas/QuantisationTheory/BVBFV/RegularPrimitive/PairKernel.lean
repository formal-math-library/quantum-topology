/-
Operators on forms of a closed manifold given by forms on pairs of points.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.LogFormAlgebra
import Canon.Lemmas.QuantisationTheory.BVBFV.TermProduct
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.OnePoint.Pushforward

/-!
# Operators with a kernel on pairs

A form `γ` of degree `d` on pairs of distinct points of a closed oriented `n`-manifold sends a
form `α` of degree `p` to the integral over the second point of `γ` wedged with `α` there.  If
`γ` has logarithmic corners and `α` is smooth, the result is a smooth form.

## Main definitions

* `QuantisationTheory.BVBFV.RegularPrimitive.kernelProduct`: the product on pairs.
* `QuantisationTheory.BVBFV.RegularPrimitive.kernelValue`: the operator.
* `QuantisationTheory.BVBFV.RegularPrimitive.pairReading`: a form on the square, on pairs.

## Main results

* `QuantisationTheory.BVBFV.RegularPrimitive.isLogForm_kernelProduct`
* `QuantisationTheory.BVBFV.RegularPrimitive.isSmoothForm_kernelValue`
* `QuantisationTheory.BVBFV.RegularPrimitive.kernelValue_add_smul`: the operator is linear.

This file contains lemmas and auxiliary definitions only.
-/

open Function MeasureTheory Manifold
open FieldTheoryResults.BVBFV
open scoped Manifold ContDiff
open _root_.BVBFV (HomForm PowerVector wedgeForm)

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.RegularPrimitive

variable {n d p : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N]

/-- The form `γ` on pairs times the form `α` at the second point, in degree `r + n`. -/
def kernelProduct (γ : (Fin 2 → N) → PowerVector n 2 [⋀^Fin d]→L[ℝ] ℝ)
    (α : (z : N) → TangentSpace (𝓡 n) z [⋀^Fin p]→L[ℝ] ℝ) (r : ℕ) (y : Fin 2 → N) :
    PowerVector n 2 [⋀^Fin (r + n)]→L[ℝ] ℝ :=
  wedgeForm (r + n) [⟨d, γ y⟩, ⟨p, pointForm (1 : Fin 2) α y⟩]

/-- A form on the square of the manifold, read as a form on pairs of points. -/
def pairReading
    (η : (x : N × N) → TangentSpace ((𝓡 n).prod (𝓡 n)) x [⋀^Fin d]→L[ℝ] ℝ) (y : Fin 2 → N) :
    PowerVector n 2 [⋀^Fin d]→L[ℝ] ℝ :=
  (η (y 0, y 1)).compContinuousLinearMap
    (show PowerVector n 2 →L[ℝ] TangentSpace ((𝓡 n).prod (𝓡 n)) (y 0, y 1) from
      (ContinuousLinearMap.proj 0).prod (ContinuousLinearMap.proj 1))

/-- The product of a form with logarithmic corners and a smooth form has logarithmic corners. -/
theorem isLogForm_kernelProduct {γ : (Fin 2 → N) → PowerVector n 2 [⋀^Fin d]→L[ℝ] ℝ}
    {α : (z : N) → TangentSpace (𝓡 n) z [⋀^Fin p]→L[ℝ] ℝ} (hγ : IsLogForm γ)
    (hα : IsSmoothForm (𝓡 n) α) (r : ℕ) : IsLogForm (kernelProduct γ α r) := by
  refine isLogForm_wedgeForm [⟨d, γ⟩, ⟨p, pointForm (1 : Fin 2) α⟩] (fun f hf => ?_) (r + n)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl
  exacts [hγ, isLogForm_pointForm _ hα]

omit [T2Space N] [CompactSpace N] in
/-- A form with logarithmic corners on one point is a smooth form. -/
theorem isSmoothForm_of_isLogForm {r : ℕ} {σ : (Fin 1 → N) → PowerVector n 1 [⋀^Fin r]→L[ℝ] ℝ}
    (hσ : IsLogForm σ) :
    IsSmoothForm (𝓡 n) fun y =>
      (show EuclideanSpace ℝ (Fin n) [⋀^Fin r]→L[ℝ] ℝ from
        (σ fun _ => y).compContinuousLinearMap
          (ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ _)) := by
  intro x₀
  have h := (hσ.1 fun _ => x₀).comp (f := fun z : EuclideanSpace ℝ (Fin n) => fun _ : Fin 1 => z)
    (s := (extChartAt (𝓡 n) x₀).target) (contDiff_pi.2 fun _ => contDiff_id).contDiffOn
    (fun z hz => ⟨fun _ => hz, injective_of_subsingleton _⟩)
  refine ((ContinuousAlternatingMap.compContinuousLinearMapCLM
    (ContinuousLinearMap.pi fun _ : Fin 1 => ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) :
      (PowerVector n 1 [⋀^Fin r]→L[ℝ] ℝ) →L[ℝ] _).contDiff.comp_contDiffOn h).congr fun z hz => ?_
  exact ContinuousAlternatingMap.ext fun v => rfl

variable (oN : Manifold.Orientation (𝓡 n) N)

/-- **The operator of a kernel**: the integral over the second point of its product with a form. -/
def kernelValue (γ : (Fin 2 → N) → PowerVector n 2 [⋀^Fin d]→L[ℝ] ℝ) (r : ℕ)
    (α : (z : N) → TangentSpace (𝓡 n) z [⋀^Fin p]→L[ℝ] ℝ) :
    (y : N) → TangentSpace (𝓡 n) y [⋀^Fin r]→L[ℝ] ℝ := fun y =>
  show EuclideanSpace ℝ (Fin n) [⋀^Fin r]→L[ℝ] ℝ from
    (lastPointIntegral oN (kernelProduct γ α r) fun _ => y).compContinuousLinearMap
      (ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ _)

/-- **Its values on smooth forms are smooth forms.** -/
theorem isSmoothForm_kernelValue {γ : (Fin 2 → N) → PowerVector n 2 [⋀^Fin d]→L[ℝ] ℝ}
    {α : (z : N) → TangentSpace (𝓡 n) z [⋀^Fin p]→L[ℝ] ℝ} (hγ : IsLogForm γ)
    (hα : IsSmoothForm (𝓡 n) α) (r : ℕ) : IsSmoothForm (𝓡 n) (kernelValue oN γ r α) :=
  isSmoothForm_of_isLogForm (isLogForm_lastPointIntegral oN (isLogForm_kernelProduct hγ hα r))

/-- The integral over the last point commutes with scalars. -/
theorem lastPointIntegral_smul {m r : ℕ} (c : ℝ)
    (γ : (Fin (m + 1) → N) → (Fin (m + 1) → EuclideanSpace ℝ (Fin n)) [⋀^Fin (r + n)]→L[ℝ] ℝ)
    (y : Fin m → N) : lastPointIntegral oN (c • γ) y = c • lastPointIntegral oN γ y := by
  classical
  have hden : ∀ x, lastPointDensity oN (c • γ) y x = c • lastPointDensity oN γ y x := fun x => by
    unfold lastPointDensity
    split_ifs
    · rw [smul_zero]
    · ext v
      simp only [ContinuousAlternatingMap.smul_apply, lastSlot_apply, smul_eq_mul,
        ContinuousAlternatingMap.compContinuousLinearMap_apply, Pi.smul_apply]
      ring
  simp only [lastPointIntegral, chartIntegral, hden, smul_comm _ c, integral_smul]
  rw [smul_finsum]

omit [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N] in
/-- The product is linear in the form at the second point. -/
theorem kernelProduct_add_smul (γ : (Fin 2 → N) → PowerVector n 2 [⋀^Fin d]→L[ℝ] ℝ)
    (α β : (z : N) → TangentSpace (𝓡 n) z [⋀^Fin p]→L[ℝ] ℝ) (c : ℝ) (r : ℕ) (y : Fin 2 → N) :
    kernelProduct γ (α + c • β) r y = kernelProduct γ α r y + c • kernelProduct γ β r y := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  simp only [kernelProduct, _root_.BVBFV.wedgeForm_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  rw [show pointForm (1 : Fin 2) (α + c • β) y =
      pointForm (1 : Fin 2) α y + c • pointForm (1 : Fin 2) β y from rfl]
  refine (_root_.BVBFV.wedgeValue_add [⟨d, γ y⟩] [] _ _ v).trans ?_
  exact congrArg₂ (· + ·) rfl (_root_.BVBFV.wedgeValue_smul [⟨d, γ y⟩] [] c _ v)

/-- **The operator is linear on smooth forms.** -/
theorem kernelValue_add_smul {γ : (Fin 2 → N) → PowerVector n 2 [⋀^Fin d]→L[ℝ] ℝ}
    {α β : (z : N) → TangentSpace (𝓡 n) z [⋀^Fin p]→L[ℝ] ℝ} (hγ : IsLogForm γ)
    (hα : IsSmoothForm (𝓡 n) α) (hβ : IsSmoothForm (𝓡 n) β) (c : ℝ) (r : ℕ) :
    kernelValue oN γ r (α + c • β) =
      kernelValue oN γ r α + c • kernelValue oN γ r β := by
  funext y
  set F : Fin 2 → (Fin 2 → N) → PowerVector n 2 [⋀^Fin (r + n)]→L[ℝ] ℝ :=
    fun i => if i = 0 then kernelProduct γ α r else c • kernelProduct γ β r
  have hF : ∀ i, IsLogForm (F i) := fun i => by
    by_cases hi : i = 0
    · simpa [F, hi] using isLogForm_kernelProduct hγ hα r
    · simpa [F, hi] using (isLogForm_kernelProduct hγ hβ r).smul c
  obtain ⟨-, h⟩ := lastPointIntegral_eq_sum oN Finset.univ F
    (γ := kernelProduct γ (α + c • β) r) (fun z _ => by
      simp [Fin.sum_univ_two, F, kernelProduct_add_smul]) (y := fun _ : Fin 1 => y)
    (injective_of_subsingleton _) fun i _ => integrableOn_lastPointDensity oN (hF i)
      (injective_of_subsingleton _)
  have hsmul : lastPointIntegral oN (c • kernelProduct γ β r) (fun _ : Fin 1 => y) =
      c • lastPointIntegral oN (kernelProduct γ β r) fun _ : Fin 1 => y :=
    lastPointIntegral_smul oN c (kernelProduct γ β r) _
  simp only [Fin.sum_univ_two, F, if_true, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, if_false,
    hsmul] at h
  show ((lastPointIntegral oN (kernelProduct γ (α + c • β) r) fun _ => y).compContinuousLinearMap _)
    = _
  rw [h]
  rfl

end QuantisationTheory.BVBFV.RegularPrimitive

end
