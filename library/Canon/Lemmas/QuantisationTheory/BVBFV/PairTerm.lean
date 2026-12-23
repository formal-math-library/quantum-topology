/-
Terms with two fields at two points of a boundary.
-/
import Canon.Lemmas.FieldTheory.BVBFV.PairFunctional
import Canon.Lemmas.FieldTheory.BVBFV.State.ChartBridge
import Canon.Lemmas.Gauge.CheegerChernSimons.CubicIntegralChain
import Canon.Lemmas.Manifold.ProductForm.KernelComposition
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularPrimitive.SmoothKernel

/-!
# Two fields at two points

In positive dimension configurations with coinciding points are negligible, so the integral over
configurations of distinct points of a boundary is the one over all tuples.  A smooth form on
pairs of points is the form of a term with two fields, whose value is the integral over pairs of
its product with the fields.

## Main results

* `QuantisationTheory.BVBFV.configurationIntegral_eq_boundaryPowerIntegral`
* `QuantisationTheory.BVBFV.configurationIntegral_pairTerm`: the integral over pairs.

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Module Set Function
open scoped Manifold ContDiff
open FieldTheoryResults.BVBFV BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

attribute [local instance] emptyChartedSpace emptyIsManifold

variable {n : ℕ} {P : PolarisedManifold n}

/-- **Coinciding points are negligible** in positive dimension. -/
theorem configurationIntegral_eq_boundaryPowerIntegral (hn : n ≠ 0) {m : ℕ}
    {F : (Fin m → P.N) → (Fin (0 * (n + 1) + m * n) → ConfigurationVector n 0 m) → ℂ}
    (hF : IsConfigurationIntegrable (emptyOrientation n) P.boundaryOrientation fun _ y w => F y w) :
    configurationIntegral (emptyOrientation n) P.boundaryOrientation (fun _ y w => F y w) =
      boundaryPowerIntegral P fun _ y w => F y w := by
  let e : (Fin 0 → Empty) × (Fin m → P.N) ≃ (Fin 0 → P.M) × (Fin m → P.N) :=
    (Equiv.ofUnique _ _).prodCongr (Equiv.refl _)
  rw [Supplements.configurationIntegral_eq_finsum hF, boundaryPowerIntegral,
    ← finsum_comp_equiv e]
  refine finsum_congr fun ce => ?_
  have hF : ∀ u, configurationIntegrand (emptyOrientation n) P.boundaryOrientation
      (fun _ y w => F y w) ce.1 ce.2 u =
        configurationIntegrand P.orientation P.boundaryOrientation (fun _ y w => F y w)
          (e ce).1 (e ce).2 u := fun u => by
    simp only [configurationIntegrand, configurationSign, Finset.univ_eq_empty, Finset.prod_empty,
      one_mul]
    refine congrArg (_ * F _ ·) (funext fun a => ?_)
    simp only [configurationFrame]
    rcases coordinateIndex n 0 m a with v | v
    · exact v.1.elim0
    · rfl
  refine (setIntegral_congr_set ?_).trans (integral_congr_ae (Filter.Eventually.of_forall hF))
  filter_upwards [ae_injective_boundaryPoint (n := n) ce.1 ce.2] with u hu
  refine propext ⟨fun h => h.2.1, fun h => ⟨fun v => v.elim0, h,
    injective_of_subsingleton _, hu hn ⟨fun v => v.elim0, h⟩⟩⟩

variable {ι : Type}

/-- A composite field as a boundary field, with its degree. -/
theorem exists_boundaryField (c : FieldKind ι) (α : KindForms n P.N P.aPart c) :
    ∃ (i : (boundaryFields P).Index) (a : (boundaryFields P).space i),
      (⟨boundaryDegree i, stateFieldForm i a⟩ :
        Σ q, (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin q]→L[ℝ] ℝ) = ⟨c.2.2, α.1⟩ := by
  obtain ⟨_ | _, I, q⟩ := c
  exacts [⟨Sum.inr q, α, rfl⟩, ⟨Sum.inl q, α, rfl⟩]

/-- Moving the first of three forms behind the second changes the integral by a sign. -/
theorem integral_wedgeForms_left_comm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
    [IsManifold I ∞ X] [T2Space X] [CompactSpace X] (o : Manifold.Orientation I X) {p q r : ℕ}
    (α : (x : X) → TangentSpace I x [⋀^Fin p]→L[ℝ] ℝ)
    (β : (x : X) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ)
    (γ : (x : X) → TangentSpace I x [⋀^Fin r]→L[ℝ] ℝ) :
    Manifold.integral I o (Manifold.wedgeForms α (Manifold.wedgeForms β γ)) =
      (-1) ^ (p * q) *
        Manifold.integral I o (Manifold.wedgeForms β (Manifold.wedgeForms α γ)) := by
  by_cases h : p + (q + r) = finrank ℝ E
  · rw [Manifold.LocalCohomology.wedgeForms_comm,
      Manifold.LocalCohomology.integral_smul_form _ _ _ h,
      Manifold.LocalCohomology.integral_castForm, Manifold.integral_wedgeForms_assoc,
      Manifold.integral_wedgeForms_comm_right, ← mul_assoc, ← pow_add]
    congr 1
    rw [show p * (q + r) + r * p = p * q + 2 * (p * r) by ring, pow_add, pow_mul]
    simp
  · simp [Manifold.integral, h, show q + (p + r) ≠ finrank ℝ E by omega]

/-- **Two fields at two points against a smooth form on pairs** of points of a boundary integrate
to the integral over pairs of the product of the form and the two fields. -/
theorem configurationIntegral_pairTerm (hn : n ≠ 0) {k : ℕ}
    {K : (z : P.N × P.N) → TangentSpace ((𝓡 n).prod (𝓡 n)) z [⋀^Fin k]→L[ℝ] ℝ}
    (hK : Manifold.IsSmoothForm ((𝓡 n).prod (𝓡 n)) K) (c : Fin 2 → FieldKind ι)
    (β : ∀ a, KindForms n P.N P.aPart (c a)) :
    configurationIntegral (emptyOrientation n) P.boundaryOrientation
        ((formTerm (RegularPrimitive.pairReading K)).integrand c β) =
      (Manifold.integral ((𝓡 n).prod (𝓡 n)) (P.boundaryOrientation.prod P.boundaryOrientation)
        (Manifold.wedgeForms K (Manifold.wedgeForms
          (Manifold.pullback ((𝓡 n).prod (𝓡 n)) (𝓡 n) Prod.fst (β 0).1)
          (Manifold.pullback ((𝓡 n).prod (𝓡 n)) (𝓡 n) Prod.snd (β 1).1))) : ℝ) := by
  obtain ⟨i, a, ha⟩ := exists_boundaryField (c 0) (β 0)
  obtain ⟨j, b, hb⟩ := exists_boundaryField (c 1) (β 1)
  let S : (Σ q, (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin q]→L[ℝ] ℝ) →
      (Σ q, (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin q]→L[ℝ] ℝ) → ℝ := fun s t =>
    (-1) ^ (k * s.1) *
      Manifold.integral ((𝓡 n).prod (𝓡 n)) (P.boundaryOrientation.prod P.boundaryOrientation)
        (Manifold.wedgeForms (Manifold.pullback ((𝓡 n).prod (𝓡 n)) (𝓡 n) Prod.fst s.2)
          (Manifold.wedgeForms K (Manifold.pullback ((𝓡 n).prod (𝓡 n)) (𝓡 n) Prod.snd t.2)))
  let T : (Fin 2 → P.N) → Fin 2 → (Σ q, (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin q]→L[ℝ] ℝ) →
      HomForm (PowerVector n 2) := fun y v s =>
    ⟨s.1, (show EuclideanSpace ℝ (Fin n) [⋀^Fin s.1]→L[ℝ] ℝ from
      s.2 (y v)).compContinuousLinearMap (ContinuousLinearMap.proj v)⟩
  have h₁ : (boundaryPowerIntegral P fun _ y w =>
      (wedgeValue (⟨k, pairKernel K y⟩ :: List.ofFn (fieldAt ![i, j] (twoFields a b) y))
        fun r => (w r).2 : ℂ)) =
      (S ⟨boundaryDegree i, stateFieldForm i a⟩ ⟨boundaryDegree j, stateFieldForm j b⟩ : ℂ) :=
    (smoothPairing_eq_integral i j (isSmoothKernel_pairKernel hK) a b).symm.trans
      (congrArg Complex.ofReal (kernelValue_pairKernel hK ![i, j] (twoFields a b)))
  rw [ha, hb] at h₁
  have h₂ : ∀ y, List.ofFn (fieldAt ![i, j] (twoFields a b) y) =
      [T y 0 ⟨(c 0).2.2, (β 0).1⟩, T y 1 ⟨(c 1).2.2, (β 1).1⟩] := fun y => by
    rw [show fieldAt ![i, j] (twoFields a b) y = fun v => _ from funext (fieldAt_eq _ _ y),
      ← ha, ← hb]
    simp only [List.ofFn_succ, List.ofFn_zero]
    rfl
  simp only [h₂] at h₁
  rw [integral_wedgeForms_left_comm]
  refine (configurationIntegral_eq_boundaryPowerIntegral hn (isConfigurationIntegrable_integrand
    (RegularPrimitive.isLogForm_pairReading hK) c β)).trans (Eq.trans ?_ h₁)
  refine congrArg (boundaryPowerIntegral P) (funext fun _ => funext fun y => funext fun w => ?_)
  simp only [List.ofFn_succ, List.ofFn_zero]
  rfl

end QuantisationTheory.BVBFV

end
