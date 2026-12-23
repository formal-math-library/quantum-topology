/-
Paths whose velocities are values of operators on functionals.
-/
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Canon.Lemmas.QuantisationTheory.BVBFV.ExactLimit.Master

/-!
# The change along a path with exact velocities is exact

If every coefficient of a path is differentiable and the derivative at each time is a value of a
linear map with finite rows, then so is the difference of the ends: a combination of the rows
that vanishes kills the velocities, so it is constant along the path.  For functionals, the
difference of the ends is then a value at a primitive with the side conditions.

## Main results

* `QuantisationTheory.BVBFV.sub_mem_range_of_hasDerivAt`
* `QuantisationTheory.BVBFV.exists_primitive_of_hasDerivAt`
* `QuantisationTheory.BVBFV.exists_primitive_of_tendsto`
-/

open scoped Manifold ContDiff Topology
open BVBFV Filter

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

/-- The difference of the ends of a path whose velocities are values of a map with finite rows is
a value of it. -/
theorem sub_mem_range_of_hasDerivAt {I J : Type*} {T : (J → ℂ) →ₗ[ℂ] (I → ℂ)}
    (hT : ∀ i, ∃ s : Finset J, ∀ x : J → ℂ, (∀ j ∈ s, x j = 0) → T x i = 0) {x : ℝ → J → ℂ}
    {y : ℝ → I → ℂ} (h : ∀ t i, HasDerivAt (fun s => y s i) (T (x t) i) t) :
    y 1 - y 0 ∈ Set.range T := by
  obtain ⟨r, hr⟩ := exists_rows hT
  obtain ⟨z, hz⟩ : ∃ z : J → ℂ, ∀ i, Finsupp.linearCombination ℂ z (r i) = (y 1 - y 0) i := by
    refine (exists_linearCombination_row_eq_iff r (y 1 - y 0)).2 fun c hc => ?_
    have hd : ∀ t, HasDerivAt (fun s => ∑ i ∈ c.support, c i * y s i) 0 t := fun t => by
      refine (HasDerivAt.fun_sum fun i _ => (h t i).const_mul (c i)).congr_deriv ?_
      simpa [hr, Finsupp.linearCombination_apply, Finsupp.sum] using
        (exists_linearCombination_row_eq_iff r (T (x t))).1 ⟨x t, fun i => (hr _ i).symm⟩ c hc
    simpa [Finsupp.linearCombination_apply, Finsupp.sum, mul_sub, Finset.sum_sub_distrib,
      sub_eq_zero] using is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
        (fun t => (hd t).deriv) 1 0
  exact ⟨z, funext fun i => (hr z i).trans (hz i)⟩

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N]
  {ι : Type} [Fintype ι] (V : Interaction n M ι) (G : GaugeData n M N)
  (oN : Manifold.Orientation (𝓡 n) N)

/-- **A path with exact velocities changes by an exact term**, for the operator of the master
equation with any finitely linear expression `R` added, as the derivation of a differential of the
residual fields; the primitives are formal, symmetric in the letters and of degree `-1`, with
powers of `ħ` in a given window, and so is the one of the difference. -/
theorem exists_primitive_of_hasDerivAt (hn : n ≠ 0)
    {R : List (G.variables ι).Point → (List (G.variables ι).Point → StateRing) → StateRing}
    (hR : ∀ l, IsFiniteLinear (R l)) (w : List (G.variables ι).Point → ℕ → Finset ℤ)
    {ξ : ℝ → List (G.variables ι).Point → StateRing}
    (hξ : ∀ t, ξ t ∈ formalFunctionals (G.variables ι) StateRing ∧ IsWordSymmetric G (ξ t) ∧
      HasDegree (-1) (ξ t) ∧ HasWindow w (ξ t))
    {y : ℝ → List (G.variables ι).Point → StateRing}
    (hy : ∀ t l K e, HasDerivAt (fun s => seriesCoefficient K e (y s l))
      (seriesCoefficient K e (masterOperator V G oN (ξ t) l + R l (ξ t))) t) :
    ∃ ζ : List (G.variables ι).Point → StateRing,
      ζ ∈ formalFunctionals (G.variables ι) StateRing ∧ IsWordSymmetric G ζ ∧
        HasDegree (-1) ζ ∧ HasWindow w ζ ∧
          ∀ l, masterOperator V G oN ζ l + R l ζ = y 1 l - y 0 l := by
  let E : PrimitiveEquation (ι := ι) G → (List (G.variables ι).Point → StateRing) → StateRing :=
    Sum.elim (fun l F => masterOperator V G oN F l + R l F)
      fun o => primitiveExpression V G oN (.inr o)
  have hE : ∀ o, IsFiniteLinear (E o) := by
    rintro (l | o)
    exacts [(isFiniteLinear_masterOperator V G oN hn l).add (hR l),
        isFiniteLinear_primitiveExpression V G oN hn (.inr o)]
  obtain ⟨T, hT, hTx⟩ := exists_windowMap w hE
  let Y : ℝ → PrimitiveEquation (ι := ι) G × ℕ × ℤ → ℂ := fun t i =>
    seriesCoefficient i.2.1 i.2.2 (Sum.elim (y t) (fun _ => 0) i.1)
  obtain ⟨z, hz⟩ := sub_mem_range_of_hasDerivAt hT
    (x := fun t p => seriesCoefficient p.2.1 p.2.2 (ξ t p.1)) (y := Y) fun t i => by
      rw [hTx, ofWindow_seriesCoefficient (hξ t).2.2.2]
      rcases i with ⟨l | o, K, e⟩
      · exact hy t l K e
      · rw [show E (.inr o) (ξ t) = 0 from primitiveExpression_inr_eq_zero V G oN
          (hξ t).1 (hξ t).2.1 (hξ t).2.2.1 o]
        exact (hasDerivAt_const t _).congr_deriv (by simp [seriesCoefficient])
  have hζ : ∀ o, E o (ofWindow w z) =
      Sum.elim (y 1) (fun _ => 0) o - Sum.elim (y 0) (fun _ => 0) o :=
    fun o => ext_seriesCoefficient fun K e => by
      rw [← hTx z (o, K, e), hz, (isLinearMap_seriesCoefficient K e).map_sub]
      rfl
  obtain ⟨h₁, h₂, h₃⟩ := primitive_of_primitiveExpression_inr_eq_zero V G oN fun o => by
    simpa [E] using hζ (.inr o)
  exact ⟨ofWindow w z, h₁, h₂, h₃, fun l K e he => by rw [seriesCoefficient_ofWindow, if_neg he],
    fun l => hζ (.inl l)⟩

/-- **A coefficientwise limit of exact terms is exact**, for the operator of the master equation
with a finitely linear expression `R` added, with the same conditions on the primitives. -/
theorem exists_primitive_of_tendsto (hn : n ≠ 0)
    {R : List (G.variables ι).Point → (List (G.variables ι).Point → StateRing) → StateRing}
    (hR : ∀ l, IsFiniteLinear (R l)) (w : List (G.variables ι).Point → ℕ → Finset ℤ)
    {α : Type*} {f : Filter α} [f.NeBot] {ξ : α → List (G.variables ι).Point → StateRing}
    (hξ : ∀ a, ξ a ∈ formalFunctionals (G.variables ι) StateRing ∧ IsWordSymmetric G (ξ a) ∧
      HasDegree (-1) (ξ a) ∧ HasWindow w (ξ a))
    {y : List (G.variables ι).Point → StateRing}
    (hy : ∀ l K e, Tendsto (fun a => seriesCoefficient K e
        (masterOperator V G oN (ξ a) l + R l (ξ a))) f (𝓝 (seriesCoefficient K e (y l)))) :
    ∃ ζ : List (G.variables ι).Point → StateRing,
      ζ ∈ formalFunctionals (G.variables ι) StateRing ∧ IsWordSymmetric G ζ ∧
        HasDegree (-1) ζ ∧ HasWindow w ζ ∧ ∀ l, masterOperator V G oN ζ l + R l ζ = y l := by
  let E : PrimitiveEquation (ι := ι) G → (List (G.variables ι).Point → StateRing) → StateRing :=
    Sum.elim (fun l F => masterOperator V G oN F l + R l F)
      fun o => primitiveExpression V G oN (.inr o)
  have hE : ∀ o, IsFiniteLinear (E o) := by
    rintro (l | o)
    exacts [(isFiniteLinear_masterOperator V G oN hn l).add (hR l),
        isFiniteLinear_primitiveExpression V G oN hn (.inr o)]
  obtain ⟨ζ, hζw, hζ⟩ := exists_hasWindow_eq_of_tendsto w hE (fun a => (hξ a).2.2.2) (f := f)
    (y := Sum.elim y fun _ => 0) fun o K e => by
      rcases o with l | o
      · exact hy l K e
      · simp only [E, Sum.elim_inr, primitiveExpression_inr_eq_zero V G oN (hξ _).1 (hξ _).2.1
          (hξ _).2.2.1]
        exact tendsto_const_nhds
  obtain ⟨h₁, h₂, h₃⟩ := primitive_of_primitiveExpression_inr_eq_zero V G oN fun o => hζ (.inr o)
  exact ⟨ζ, h₁, h₂, h₃, hζw, fun l => hζ (.inl l)⟩

end QuantisationTheory.BVBFV
