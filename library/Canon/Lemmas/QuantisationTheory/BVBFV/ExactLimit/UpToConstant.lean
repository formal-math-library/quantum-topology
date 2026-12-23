/-
Limits of functionals that are exact up to constant series.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ExactLimit.LimitFunctional
import Canon.Lemmas.QuantisationTheory.BVBFV.ExactLimit.Path
import Canon.Lemmas.QuantisationTheory.BVBFV.StateScaling

/-!
# Limits of functionals exact up to constant series

Let the differences `X a - Y` be exact, and let constant series `d a` make the functionals
`d a • X a` tend coefficientwise to `y`.  The series `d a` need not converge; but a functional `Λ`
that extends the limits gives them a value `z`, and with it `y - z • Y` is exact.  The value does
not depend on `X`, `Y` and `y`.

This is how exactness survives a limit in which only the part of a state without vacuum
components converges.

## Main definitions

* `QuantisationTheory.BVBFV.mulWindow`: the window of a product.

## Main results

* `QuantisationTheory.BVBFV.exists_window_of_mul_eq_one`: inverses of series in a window have one.
* `QuantisationTheory.BVBFV.exists_primitive_sub_smul_of_tendsto`

This file contains lemmas and auxiliary definitions only.
-/

open Filter
open scoped Manifold ContDiff Topology Pointwise
open BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open Classical in
/-- The powers of `ħ` of a product of series with powers in the windows `w` and `w'`. -/
def mulWindow (w w' : ℕ → Finset ℤ) (K : ℕ) : Finset ℤ :=
  (Finset.HasAntidiagonal.antidiagonal K).biUnion fun p => w p.1 + w' p.2

/-- A product of series in windows is in the window of the product. -/
theorem seriesCoefficient_mul_eq_zero {w w' : ℕ → Finset ℤ} {a b : StateRing}
    (ha : ∀ K e, e ∉ w K → seriesCoefficient K e a = 0)
    (hb : ∀ K e, e ∉ w' K → seriesCoefficient K e b = 0) {K : ℕ} {e : ℤ}
    (he : e ∉ mulWindow w w' K) : seriesCoefficient K e (a * b) = 0 := by
  classical
  simp only [seriesCoefficient, PowerSeries.coeff_mul, AddMonoidAlgebra.coeff_sum,
    Finsupp.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [AddMonoidAlgebra.coeff_mul_apply_left]
  refine Finset.sum_eq_zero fun d _ => ?_
  dsimp only
  by_cases hd : d ∈ w p.1
  · have hb' : -d + e ∉ w' p.2 := fun h => he (Finset.mem_biUnion.2
      ⟨p, hp, Finset.mem_add.2 ⟨d, hd, -d + e, h, by abel⟩⟩)
    rw [show (PowerSeries.coeff p.2 b).coeff (-d + e) = 0 from hb _ _ hb', mul_zero]
  · rw [show (PowerSeries.coeff p.1 a).coeff d = 0 from ha _ _ hd, zero_mul]

/-- **The inverses of series starting with one in a window lie in a window**, which has
at most twice as many vertices as powers of `ħ` if the window has. -/
theorem exists_window_of_mul_eq_one (w : ℕ → Finset ℤ) :
    ∃ w' : ℕ → Finset ℤ, ∀ c d : StateRing, (∀ K e, e ∉ w K → seriesCoefficient K e c = 0) →
      PowerSeries.constantCoeff c = 1 → c * d = 1 →
        (∀ K e, e ∉ w' K → seriesCoefficient K e d = 0) ∧
          ((∀ K, ∀ e ∈ w K, (K : ℤ) ≤ 2 * e) → ∀ K, ∀ e ∈ w' K, (K : ℤ) ≤ 2 * e) := by
  classical
  suffices h : ∀ K : ℕ, ∃ s : Finset ℤ, (∀ c d : StateRing,
      (∀ K e, e ∉ w K → seriesCoefficient K e c = 0) → PowerSeries.constantCoeff c = 1 →
        c * d = 1 → ∀ e, e ∉ s → seriesCoefficient K e d = 0) ∧
      ((∀ K, ∀ e ∈ w K, (K : ℤ) ≤ 2 * e) → ∀ e ∈ s, (K : ℤ) ≤ 2 * e) by
    choose w' hw' hb using h
    exact ⟨w', fun c d h₁ h₂ h₃ => ⟨fun K => hw' K c d h₁ h₂ h₃, fun h K => hb K h⟩⟩
  intro K
  induction K using Nat.strong_induction_on with
  | _ K ih =>
    choose s hs hb using ih
    refine ⟨(if K = 0 then {0} else ∅) ∪ (Finset.range K).attach.biUnion fun i =>
      w (K - i) + s i (Finset.mem_range.1 i.2), fun c d hc hc1 hcd e he => ?_, fun hw e he => ?_⟩
    swap
    · rcases Finset.mem_union.1 he with he | he
      · split_ifs at he with hK
        · simp [hK, Finset.mem_singleton.1 he]
        · simp at he
      · obtain ⟨⟨j, hj⟩, -, he⟩ := Finset.mem_biUnion.1 he
        obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.1 he
        have := hw _ _ hu
        have := hb j (Finset.mem_range.1 hj) hw _ hv
        have := Finset.mem_range.1 hj
        push_cast [Nat.cast_sub this.le] at *
        omega
    rw [Finset.mem_union, not_or] at he
    have hK := congrArg (seriesCoefficient K e) hcd
    rw [show seriesCoefficient K e (1 : StateRing) = 0 from by
      simp only [seriesCoefficient, PowerSeries.coeff_one]
      split_ifs with h0
      · rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single,
          Finsupp.single_eq_of_ne (Finset.notMem_singleton.1 (by simpa [h0] using he.1))]
      · simp] at hK
    simp only [seriesCoefficient, PowerSeries.coeff_mul, AddMonoidAlgebra.coeff_sum,
      Finsupp.coe_finsetSum, Finset.sum_apply] at hK
    rw [Finset.sum_eq_single (0, K)] at hK
    · simpa [seriesCoefficient, hc1] using hK
    · rintro ⟨i, j⟩ hij hne
      have hsum : i + j = K := Finset.HasAntidiagonal.mem_antidiagonal.1 hij
      have hj : j < K := by
        rcases Nat.eq_zero_or_pos i with rfl | hi
        · exact absurd (show (0, j) = (0, K) by rw [← hsum, zero_add]) hne
        · omega
      rw [AddMonoidAlgebra.coeff_mul_apply_left]
      refine Finset.sum_eq_zero fun m _ => ?_
      dsimp only
      by_cases hm : m ∈ w i
      · rw [show (PowerSeries.coeff j d).coeff (-m + e) = 0 from hs j hj c d hc hc1 hcd _ fun h =>
          he.2 (Finset.mem_biUnion.2 ⟨⟨j, Finset.mem_range.2 hj⟩, Finset.mem_attach _ _,
            Finset.mem_add.2 ⟨m, (show K - j = i by omega) ▸ hm, -m + e, h, by abel⟩⟩),
          mul_zero]
      · rw [show (PowerSeries.coeff i c).coeff m = 0 from hc _ _ hm, zero_mul]
    · exact fun h => absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (zero_add K)) h

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N]
  {ι : Type} [Fintype ι] (V : Interaction n M ι) (G : GaugeData n M N)
  (oN : Manifold.Orientation (𝓡 n) N)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space N] [CompactSpace N] [Fintype ι] in
/-- A constant multiple keeps the side conditions of a primitive. -/
theorem primitive_const_smul {ξ : List (G.variables ι).Point → StateRing}
    (hf : ξ ∈ formalFunctionals (G.variables ι) StateRing) (hw : IsWordSymmetric G ξ)
    (hd : HasDegree (-1) ξ) (a : StateRing) :
    a • ξ ∈ formalFunctionals (G.variables ι) StateRing ∧ IsWordSymmetric G (a • ξ) ∧
      HasDegree (-1) (a • ξ) :=
  ⟨Submodule.smul_mem _ a hf, fun pre post inA v₁ v₂ x y q β =>
      (congrArg (a * ·) (hw pre post inA v₁ v₂ x y q β)).trans (mul_left_comm a _ _),
    fun l hl => (congrArg (a * ·) (hd l hl)).trans (mul_zero a)⟩

/-- **A limit of multiples of functionals with exact differences is exact up to a constant**, for
the operator of the master equation with a finite linear expression `R` linear over constant series
added: the constant is the value of a limit functional on the multiples. -/
theorem exists_primitive_sub_smul_of_tendsto (hn : n ≠ 0)
    {R : List (G.variables ι).Point → (List (G.variables ι).Point → StateRing) → StateRing}
    (hR : ∀ l, IsFiniteLinear (R l)) (hRsmul : ∀ (a : StateRing) F l, R l (a • F) = a * R l F)
    (w : List (G.variables ι).Point → ℕ → Finset ℤ) (w₀ : ℕ → Finset ℤ) {α : Type*} {f : Filter α}
    [f.NeBot] {Λ : (α → ℂ) →ₗ[ℂ] ℂ} (hΛ : IsLimitFunctional f Λ)
    {ξ : α → List (G.variables ι).Point → StateRing}
    (hξ : ∀ a, ξ a ∈ formalFunctionals (G.variables ι) StateRing ∧ IsWordSymmetric G (ξ a) ∧
      HasDegree (-1) (ξ a) ∧ HasWindow w (ξ a))
    {d : α → StateRing} (hd : ∀ a K e, e ∉ w₀ K → seriesCoefficient K e (d a) = 0)
    {z : StateRing} (hz : IsFunctionalValue Λ d z)
    {X : α → List (G.variables ι).Point → StateRing}
    {Y y : List (G.variables ι).Point → StateRing}
    (he : ∀ a l, masterOperator V G oN (ξ a) l + R l (ξ a) = X a l - Y l)
    (hX : ∀ l K e, Tendsto (fun a => seriesCoefficient K e (d a * X a l)) f
      (𝓝 (seriesCoefficient K e (y l)))) :
    ∃ ζ ∈ formalFunctionals (G.variables ι) StateRing, IsWordSymmetric G ζ ∧ HasDegree (-1) ζ ∧
      ∀ l, masterOperator V G oN ζ l + R l ζ = y l - z * Y l := by
  let E : PrimitiveEquation (ι := ι) G → (List (G.variables ι).Point → StateRing) → StateRing :=
    Sum.elim (fun l F => masterOperator V G oN F l + R l F)
      fun o => primitiveExpression V G oN (.inr o)
  have hE : ∀ o, IsFiniteLinear (E o) := by
    rintro (l | o)
    exacts [(isFiniteLinear_masterOperator V G oN hn l).add (hR l),
        isFiniteLinear_primitiveExpression V G oN hn (.inr o)]
  obtain ⟨ζ, -, hζ⟩ := exists_isFunctionalValue (fun l => mulWindow w₀ (w l)) hE Λ
    (F := fun a => d a • ξ a) fun a l K e he' =>
      seriesCoefficient_mul_eq_zero (hd a) (fun K e h => (hξ a).2.2.2 l K e h) he'
  obtain ⟨h₁, h₂, h₃⟩ := primitive_of_primitiveExpression_inr_eq_zero V G oN fun o =>
    (hζ (.inr o)).eq_of_tendsto hΛ (z' := 0) fun K e => by
      have h₀ : ∀ a, E (.inr o) (d a • ξ a) = 0 := fun a => by
        obtain ⟨h₁, h₂, h₃⟩ := primitive_const_smul G (hξ a).1 (hξ a).2.1 (hξ a).2.2.1 (d a)
        exact primitiveExpression_inr_eq_zero V G oN h₁ h₂ h₃ o
      simp only [h₀]
      exact tendsto_const_nhds
  refine ⟨ζ, h₁, h₂, h₃, fun l => ext_seriesCoefficient fun K e => ?_⟩
  have h₄ : (fun a => seriesCoefficient K e (E (.inl l) (d a • ξ a))) =
      (fun a => seriesCoefficient K e (d a * X a l)) -
        fun a => seriesCoefficient K e (d a * Y l) := funext fun a => by
    rw [Pi.sub_apply, ← (isLinearMap_seriesCoefficient K e).map_sub, ← mul_sub, ← he]
    simp only [E, Sum.elim_inl, StateScaling.masterOperator_smul, Pi.smul_apply, smul_eq_mul,
      hRsmul, mul_add]
  rw [(isLinearMap_seriesCoefficient K e).map_sub, hz.mul_const hd (Y l) K e, ← hΛ _ _ (hX l K e),
    ← map_sub, ← h₄]
  exact hζ (.inl l) K e

end QuantisationTheory.BVBFV

end
