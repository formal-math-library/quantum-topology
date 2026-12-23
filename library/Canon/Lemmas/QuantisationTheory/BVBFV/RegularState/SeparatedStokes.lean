/-
The derivation of a functional on fields with disjoint supports.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularState.PlacedDerivation
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularState.Separation

/-!
# The derivation on separated fields

The derivation of the fields, on the integral of a kernel against fields with disjoint closed
supports, is up to a sign the integral of the differential of the kernel: there is no boundary.

## Main results

* `QuantisationTheory.BVBFV.integral_placedProduct_separated`: Stokes' theorem.
* `QuantisationTheory.BVBFV.functionDerivation_placedValue`: the derivation on separated fields.
-/

open Function MeasureTheory Set Filter
open scoped Manifold ContDiff Topology
open FieldTheoryResults.BVBFV _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

attribute [local instance] emptyChartedSpace emptyIsManifold

variable {n m d k : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N]

/-- **Stokes' theorem for a kernel and separated fields**: the differential of their product is
integrable and has the integral zero. -/
theorem integral_placedProduct_separated (oN : Manifold.Orientation (𝓡 n) N) (hn : n ≠ 0)
    {γ : (Fin m → N) → PowerVector n m [⋀^Fin d]→L[ℝ] ℝ} (hγ : IsLogForm γ)
    {p : Fin k → Fin m} (hp : Surjective p) {q : Fin k → ℕ}
    {β : ∀ a, (z : N) → TangentSpace (𝓡 n) z [⋀^Fin (q a)]→L[ℝ] ℝ}
    (hβ : ∀ a, Manifold.IsSmoothForm (𝓡 n) (β a)) (hsep : AreSeparated p β) {D : ℕ}
    (hD : D + 1 = 0 * (n + 1) + m * n) :
    IsConfigurationIntegrable (emptyOrientation n) oN (fun (_ : Fin 0 → Empty) y
        (w : Fin (0 * (n + 1) + m * n) → ConfigurationVector n 0 m) =>
      ((kernelDifferential (placedProduct D γ p β) y fun r => (w (Fin.cast hD r)).2 : ℝ) : ℂ)) ∧
    configurationIntegral (emptyOrientation n) oN (fun (_ : Fin 0 → Empty) y w =>
      ((kernelDifferential (placedProduct D γ p β) y fun r => (w (Fin.cast hD r)).2 : ℝ) : ℂ)) =
        0 := by
  obtain ⟨C, hC, hCd, hC0⟩ := hsep
  refine configurationIntegral_kernelDifferential oN hn (isLogForm_placedProduct D hγ p hβ).1
    (K := {y | ∀ a, y (p a) ∈ C (p a)}) ?_ (fun y hy r r' hr => ?_) (fun y hy => ?_) hD
  · simp only [ofPred_forall]
    exact isClosed_iInter fun a => (hC (p a)).preimage (continuous_apply (p a))
  · by_contra hne
    obtain ⟨a, rfl⟩ := hp r
    obtain ⟨b, rfl⟩ := hp r'
    exact Set.disjoint_left.1 (hCd _ _ hne) (hy a) (hr ▸ hy b)
  · obtain ⟨a, ha⟩ := not_forall.1 hy
    refine ContinuousAlternatingMap.ext fun w => (wedgeForm_apply _ w).trans
      (wedgeValue_eq_zero_of_mem (q := q a) (List.mem_cons_of_mem _ (List.mem_ofFn.2 ⟨a, ?_⟩)) w)
    show (⟨q a, pointForm (p a) (β a) y⟩ : HomForm (PowerVector n m)) = ⟨q a, 0⟩
    rw [pointForm, hC0 a _ ha]
    rfl

/-- The product of the differential of a kernel with separated fields is integrable. -/
theorem isConfigurationIntegrable_separated (oN : Manifold.Orientation (𝓡 n) N) (hn : n ≠ 0)
    {γ : (Fin m → N) → PowerVector n m [⋀^Fin d]→L[ℝ] ℝ} (hγ : IsLogForm γ)
    {p : Fin k → Fin m} (hp : Surjective p) {q : Fin k → ℕ}
    {β : ∀ a, (z : N) → TangentSpace (𝓡 n) z [⋀^Fin (q a)]→L[ℝ] ℝ}
    (hβ : ∀ a, Manifold.IsSmoothForm (𝓡 n) (β a)) (hsep : AreSeparated p β)
    (hd : d + 1 + ∑ a, q a = m * n) :
    IsConfigurationIntegrable (emptyOrientation n) oN (fun (_ : Fin 0 → Empty) y
        (w : Fin (0 * (n + 1) + m * n) → ConfigurationVector n 0 m) =>
      ((wedgeValue (⟨d + 1, kernelDifferential γ y⟩ :: List.ofFn fun a =>
        (⟨q a, pointForm (p a) (β a) y⟩ : HomForm (PowerVector n m))) fun r => (w r).2 : ℝ) : ℂ)) :=
  (integral_kernelDifferential_placedProduct oN hγ p hβ rfl (by omega)).1.1
    (integral_placedProduct_separated oN hn hγ hp hβ hsep _).1

variable {ι : Type} {aPart : Set N} {c : Fin k → WordKind ι}

/-- **The derivation on separated fields** of the integral of a kernel is, up to a sign, the
integral of the differential of the kernel. -/
theorem functionDerivation_placedValue (oN : Manifold.Orientation (𝓡 n) N) (hn : n ≠ 0)
    (hA : IsClopen aPart) {γ : (Fin m → N) → PowerVector n m [⋀^Fin d]→L[ℝ] ℝ} (hγ : IsLogForm γ)
    {p : Fin k → Fin m} (hp : Surjective p) {q : Fin k → ℕ}
    {β : ∀ a, KindForms n N aPart ((c a).inDegree (q a))} (hsep : AreSeparated p fun a => (β a).1) :
    functionDerivation (placedValue oN p γ c) q β =
      -(-1) ^ (m * n) * placedValue oN p (kernelDifferential γ) c q β := by
  by_cases hd : d + 1 + ∑ a, q a = m * n
  · have h := functionDerivation_placedValue_add (oN := oN) hA hγ p (β := β) rfl (by omega)
      (isConfigurationIntegrable_separated oN hn hγ hp (fun a => (β a).2.1) hsep hd)
    rw [(integral_placedProduct_separated oN hn hγ hp (q := q) (fun a => (β a).2.1) hsep _).2,
      mul_zero, mul_zero] at h
    rw [eq_neg_of_add_eq_zero_left h, neg_mul]
  · rw [placedValue_eq_zero_of_degree_ne _ _ _ _ _ hd, mul_zero,
      functionDerivation_placedValue_of_degree_ne _ _ _ hd]

end QuantisationTheory.BVBFV

end
