/-
Series of smooth forms on a closed manifold.
-/
import Canon.Lemmas.Manifold.DifferentialForm.FunctionWedge
import Canon.Lemmas.QuantisationTheory.BVBFV.UnionParts
import Canon.Lemmas.StatementNotions.BVBFV.ProductSeries.ChartSeries

/-!
# Series of smooth forms

On a closed oriented manifold there are finitely many smooth forms and countably many functions
bounded by one such that each smooth form of a given degree is a sum of series in their products.
The coefficients are the pairings with smooth forms of complementary degree.

## Main results

* `StatementNotions.BVBFV.exists_formSeries`: **the series.**
* `StatementNotions.BVBFV.exists_sideSeries`: the series for forms on a union of components.

This file contains lemmas and auxiliary definitions only.
-/

open Set Manifold _root_.BVBFV
open scoped Manifold ContDiff
open QuantisationTheory.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace StatementNotions.BVBFV

variable {n : ℕ} {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]

omit [T2Space N] [CompactSpace N] [IsManifold (𝓡 n) ∞ N] in
/-- A function can be moved from one factor of a wedge product to the other. -/
theorem wedgeForms_fun_smul {p q : ℕ} (f : N → ℝ)
    (γ : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin p]→L[ℝ] ℝ)
    (β : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ) :
    wedgeForms (fun y => f y • γ y) β = wedgeForms γ fun y => f y • β y :=
  funext fun _ => (WedgeAlgebra.wedgeAt_smul_left _ _ _).trans
    (WedgeAlgebra.wedgeAt_smul_right _ _ _).symm

/-- **Each smooth form is a sum of series** in multiples of finitely many forms by functions
bounded by one. -/
theorem exists_formSeries (o : Manifold.Orientation (𝓡 n) N) {p q : ℕ} (hpq : p + q = n) :
    ∃ (T : Type) (_ : Fintype T) (θ : T → (y : N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ)
      (γ : T → (Fin n → ℤ) × Bool → (y : N) → TangentSpace (𝓡 n) y [⋀^Fin p]→L[ℝ] ℝ)
      (h : T → (Fin n → ℤ) × Bool → N → ℝ),
      (∀ i, IsSmoothForm (𝓡 n) (θ i)) ∧ (∀ i e, IsSmoothForm (𝓡 n) (γ i e)) ∧
      (∀ i e y, |h i e y| ≤ 1) ∧ (∀ i e, IsSmoothForm (𝓡 n) fun y => h i e y • θ i y) ∧
      ∀ β : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ, IsSmoothForm (𝓡 n) β →
        (∀ i, Summable fun e => |formPairing o (γ i e) β|) ∧
        (∀ i, IsSmoothForm (𝓡 n) fun y => (∑' e, formPairing o (γ i e) β * h i e y) • θ i y) ∧
        ∀ y, β y = ∑ i, (∑' e, formPairing o (γ i e) β * h i e y) • θ i y := by
  classical
  set ρ := (chartPartition (𝓡 n) N).1
  have hsub : ∀ c, tsupport (ρ c) ⊆ (extChartAt (𝓡 n) c).source := fun c => by
    rw [extChartAt_source]
    exact (chartPartition (𝓡 n) N).2 c
  choose m θ γ h hθ hγ hh hw hser using fun c =>
    exists_chartSeries o hpq c (isClosed_tsupport (ρ c)).isCompact (hsub c)
  set S : Finset N := ρ.locallyFinite.finite_nonempty_of_compact.toFinset
  have hρ : ∀ (c : N) {r : ℕ} {β : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin r]→L[ℝ] ℝ},
      IsSmoothForm (𝓡 n) β → IsSmoothForm (𝓡 n) fun y => ρ c y • β y := fun c _ _ hβ =>
    hβ.fun_smul (ρ c).contMDiff
  refine ⟨Σ c : S, Fin (m c), inferInstance, fun i => θ i.1 i.2,
    fun i e y => ρ i.1 y • γ i.1 i.2 e y, fun i => h i.1, fun i => hθ _ _,
    fun i e => hρ _ (hγ _ _ _), fun i => hh _, fun i e => hw _ _ _, fun β hβ => ?_⟩
  have hβ0 : ∀ c, ∀ y ∉ tsupport (ρ c), ρ c y • β y = 0 := fun c y hy => by
    rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]
  have hser' := fun c => hser c _ (hρ c hβ) (hβ0 c)
  simp only [formPairing, wedgeForms_fun_smul] at hser' ⊢
  refine ⟨fun i => (hser' i.1).1 i.2, fun i => (hser' i.1).2.1 i.2, fun y => ?_⟩
  rw [Fintype.sum_sigma]
  simp only [← (hser' _).2.2]
  rw [Finset.sum_coe_sort S fun c => ρ c y • β y, ← Finset.sum_smul]
  have h1 : ∑ c ∈ S, ρ c y = 1 := by
    rw [← ρ.sum_eq_one (mem_univ y)]
    refine (finsum_eq_sum_of_support_subset _ fun c hc => ?_).symm
    exact (Set.Finite.mem_toFinset _).2 ⟨y, hc⟩
  rw [h1, one_smul]

/-- **The series for forms on a union of components.** -/
theorem exists_sideSeries (o : Manifold.Orientation (𝓡 n) N) {p q : ℕ} (hpq : p + q = n)
    {u : Set N} (hu : IsClopen u) :
    ∃ (T : Type) (_ : Fintype T) (θ : T → sideForms n N u q)
      (γ : T → (Fin n → ℤ) × Bool → (y : N) → TangentSpace (𝓡 n) y [⋀^Fin p]→L[ℝ] ℝ)
      (w : T → (Fin n → ℤ) × Bool → sideForms n N u q) (h : T → (Fin n → ℤ) × Bool → N → ℝ),
      (∀ i e, IsSmoothForm (𝓡 n) (γ i e)) ∧
      (∀ i e y, |h i e y| ≤ 1 ∧ (w i e).1 y = h i e y • (θ i).1 y) ∧
      ∀ α : sideForms n N u q, (∀ i, Summable fun e => |formPairing o (γ i e) α.1|) ∧
        ∃ part : T → sideForms n N u q, ∑ i, part i = α ∧
          ∀ i y, (part i).1 y = (∑' e, formPairing o (γ i e) α.1 * h i e y) • (θ i).1 y := by
  classical
  obtain ⟨T, hT, θ, γ, h, hθ, hγ, hh, hw, hser⟩ := exists_formSeries o hpq
  let R : ∀ β : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ, IsSmoothForm (𝓡 n) β →
      sideForms n N u q := fun β hβ =>
    ⟨fun y => if y ∈ u then β y else 0, Union.isSmoothForm_indicator hu hβ, fun y hy => if_neg hy⟩
  have hR : ∀ {β θ : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ} (hβ : IsSmoothForm (𝓡 n) β)
      (hθ : IsSmoothForm (𝓡 n) θ) {y : N} {r : ℝ}, β y = r • θ y →
        (R β hβ).1 y = r • (R θ hθ).1 y := fun {β θ} _ _ {y r} e => by
    show (if y ∈ u then β y else 0) = r • (if y ∈ u then θ y else 0)
    split_ifs
    · exact e
    · exact (smul_zero r).symm
  refine ⟨T, hT, fun i => R (θ i) (hθ i), γ, fun i e => R _ (hw i e), h, hγ,
    fun i e y => ⟨hh i e y, hR (hw i e) (hθ i) rfl⟩, fun α => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hser α.1 α.2.1
  refine ⟨h1, fun i => R _ (h2 i), Subtype.ext (funext fun y => ?_),
    fun i y => hR (h2 i) (hθ i) rfl⟩
  rw [Submodule.coe_sum, Finset.sum_apply]
  by_cases hy : y ∈ u
  · rw [h3 y]
    exact Finset.sum_congr rfl fun i _ => if_pos hy
  · rw [α.2.2 y hy]
    exact Finset.sum_eq_zero fun i _ => if_neg hy

end StatementNotions.BVBFV
