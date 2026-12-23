/-
Finite parts of the integrals of the topological recursion.
-/
import Canon.Lemmas.FurtherTheory.FinitePart.Basic
import Canon.Lemmas.Supplements.RamifiedRoot.PathKernel
import Canon.Lemmas.Supplements.RamifiedRoot.Structure

/-!
# The finite parts of the integrals of the recursion

The forms of the recursion are sums of products of one-forms.  They are integrated factor by factor.

## Main results

* `Supplements.RamifiedRoot.finitePartSeries_eq_chainSeries`: over paths that meet no ramification
  point the series of finite parts is that of the integrals.
-/

noncomputable section

open Filter Set TopologicalRecursion EynardOrantin FurtherTheory MeasureTheory
open scoped Topology Manifold

namespace Supplements.RamifiedRoot

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {z : ℝ → ℂ}

omit [TopologicalSpace X] [ChartedSpace ℂ X] in
/-- The span of products, written out. -/
theorem exists_eq_sum_of_mem_productSpan {Φ : Set (X → ℂ)} {n : ℕ} {v : (Fin n → X) → ℂ}
    (hv : v ∈ productSpan Φ (id : Fin n → Fin n)) :
    ∃ (N : ℕ) (k : Fin N → ℂ) (φ : Fin N → Fin n → X → ℂ), (∀ a i, φ a i ∈ Φ) ∧
      ∀ Q, v Q = ∑ a, k a * ∏ i, φ a i (Q i) := by
  obtain ⟨N, k, w, rfl⟩ := Submodule.mem_span_set'.1 hv
  choose φ hφ hw using fun a => (w a).2
  refine ⟨N, k, φ, hφ, fun Q => ?_⟩
  simp [Finset.sum_apply, hw]

/-- Finite parts of a sum of products of one-forms. -/
theorem iteratedFinitePart_eq {A : Type*} [Fintype A] (hz : Tendsto z (𝓝[>] 0) (𝓝[≠] 0)) {n : ℕ}
    {γ : Fin n → ℝ → X} {f : (Fin n → X) → ℂ} {φ : A → Fin n → X → ℂ} {k : A → ℂ}
    {c : A → Fin n → ℂ} (hf : ∀ q : Fin n → X, (∀ i, q i ∈ γ i '' Ioc 0 1) →
      f q = ∑ a, k a * ∏ i, φ a i (q i))
    (hc : ∀ a i, HasFinitePart z (formAlong (φ a i) (γ i)) (c a i)) :
    iteratedFinitePart z n γ f = ∑ a, k a * ∏ i, c a i := by
  induction n generalizing k with
  | zero =>
    rw [iteratedFinitePart, hf _ fun i => i.elim0]
    simp
  | succ n ih =>
    rw [iteratedFinitePart]
    have h1 : ∀ t ∈ Ioc (0 : ℝ) 1, iteratedFinitePart z n (Fin.tail γ)
        (fun q => f (Fin.cons (γ 0 t) q)) = ∑ a, (k a * φ a 0 (γ 0 t)) * ∏ i, c a (Fin.succ i) :=
      fun t ht => ih (φ := fun a i => φ a i.succ) (fun q hq => by
        rw [hf _ (Fin.cases ⟨t, ht, rfl⟩ hq)]
        simp [Fin.prod_univ_succ, mul_assoc]) fun a i => hc a i.succ
    refine ((hasFinitePart_sum (fun a => k a * ∏ i, c a (Fin.succ i)) hz fun a => hc a 0).congr
      fun t ht => ?_).finitePart_eq.trans (Finset.sum_congr rfl fun a _ => ?_)
    · simp only [formAlong, h1 t ht, Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ => by ring
    · rw [Fin.prod_univ_succ]
      ring

/-- Integrals of a sum of products of one-forms. -/
theorem iteratedIntegral_eq {A : Type*} [Fintype A] {n : ℕ}
    {γ : Fin n → ℝ → X} {f : (Fin n → X) → ℂ} {φ : A → Fin n → X → ℂ} {k : A → ℂ}
    (hf : ∀ q : Fin n → X, (∀ i, q i ∈ γ i '' Icc 0 1) → f q = ∑ a, k a * ∏ i, φ a i (q i))
    (hφ : ∀ a i, IntervalIntegrable (formAlong (φ a i) (γ i)) volume 0 1) :
    iteratedIntegral n γ f = ∑ a, k a * ∏ i, integralAlong (φ a i) (γ i) := by
  induction n generalizing k with
  | zero =>
    rw [iteratedIntegral, hf _ fun i => i.elim0]
    simp
  | succ n ih =>
    rw [iteratedIntegral]
    have h1 : ∀ t ∈ Icc (0 : ℝ) 1, iteratedIntegral n (Fin.tail γ)
        (fun q => f (Fin.cons (γ 0 t) q)) = ∑ a, (k a * φ a 0 (γ 0 t)) *
          ∏ i : Fin n, integralAlong (φ a i.succ) (γ i.succ) :=
      fun t ht => ih (φ := fun a i => φ a i.succ) (fun q hq => by
        rw [hf _ (Fin.cases ⟨t, ht, rfl⟩ hq)]
        simp [Fin.prod_univ_succ, mul_assoc]) fun a i => hφ a i.succ
    have h2 : integralAlong (fun p => iteratedIntegral n (Fin.tail γ) fun q => f (Fin.cons p q))
        (γ 0) = ∫ t in (0 : ℝ)..1, ∑ a, (k a * ∏ i : Fin n, integralAlong (φ a i.succ) (γ i.succ)) *
          formAlong (φ a 0) (γ 0) t := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le zero_le_one] at ht
      refine (congrArg (· * velocity (γ 0) t) (h1 t ht)).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [show formAlong (φ a 0) (γ 0) t = φ a 0 (γ 0 t) * velocity (γ 0) t from rfl]
      ring
    rw [h2, intervalIntegral.integral_finsetSum fun a _ => (hφ a 0).const_mul _]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [intervalIntegral.integral_const_mul, Fin.prod_univ_succ]
    rw [show ∫ t in (0 : ℝ)..1, formAlong (φ a 0) (γ 0) t = integralAlong (φ a 0) (γ 0) from rfl]
    ring

variable [RiemannSurface X] [CompactSpace X] [ConnectedSpace X] {g : ℕ} {A B : Fin g → ℝ → X}
  {x ℓ : X → ℂ} (S : SpectralCurve x ℓ A B) {ι : Type*} [Fintype ι]

omit [Fintype ι] in
/-- The polar forms are integrable along a path that meets no ramification point. -/
theorem intervalIntegrable_polarForms {γ : ℝ → X} (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ)
    (hS : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∉ S.ramification) {φ : X → ℂ} (hφ : φ ∈ polarForms S) :
    IntervalIntegrable (formAlong φ γ) volume 0 1 := by
  obtain ⟨b, hb, k, rfl⟩ := hφ
  refine ContinuousOn.intervalIntegrable (continuousOn_formAlong hγ fun t ht => ?_)
  rw [uIcc_of_le zero_le_one] at ht
  exact analyticAt_polarForm S.isNormalised (ne_of_mem_of_not_mem hb (hS t ht)).symm k

omit [Fintype ι] in
/-- Along paths that meet no ramification point the finite parts of the integrals of the forms are
the integrals. -/
theorem iteratedFinitePart_form (hz : Tendsto z (𝓝[>] 0) (𝓝[≠] 0)) {l n : ℕ} (hn : 2 < 2 * l + n)
    {γ : Fin n → ℝ → X} (hγ : ∀ j, ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 (γ j))
    (hS : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, γ j t ∉ S.ramification) :
    iteratedFinitePart z n γ (S.form l n) = iteratedIntegral n γ (S.form l n) := by
  obtain ⟨v, hv, h2⟩ := exists_form_eq S hn
  obtain ⟨N, k, φ, hφ, h3⟩ := exists_eq_sum_of_mem_productSpan hv
  have h1 a i := intervalIntegrable_polarForms S (hγ i) (hS i) (hφ a i)
  have h4 : ∀ q : Fin n → X, (∀ i, q i ∈ γ i '' Icc 0 1) →
      S.form l n q = ∑ a, k a * ∏ i, φ a i (q i) := fun q hq => by
    rw [h2 q fun i => ?_, h3]
    obtain ⟨t, ht, h5⟩ := hq i
    exact h5 ▸ hS i t ht
  rw [iteratedIntegral_eq h4 h1, iteratedFinitePart_eq hz
    (fun q hq => h4 q fun i => image_mono Ioc_subset_Icc_self (hq i))
    fun a i => hasFinitePart_of_intervalIntegrable hz (h1 a i)]
  rfl

/-- **Paths that meet no ramification point.**  Along them the finite parts are the integrals. -/
theorem finitePartSeries_eq_chainSeries (hz : Tendsto z (𝓝[>] 0) (𝓝[≠] 0)) (w : ι → ℂ)
    {γ : ι → ℝ → X} (hγ : ∀ j, ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 (γ j))
    (hS : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, γ j t ∉ S.ramification) :
    finitePartSeries S z w γ = chainSeries S w γ := by
  rw [finitePartSeries, chainSeries]
  congr 3
  funext χ
  split_ifs with hχ
  · rfl
  · exact Finset.sum_congr rfl fun l _ => congrArg _ (Finset.sum_congr rfl fun e _ =>
      congrArg _ (iteratedFinitePart_form S hz (by omega) (fun i => hγ (e i)) fun i => hS (e i)))

end Supplements.RamifiedRoot
