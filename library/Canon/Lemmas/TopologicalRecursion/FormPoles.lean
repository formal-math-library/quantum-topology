/-
The poles of the forms of the topological recursion.
-/
import Canon.Lemmas.Supplements.RamifiedRoot.RamifiedBase

/-!
# The poles of the forms of the recursion

The forms of the recursion are sums of products of one-forms, the Taylor coefficients of the Bergman
kernel at the ramification points.  Each of these has a single pole and no residue.

## Main result

* `TopologicalRecursion.isMeromorphicForm_form`: in each of its points a form of the recursion is
  meromorphic, with poles at ramification points only and without residues.
-/

noncomputable section

open Filter Supplements.RamifiedRoot
open scoped Topology Manifold

namespace TopologicalRecursion

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [ConnectedSpace X] {x ℓ : X → ℂ} {g d : ℕ} {A B : Fin g → ℝ → X}

/-- The combinations of the Taylor coefficients of the Bergman kernel at the ramification points are
meromorphic, with poles at ramification points only and without residues. -/
theorem isMeromorphicForm_of_mem_span {S : EynardOrantin.SpectralCurve x ℓ A B d} {φ : X → ℂ}
    (hφ : φ ∈ Submodule.span ℂ (polarForms S)) :
    IsMeromorphicForm φ ∧
      (∀ a ∉ S.ramification, AnalyticAt ℂ (chartCoeff φ a) (extChartAt 𝓘(ℂ) a a)) ∧
      ∀ a, residue (chartCoeff φ a) (extChartAt 𝓘(ℂ) a a) = 0 := by
  induction hφ using Submodule.span_induction with
  | mem φ hφ =>
    refine ⟨meromorphicAt_polarForms hφ, fun a ha => ?_, fun a => ?_⟩
    · obtain ⟨b, hb, k, rfl⟩ := hφ
      exact analyticAt_polarForm S.isNormalised (ne_of_mem_of_not_mem hb ha).symm k
    · obtain ⟨G, hG, h1⟩ := exists_meromorphicAt_primitive hφ a
      rw [← residue_deriv hG]
      exact residue_congr (h1.mono fun w hw => hw.deriv.symm)
  | zero =>
    have h1 (a : X) : chartCoeff (0 : X → ℂ) a = fun _ => 0 := funext fun z => zero_mul _
    simp only [IsMeromorphicForm, h1]
    exact ⟨fun a => .const _ _, fun a _ => analyticAt_const, fun a =>
      residue_eq_zero_of_analyticAt analyticAt_const⟩
  | add φ ψ _ _ hφ hψ =>
    have h1 (a : X) : chartCoeff (φ + ψ) a = fun z => chartCoeff φ a z + chartCoeff ψ a z :=
      funext fun z => add_mul _ _ _
    simp only [IsMeromorphicForm, h1]
    exact ⟨fun a => (hφ.1 a).fun_add (hψ.1 a), fun a ha => (hφ.2.1 a ha).fun_add (hψ.2.1 a ha),
      fun a => by rw [residue_add (hφ.1 a) (hψ.1 a), hφ.2.2, hψ.2.2, add_zero]⟩
  | smul r φ _ hφ =>
    have h1 (a : X) : chartCoeff (r • φ) a = fun z => r * chartCoeff φ a z :=
      funext fun z => mul_assoc _ _ _
    simp only [IsMeromorphicForm, h1]
    exact ⟨fun a => (MeromorphicAt.const _ _).fun_mul (hφ.1 a),
      fun a ha => analyticAt_const.fun_mul (hφ.2.1 a ha),
      fun a => by rw [residue_const_mul (hφ.1 a), hφ.2.2, mul_zero]⟩

/-- **The forms `ω^h_n` of the topological recursion have their poles at the ramification points.**
If `2h - 2 + n > 0`, then `ω^h_n` is a meromorphic one-form in each of its points, holomorphic at
the points that are no ramification points, and it has no residues. -/
theorem isMeromorphicForm_form (S : EynardOrantin.SpectralCurve x ℓ A B d) {h n : ℕ}
    (hn : 2 < 2 * h + n) (i : Fin n) {p : Fin n → X} (hp : ∀ j ≠ i, p j ∉ S.ramification) :
    IsMeromorphicForm (fun q => S.form h n (Function.update p i q)) ∧
      (∀ a ∉ S.ramification, AnalyticAt ℂ
        (chartCoeff (fun q => S.form h n (Function.update p i q)) a) (extChartAt 𝓘(ℂ) a a)) ∧
      ∀ a, residue (chartCoeff (fun q => S.form h n (Function.update p i q)) a)
        (extChartAt 𝓘(ℂ) a a) = 0 := by
  obtain ⟨v, hv, hSv⟩ := exists_form_eq S hn
  have h1 : productSpan (polarForms S) (id : Fin n → Fin n) ≤ (Submodule.span ℂ
      (polarForms S)).comap (LinearMap.funLeft ℂ ℂ (Function.update p i)) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨φ, hφ, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap]
    convert Submodule.smul_mem _ (∏ j ∈ Finset.univ.erase i, φ j (p j))
      (Submodule.subset_span (hφ i)) using 1
    refine funext fun q => ?_
    rw [LinearMap.funLeft_apply, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), id,
      Function.update_self]
    exact congrArg (· * _) (Finset.prod_congr rfl fun j hj => by
      rw [id, Function.update_of_ne (Finset.ne_of_mem_erase hj)])
  obtain ⟨h2, h3, h4⟩ := isMeromorphicForm_of_mem_span (h1 hv)
  have h5 {q : X} (hq : q ∉ S.ramification) : LinearMap.funLeft ℂ ℂ (Function.update p i) v q =
      S.form h n (Function.update p i q) := by
    refine (hSv _ fun j => ?_).symm
    rcases eq_or_ne j i with rfl | hj
    · rwa [Function.update_self]
    · rw [Function.update_of_ne hj]
      exact hp j hj
  have h6 (a : X) : chartCoeff (LinearMap.funLeft ℂ ℂ (Function.update p i) v) a
      =ᶠ[𝓝[≠] extChartAt 𝓘(ℂ) a a] chartCoeff (fun q => S.form h n (Function.update p i q)) a :=
    (eventually_symm_notMem S.ramification a).mono fun z hz => by rw [chartCoeff, chartCoeff, h5 hz]
  refine ⟨fun a => (h2 a).congr (h6 a), fun a ha => (h3 a ha).congr
    (eventuallyEq_nhds_of_eventuallyEq_nhdsNE (h6 a) ?_), fun a => (residue_congr (h6 a)).symm.trans
      (h4 a)⟩
  rw [chartCoeff, chartCoeff, extChartAt_to_inv, h5 ha]

end TopologicalRecursion
