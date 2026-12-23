/-
Integrals of forms in several points from a branchpoint.
-/
import Canon.Lemmas.TopologicalRecursion.BranchPrimitive.Basic
import Canon.Lemmas.TopologicalRecursion.SheetInvolution.EvenForm
import Canon.Lemmas.TopologicalRecursion.Symmetry.FormNumbers

/-!
# Integrals of forms in several points from a branchpoint

## Main definitions

* `TopologicalRecursion.branchIntegral`: the integral of a one-form over a path, from a branchpoint
  by the primitive with the constant zero.
* `TopologicalRecursion.iteratedBranchIntegral`: that of a form in several points.

## Main result

* `TopologicalRecursion.iteratedBranchIntegral_form`: for the forms of the topological recursion
  these are the finite parts.
-/

noncomputable section

open Filter Set MeasureTheory FurtherTheory Supplements.RamifiedRoot
open TopologicalRecursion.Symmetry
open scoped Topology Manifold ContDiff

namespace TopologicalRecursion

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [ConnectedSpace X] {x ℓ : X → ℂ} {g d : ℕ} {A B : Fin g → ℝ → X}
  (S : EynardOrantin.SpectralCurve x ℓ A B d)

open Classical in
/-- The integral of the one-form `φ` over the path `γ`.  If `γ` starts at a branchpoint, it is the
value of the primitive with the constant zero.  The forms of the recursion have exactly one:
`TopologicalRecursion.existsUnique_hasBranchIntegral_form`. -/
def branchIntegral (γ : ℝ → X) (φ : X → ℂ) : ℂ :=
  if h : ∃ c, HasBranchIntegral S φ γ c then h.choose else integralAlong φ γ

/-- The integral of a form in `n` points, the first over the path `γ 0`, the second over `γ 1`, …,
for paths from branchpoints by the primitives with the constant zero. -/
def iteratedBranchIntegral : (n : ℕ) → (Fin n → ℝ → X) → ((Fin n → X) → ℂ) → ℂ
  | 0, _, f => f Fin.elim0
  | n + 1, γ, f => branchIntegral S (γ 0) fun p =>
      iteratedBranchIntegral n (Fin.tail γ) fun q => f (Fin.cons p q)

variable {S} {ι : Type*} [Fintype ι] {γ : ℝ → X}

/-- The integral of a one-form by its primitive with the constant zero. -/
theorem HasBranchIntegral.branchIntegral_eq (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ)
    (h1 : ∀ s ∈ Ioc (0 : ℝ) 1, γ s ∉ S.ramification) {φ : X → ℂ} {c : ℂ}
    (hc : HasBranchIntegral S φ γ c) : branchIntegral S γ φ = c := by
  have h2 : ∃ c, HasBranchIntegral S φ γ c := ⟨c, hc⟩
  rw [branchIntegral, dif_pos h2]
  exact h2.choose_spec.unique hγ h1 hc

/-- The integral of a linear combination. -/
theorem branchIntegral_eq_sum (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ)
    (h1 : ∀ s ∈ Ioc (0 : ℝ) 1, γ s ∉ S.ramification) {f : X → ℂ} {φ : ι → X → ℂ} {k c : ι → ℂ}
    (hf : ∀ p ∉ S.ramification, f p = ∑ i, k i * φ i p)
    (hc : γ 0 ∈ S.ramification → ∀ i, HasBranchIntegral S (φ i) γ (c i))
    (hc' : γ 0 ∉ S.ramification → ∀ i, IntervalIntegrable (formAlong (φ i) γ) volume 0 1 ∧
      integralAlong (φ i) γ = c i) : branchIntegral S γ f = ∑ i, k i * c i := by
  by_cases h0 : γ 0 ∈ S.ramification
  · exact ((hasBranchIntegral_sum k h0 (hc h0)).congr h1 fun p hp =>
      (hf p hp).symm).branchIntegral_eq hγ h1
  · have h2 : ¬∃ c, HasBranchIntegral S f γ c := fun ⟨_, h⟩ => h0 h.1
    rw [branchIntegral, dif_neg h2, integralAlong]
    have h3 : ∀ t ∈ uIoc (0 : ℝ) 1, formAlong f γ t = ∑ i, k i * formAlong (φ i) γ t := by
      intro t ht
      rw [uIoc_of_le zero_le_one] at ht
      simp only [formAlong, hf _ (h1 t ht), Finset.sum_mul, mul_assoc]
    refine (intervalIntegral.integral_congr_ae (ae_of_all _ h3)).trans ?_
    rw [intervalIntegral.integral_finsetSum fun i _ => (hc' h0 i).1.const_mul _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_const_mul, ← (hc' h0 i).2]
    rfl

/-- A sum of products of one-forms is integrated factor by factor. -/
theorem iteratedBranchIntegral_eq_sum {n : ℕ} {γ : Fin n → ℝ → X}
    (hγ : ∀ j, ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 (γ j))
    (h1 : ∀ j, ∀ s ∈ Ioc (0 : ℝ) 1, γ j s ∉ S.ramification) {f : (Fin n → X) → ℂ}
    {φ : ι → Fin n → X → ℂ} {k : ι → ℂ} {c : ι → Fin n → ℂ}
    (hf : ∀ q : Fin n → X, (∀ j, q j ∉ S.ramification) → f q = ∑ i, k i * ∏ j, φ i j (q j))
    (hc : ∀ j, γ j 0 ∈ S.ramification → ∀ i, HasBranchIntegral S (φ i j) (γ j) (c i j))
    (hc' : ∀ j, γ j 0 ∉ S.ramification → ∀ i,
      IntervalIntegrable (formAlong (φ i j) (γ j)) volume 0 1 ∧
        integralAlong (φ i j) (γ j) = c i j) :
    iteratedBranchIntegral S n γ f = ∑ i, k i * ∏ j, c i j := by
  induction n generalizing k with
  | zero =>
    rw [iteratedBranchIntegral, hf _ fun j => j.elim0]
    simp
  | succ n ih =>
    rw [iteratedBranchIntegral, branchIntegral_eq_sum (hγ 0) (h1 0) (φ := fun i => φ i 0)
      (k := fun i => k i * ∏ j, c i (Fin.succ j)) (c := fun i => c i 0) ?_ (hc 0) (hc' 0)]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fin.prod_univ_succ]
      ring
    · intro p hp
      rw [ih (γ := Fin.tail γ) (φ := fun i j => φ i j.succ) (k := fun i => k i * φ i 0 p)
        (c := fun i j => c i j.succ) (fun j => hγ _) (fun j => h1 _) (fun q hq => ?_)
        (fun j => hc _) fun j => hc' _]
      · exact Finset.sum_congr rfl fun i _ => by ring
      · rw [hf _ (Fin.cases hp hq)]
        simp [Fin.prod_univ_succ, mul_assoc]

/-- **The integrals of the forms of the recursion** from branchpoints, by the primitives with the
constant zero, are the finite parts if this holds for the one-forms of the recursion. -/
theorem iteratedBranchIntegral_form {h n : ℕ} (hn : 2 < 2 * h + n) {γ : Fin n → ℝ → X}
    (hγ : ∀ j, ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 (γ j))
    (h1 : ∀ j, ∀ s ∈ Ioc (0 : ℝ) 1, γ j s ∉ S.ramification) {z : ℝ → ℂ}
    (hz : Tendsto z (𝓝[>] 0) (𝓝[≠] 0))
    (hc : ∀ j, γ j 0 ∈ S.ramification → ∀ i, ∃ c, HasBranchIntegral S (evenForm S i) (γ j) c ∧
      HasFinitePart z (formAlong (evenForm S i) (γ j)) c) :
    iteratedBranchIntegral S n γ (S.form h n) = iteratedFinitePart z n γ (S.form h n) := by
  have h2 (i : S.ramification × ℕ) (j : Fin n) : ∃ c,
      (γ j 0 ∈ S.ramification → HasBranchIntegral S (evenForm S i) (γ j) c) ∧
      (γ j 0 ∉ S.ramification → IntervalIntegrable (formAlong (evenForm S i) (γ j)) volume 0 1 ∧
        integralAlong (evenForm S i) (γ j) = c) ∧
      HasFinitePart z (formAlong (evenForm S i) (γ j)) c := by
    by_cases h0 : γ j 0 ∈ S.ramification
    · obtain ⟨c, h3, h4⟩ := hc j h0 i
      exact ⟨c, fun _ => h3, fun h => (h h0).elim, h4⟩
    · have h3 : IntervalIntegrable (formAlong (evenForm S i) (γ j)) volume 0 1 := by
        refine (continuousOn_evenForm S i (hγ j) fun t ht => ?_).intervalIntegrable
        rw [uIcc_of_le zero_le_one] at ht
        rcases ht.1.eq_or_lt with rfl | ht0
        exacts [h0, h1 j t ⟨ht0, ht.2⟩]
      exact ⟨_, fun h => (h0 h).elim, fun _ => ⟨h3, rfl⟩, hasFinitePart_of_intervalIntegrable hz h3⟩
  choose c h3 h4 h5 using h2
  have h6 (q : Fin n → X) (hq : ∀ j, q j ∉ S.ramification) := form_eq_numberSum S hn le_rfl q hq
  rw [iteratedBranchIntegral_eq_sum hγ h1 h6 (fun j h i => h3 (index (i j)) j h)
    (fun j h i => h4 (index (i j)) j h), iteratedFinitePart_eq hz (fun q hq => h6 q fun j => ?_)
      fun i j => h5 (index (i j)) j]
  obtain ⟨t, ht, h7⟩ := hq j
  exact h7 ▸ h1 j t ht

end TopologicalRecursion

end
