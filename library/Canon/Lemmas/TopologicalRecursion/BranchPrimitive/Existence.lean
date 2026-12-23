/-
The forms of the topological recursion have integrals from the branchpoints.
-/
import Canon.Lemmas.TopologicalRecursion.BranchPrimitive
import Canon.Lemmas.TopologicalRecursion.Symmetry.FormNumbers

/-!
# The integrals of the forms of the recursion from a branchpoint

## Main result

* `TopologicalRecursion.existsUnique_hasBranchIntegral_form`: each form `ω^h_n`, taken as a one-form
  in its first point, has exactly one integral from a branchpoint with the constant zero.
-/

noncomputable section

open Set
open scoped Manifold

namespace TopologicalRecursion

open Symmetry

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [ConnectedSpace X] {x ℓ : X → ℂ} {g : ℕ} {A B : Fin g → ℝ → X}
  {S : EynardOrantin.SpectralCurve x ℓ A B} {γ : ℝ → X}

/-- **The forms of the recursion have integrals from every branchpoint.**  With its other points off
the branchpoints, `ω^h_n` has exactly one integral over a path that leaves a branchpoint, as the
value of the primitive with the constant zero. -/
theorem existsUnique_hasBranchIntegral_form {h n : ℕ} (hn : 2 < 2 * h + (n + 1))
    (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ) (h0 : γ 0 ∈ S.ramification)
    (h1 : ∀ s ∈ Ioc (0 : ℝ) 1, γ s ∉ S.ramification) {q : Fin n → X}
    (hq : ∀ j, q j ∉ S.ramification) :
    ∃! c, HasBranchIntegral S (fun p => S.form h (n + 1) (Fin.cons p q)) γ c := by
  have h2 (i : S.ramification × ℕ) : ∃ c, HasBranchIntegral S (evenForm S i) γ c := by
    obtain ⟨F, -, hd, hF, -⟩ := exists_oddPrimitive_evenForm S i ⟨γ 0, h0⟩
    obtain ⟨c, hc, -⟩ := exists_hasBranchIntegral hγ h0 h1 (continuousOn_evenForm S i hγ h1) hd hF
    exact ⟨c, hc⟩
  choose c hc using h2
  let k (i : Fin (n + 1) → S.ramification × Fin (3 * h + (n + 1))) : ℂ :=
    number (kernelSeries S) (regularCoeff S) h (n + 1) (index ∘ i) *
      ∏ l : Fin n, evenForm S (index (i l.succ)) (q l)
  refine existsUnique_of_exists_of_unique ⟨_, (hasBranchIntegral_sum k h0 fun i =>
    hc (index (i 0))).congr h1 fun p hp => ?_⟩ fun _ _ h h' => h.unique hγ h1 h'
  rw [form_eq_numberSum S hn le_rfl _ (Fin.cases hp hq)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [k, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  ring

end TopologicalRecursion

end
