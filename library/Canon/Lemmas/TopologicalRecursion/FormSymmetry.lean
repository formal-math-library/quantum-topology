/-
The forms of the topological recursion are symmetric.
-/
import Canon.Lemmas.TopologicalRecursion.Symmetry.FormNumbers
import Canon.Lemmas.TopologicalRecursion.Symmetry.Potential

/-!
# The symmetry of the forms of the recursion

The recursion singles out the first point, but its forms are symmetric in all points.  They are sums
of products of one-forms with coefficients that obey a recursion of their own, and these are
symmetric.

## Main result

* `TopologicalRecursion.form_comp_perm`: the symmetry.
-/

noncomputable section

open TopologicalRecursion.Symmetry

namespace TopologicalRecursion

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [ConnectedSpace X] {x ℓ : X → ℂ} {g d : ℕ} {A B : Fin g → ℝ → X}

/-- **The forms `ω^h_n` of the topological recursion are symmetric** in their `n` points, if
`2h - 2 + n > 0`. -/
theorem form_comp_perm (S : EynardOrantin.SpectralCurve x ℓ A B d) {h n : ℕ} (hn : 2 < 2 * h + n)
    (π : Equiv.Perm (Fin n)) {p : Fin n → X} (hp : ∀ i, p i ∉ S.ramification) :
    S.form h n (p ∘ π) = S.form h n p := by
  obtain ⟨c, β, e, hβ, h1⟩ := exists_form_eq S
  rw [h1 h n hn (p ∘ π) fun i => hp (π i), h1 h n hn p hp]
  refine finsum_eq_of_bijective _ (π.arrowCongr (Equiv.refl _)).bijective fun i => ?_
  have h2 : π.arrowCongr (Equiv.refl _) i = i ∘ π.symm := rfl
  rw [h2, number_comp_perm hβ]
  refine congrArg _ (Fintype.prod_equiv π _ _ fun k => ?_)
  simp

end TopologicalRecursion
