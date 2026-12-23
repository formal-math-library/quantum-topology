import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.EigenvalueBounds

/-!
# Fixed eigenvectors of a quotient

Let two commuting operators act on two spaces, and let `X ⟶ Y` be a surjective map. An eigenvector
of the first operator in `Y` that the second operator fixes comes from such an element of `X`, if a
polynomial that does not vanish at the eigenvalue kills the first operator on the kernel.

## Main results

* `WebsterWilliamson.HasEigenvaluesIn.of_surjective`: the eigenvalues on a quotient.
-/

open CategoryTheory Polynomial

noncomputable section

namespace WebsterWilliamson

variable {K : Type} [Field K] {X Y : Rep.{1} K (Multiplicative ℕ × Multiplicative ℕ)} {g : X ⟶ Y}
  (hg : Function.Surjective g.hom) {p : K[X]}
  (hp : ∀ x : X, g.hom x = 0 → aeval (X.ρ (.ofAdd 1, 1)) p x = 0)

include hg hp

/-- A fixed eigenvector of a quotient `Y` of `X` gives one of `X` for the same eigenvalue `α`, if a
polynomial `p` with `p(α) ≠ 0` kills the first operator on the kernel. -/
theorem exists_fixed_eigenvector {α : K} (hα : ¬ p.IsRoot α) {v : Y} (hv : v ≠ 0)
    (hv₁ : Y.ρ (1, .ofAdd 1) v = v) (hv₂ : Y.ρ (.ofAdd 1, 1) v = α • v) :
    ∃ u : X, u ≠ 0 ∧ X.ρ (1, .ofAdd 1) u = u ∧ X.ρ (.ofAdd 1, 1) u = α • u := by
  obtain ⟨w, rfl⟩ := hg v
  have h₁ : X.ρ (1, .ofAdd 1) ∘ₗ X.ρ (.ofAdd 1, 1) = X.ρ (.ofAdd 1, 1) ∘ₗ X.ρ (1, .ofAdd 1) :=
    (map_mul X.ρ _ _).symm.trans ((congrArg X.ρ (mul_comm _ _)).trans (map_mul X.ρ _ _))
  refine ⟨aeval (X.ρ (.ofAdd 1, 1)) p w, fun h ↦ hv ?_, ?_, ?_⟩
  · have h' : aeval (Y.ρ (.ofAdd 1, 1)) p (g.hom w) = 0 :=
      (congr($(comp_aeval_eq (g.hom.isIntertwining' (.ofAdd 1, 1)) p) w)).symm.trans
        ((congrArg g.hom h).trans (map_zero _))
    rw [Module.End.aeval_apply_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 hv₂, hv⟩] at h'
    exact (smul_eq_zero.1 h').resolve_left hα
  · refine (congr($(comp_aeval_eq h₁ p) w)).trans (sub_eq_zero.1 ((map_sub _ _ _).symm.trans
      (hp _ ?_)))
    rw [map_sub, sub_eq_zero]
    exact (congr($(g.hom.isIntertwining' (1, .ofAdd 1)) w)).trans hv₁
  · have h₂ := comp_aeval_eq (K := K) (f := X.ρ (.ofAdd 1, 1)) (g := X.ρ (.ofAdd 1, 1))
      (h := X.ρ (.ofAdd 1, 1)) rfl p
    refine (congr($h₂ w)).trans ?_
    rw [← map_smul]
    refine sub_eq_zero.1 ((map_sub _ _ _).symm.trans (hp _ ?_))
    rw [map_sub, map_smul, sub_eq_zero]
    exact (congr($(g.hom.isIntertwining' (.ofAdd 1, 1)) w)).trans hv₂

/-- The eigenvalues on the fixed elements of a quotient `Y` of `X` satisfy a bound, if those on `X`
do, and a polynomial with such roots kills the kernel. -/
theorem HasEigenvaluesIn.of_surjective {A : Set K} (hA : ∀ α, p.IsRoot α → α ∈ A)
    (hX : HasEigenvaluesIn A X) : HasEigenvaluesIn A Y := fun α v hv hv₁ hv₂ ↦ by
  by_contra hα
  obtain ⟨u, hu, hu₁, hu₂⟩ := exists_fixed_eigenvector hg hp (fun h ↦ hα (hA α h)) hv hv₁ hv₂
  exact hα (hX α u hu hu₁ hu₂)

end WebsterWilliamson
