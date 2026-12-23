import Canon.Lemmas.SatakeCategory.DualGroup.FixedSimples
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Triangular polynomial maps

A polynomial map of an affine space over an infinite field that moves each coordinate by a function
of the later ones is an isomorphism.

## Main results

* `MvPolynomial.bijective_of_forall_sub_eq`
-/

open MvPolynomial

/-- A polynomial map of affine space over an infinite field that moves each coordinate by a
function of the later ones is an isomorphism. -/
theorem MvPolynomial.bijective_of_forall_sub_eq {k : Type*} [Field k] [Infinite k] {d : ℕ}
    (Θ : MvPolynomial (Fin d) k →ₐ[k] MvPolynomial (Fin d) k)
    (h : ∀ a c c', (∀ b, a < b → c b = c' b) →
      eval c (Θ (X a)) - c a = eval c' (Θ (X a)) - c' a) : Function.Bijective Θ := by
  suffices hX : ∀ (n : ℕ) (a : Fin d), d - a ≤ n → X a ∈ Θ.range by
    have hs : Function.Surjective Θ := by
      rw [← AlgHom.range_eq_top, eq_top_iff, ← MvPolynomial.adjoin_range_X, Algebra.adjoin_le_iff]
      rintro _ ⟨a, rfl⟩
      exact hX _ a le_rfl
    exact ⟨FDComod.injective_of_surjective_endomorphism Θ.toRingHom hs, hs⟩
  intro n
  induction n with
  | zero => exact fun a ha => absurd ha (by omega)
  | succ n ih =>
    intro a ha
    let q : Fin d → MvPolynomial (Fin d) k := fun b => if a < b then X b else 0
    have hq : ∀ b, q b ∈ Θ.range := fun b => by
      by_cases hb : a < b
      · simp only [q, if_pos hb]
        exact ih b (by have := Fin.lt_def.1 hb; omega)
      · simp only [q, if_neg hb]
        exact zero_mem _
    have hmem : aeval q (Θ (X a)) ∈ Θ.range := by
      have h1 : Algebra.adjoin k (Set.range q) ≤ Θ.range :=
        Algebra.adjoin_le (by rintro _ ⟨b, rfl⟩; exact hq b)
      refine h1 ?_
      rw [Algebra.adjoin_range_eq_range_aeval]
      exact ⟨_, rfl⟩
    have e : X a = Θ (X a) - aeval q (Θ (X a)) := by
      refine MvPolynomial.funext fun c => ?_
      have h1 := h a c (fun b => if a < b then c b else 0) fun b hb => (if_pos hb).symm
      have h2 : eval c (aeval q (Θ (X a))) =
          eval (fun b => if a < b then c b else 0) (Θ (X a)) := by
        have h3 : (aeval c).comp (aeval q) =
            (aeval fun b => if a < b then c b else 0 : MvPolynomial (Fin d) k →ₐ[k] k) :=
          MvPolynomial.algHom_ext fun b => by
            simp only [AlgHom.comp_apply, aeval_X, q]
            split_ifs <;> simp
        exact DFunLike.congr_fun h3 (Θ (X a))
      rw [map_sub, h2, eval_X]
      simp only [lt_self_iff_false, if_false, sub_zero] at h1
      linear_combination -h1
    rw [e]
    exact sub_mem ⟨_, rfl⟩ hmem
