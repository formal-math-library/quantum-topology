/-
A polynomial which spans the homology of an infinite cyclic covering by boundedly many classes.
-/
import Canon.Lemmas.TopologicalTheories.CG.CoverHomology.RationalSpan

/-!
# Spanning the homology of an infinite cyclic covering by boundedly many classes

If any `b + 1` elements of an abelian group are dependent, at most `b` of them span it up to
torsion.  So in an infinite cyclic covering of `Y` with shift finitely generated homology, where
degree one projects to torsion and any `b + 1` classes of degree two of `Y` are dependent, one
polynomial not zero at `1` kills degree one and moves degree two into the translates of at most
`b` classes.

## Main results

* `FarTopology.CG.exists_rationalSpan`: dependence bounds the rational span.
* `FarTopology.CG.exists_spanPolynomial`: the polynomial.
-/

open CategoryTheory AlgebraicTopology CyclicCovering Polynomial
open scoped Polynomial

noncomputable section

namespace FarTopology.CG

/-- **Dependence bounds the rational span.** -/
theorem exists_rationalSpan {M : Type*} [AddCommGroup M] {b : ℕ}
    (hb : ∀ y : Fin (b + 1) → M, ∃ c : Fin (b + 1) → ℤ, c ≠ 0 ∧ ∑ i, c i • y i = 0) :
    ∃ k ≤ b, ∃ g : Fin k → M,
      ∀ x, ∃ m : ℤ, m ≠ 0 ∧ ∃ a : Fin k → ℤ, m • x = ∑ i, a i • g i := by
  classical
  let P : ℕ → Prop := fun k => ∃ g : Fin k → M, LinearIndependent ℤ g
  have hle : ∀ k, P k → k ≤ b := by
    rintro k ⟨g, hg⟩
    by_contra hk
    push Not at hk
    obtain ⟨c, hc, hsum⟩ := hb (g ∘ Fin.castLE hk)
    exact hc (funext (Fintype.linearIndependent_iff.1
      (hg.comp _ (Fin.castLE_injective hk)) c hsum))
  set k := Nat.findGreatest P b
  obtain ⟨g, hg⟩ : P k := Nat.findGreatest_spec (Nat.zero_le b)
    (⟨Fin.elim0, linearIndependent_empty_type⟩ : P 0)
  refine ⟨k, Nat.findGreatest_le b, g, fun x => ?_⟩
  by_cases h : LinearIndependent ℤ (Fin.snoc g x : Fin (k + 1) → M)
  · exact absurd (Nat.le_findGreatest (hle _ ⟨_, h⟩) ⟨_, h⟩) (Nat.lt_succ_self k).not_ge
  · obtain ⟨c, hc, i, hi⟩ := Fintype.not_linearIndependent_iff.1 h
    simp only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last] at hc
    refine ⟨c (Fin.last k), fun h0 => hi ?_, fun i => -c i.castSucc, ?_⟩
    · rw [h0, zero_smul, add_zero] at hc
      induction i using Fin.lastCases with
      | last => exact h0
      | cast i => exact Fintype.linearIndependent_iff.1 hg (fun i => c i.castSucc) hc i
    · simp only [neg_smul, Finset.sum_neg_distrib]
      exact eq_neg_of_add_eq_zero_right hc

variable {E Y : Type} [TopologicalSpace E] [TopologicalSpace Y] [AddAction ℤ E] {q : E → Y}
  (hq : IsAddQuotientCoveringMap q ℤ)

/-- **The polynomial.**  If the images of the classes of degree one are torsion and any `b + 1`
classes of degree two of the base are dependent, a polynomial which is not zero at `1` kills
degree one and moves degree two into the translates of at most `b` classes. -/
theorem exists_spanPolynomial
    (hfg : ∀ k, (⊤ : AddSubgroup (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of E))).IsShiftFG (shiftHom (deck hq 1) k))
    (h₁ : ∀ x : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
        (TopCat.of E), ∃ m : ℤ, m ≠ 0 ∧ m • (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom (proj hq))).hom x = 0)
    {b : ℕ} (h₂ : ∀ y : Fin (b + 1) → ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of Y),
      ∃ c : Fin (b + 1) → ℤ, c ≠ 0 ∧ ∑ i, c i • y i = 0) :
    ∃ F : ℤ[X], F.eval 1 ≠ 0 ∧ ∃ k ≤ b, ∃ c : Fin k →
        ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj (TopCat.of E),
      (∀ x, aeval (shiftHom (deck hq 1) 1) F x = 0) ∧
      ∀ x, aeval (shiftHom (deck hq 1) 2) F x ∈ translateSpan hq c := by
  obtain ⟨k, hk, g, hg⟩ := exists_rationalSpan h₂
  obtain ⟨P₁, hP₁, hP₁'⟩ := exists_kill_of_isTorsion_proj hq hfg h₁
  obtain ⟨P₂, c, hP₂, hP₂'⟩ := exists_translateSpan_of_rational hq hfg h₁ g hg
  refine ⟨P₁ * P₂, by rw [Polynomial.eval_mul]; exact mul_ne_zero hP₁ hP₂, k, hk, c,
    fun x => ?_, fun x => ?_⟩
  · rw [map_mul]
    exact hP₁' _
  · rw [mul_comm, map_mul]
    exact hP₂' _

end FarTopology.CG

end
