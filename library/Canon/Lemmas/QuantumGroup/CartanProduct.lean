/-
Products of powers of the Cartan elements of a quantum group, and sums of the roots of a word.
-/
import Canon.Lemmas.QuantumGroup.Presentation
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.RootSystem.ReducedWord
import Canon.Lemmas.RootSystem.LongestLength
import Canon.Lemmas.RootSystem.WordRootOrder
import Canon.Lemmas.QuantumInvariant.WeightForm
import Canon.QuantumInvariant.WeightForm
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.FinCases

/-!
# Products of Cartan elements and sums of roots of a word

* `Uq.prod_ofFn_K_pow`: the product of the powers `K_{μ_j}^{n_j}` is `K` at `∑ n_j μ_j`.
* `CartanDatum.sum_wordRoot_eq_twoRho`: the roots of a longest reduced word add up to the sum
  `2ρ` of the positive roots.
* The roots of the words `[0]` in type `A₁`, `[0, 1, 0]` in type `A₂` and `[0, 1, 0, 1]` in
  type `B₂`.
-/

namespace QuantumGroup

namespace Uq

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ]
variable {k : Type*} [Field k] {q : kˣ} {C : CartanDatum I} {R : LatticeDatum C Λ}

/-- The product of the powers `K_{μ_j} ^ n_j` of Cartan elements is the Cartan element of
`∑ j, n_j • μ_j`. -/
theorem prod_ofFn_K_pow {m : ℕ} (μ : Fin m → Λ) (n : Fin m → ℕ) :
    (List.ofFn fun j : Fin m => K k q R (μ j) ^ n j).prod = K k q R (∑ j, n j • μ j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.prod_cons, ih, Fin.sum_univ_succ, ← K_nsmul, K_mul_K]

end Uq

namespace CartanDatum

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)

omit [DecidableEq I] in
/-- The roots of a longest reduced word add up to the sum of the positive roots. -/
theorem sum_wordRoot_eq_twoRho {w : List I} (hw : C.IsLongestWord w) :
    ∑ j, C.wordRoot w j = C.twoRho := by
  have hinj : Function.Injective fun r : Fin w.length => (⇑(C.wordRoot w r) : I → ℤ) :=
    fun r s h => IsReducedWord.wordRoot_injective C hw.1 (DFunLike.coe_injective h)
  have hs : C.positiveRoots =
      ↑(Finset.univ.image fun r : Fin w.length => (⇑(C.wordRoot w r) : I → ℤ)) := by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    exact (IsLongestWord.range_coe_wordRoot C hw).symm
  refine Finsupp.ext fun i => ?_
  rw [C.twoRho_apply_of_positiveRoots_eq hs, Finset.sum_image fun r _ s _ h => hinj h,
    Finsupp.finsetSum_apply]

end CartanDatum

namespace CartanDatum

open Finsupp RankTwo

/-- The root of the word `[0]` in rank one is the simple root. -/
theorem wordRoot_singleton (C : CartanDatum (Fin 1)) (j : Fin [(0 : Fin 1)].length) :
    C.wordRoot [0] j = single 0 1 := by
  fin_cases j
  exact C.wordRoot_zero 0 []

/-- The roots of the word `[0, 1, 0]` in type `A₂` are `α_0`, `α_0 + α_1`, `α_1`. -/
theorem typeA2_wordRoot :
    (typeA 2).wordRoot [0, 1, 0] (0 : Fin 3) = single 0 1 ∧
      (typeA 2).wordRoot [0, 1, 0] (1 : Fin 3) = single 0 1 + single 1 1 ∧
      (typeA 2).wordRoot [0, 1, 0] (2 : Fin 3) = single 1 1 := by
  refine ⟨(typeA 2).wordRoot_zero 0 [1, 0], ?_, ?_⟩
  · have h := wordProd_single_one (typeA 2) [0]
    have e : evalWord (typeA 2) [0] (0, 1) = (1, 1) := by decide
    rw [e] at h
    exact h
  · have h := wordProd_single_zero (typeA 2) [0, 1]
    have e : evalWord (typeA 2) [0, 1] (1, 0) = (0, 1) := by decide
    rw [e] at h
    exact h.trans (by simp)

/-- The roots of the word `[0, 1, 0, 1]` in type `B₂`, with `α_0` short, are `α_0`,
`2α_0 + α_1`, `α_0 + α_1`, `α_1`. -/
theorem typeB2_wordRoot :
    typeB2.wordRoot [0, 1, 0, 1] (0 : Fin 4) = single 0 1 ∧
      typeB2.wordRoot [0, 1, 0, 1] (1 : Fin 4) = single 0 2 + single 1 1 ∧
      typeB2.wordRoot [0, 1, 0, 1] (2 : Fin 4) = single 0 1 + single 1 1 ∧
      typeB2.wordRoot [0, 1, 0, 1] (3 : Fin 4) = single 1 1 := by
  refine ⟨typeB2.wordRoot_zero 0 [1, 0, 1], ?_, ?_, ?_⟩
  · have h := wordProd_single_one typeB2 [0]
    have e : evalWord typeB2 [0] (0, 1) = (2, 1) := by decide
    rw [e] at h
    exact h
  · have h := wordProd_single_zero typeB2 [0, 1]
    have e : evalWord typeB2 [0, 1] (1, 0) = (1, 1) := by decide
    rw [e] at h
    exact h
  · have h := wordProd_single_one typeB2 [0, 1, 0]
    have e : evalWord typeB2 [0, 1, 0] (0, 1) = (0, 1) := by decide
    rw [e] at h
    exact h.trans (by simp)

end CartanDatum

end QuantumGroup
