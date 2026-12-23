/-
The value of a braid as a trace over its colours.
-/
import Canon.Lemmas.QuantumInvariant.ColouredMarkovTrace
import Canon.Lemmas.ReshetikhinTuraev.LinkingMatrix

/-!
# The value of a braid as a trace over its colours
-/

open scoped Kronecker

namespace QuantumInvariant

open QuantumGroup IsLinkValue

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)
variable {K : Type*} [Field K] (s : Kˣ)
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K)

/-- **The state sum as a trace over the states of given colours.** When the component `k` of
the closure of a braid word is coloured by the single module of highest weight `κ k`, the state
sum is the trace, over the states whose colour in every slot is the weight of the component of
the slot, of the operator of the word followed by `K_{-2ρ}` on every factor. -/
theorem braidValue_eq_trace_colourProj {n : ℕ} {col : ι → I → ℤ}
    {c : Matrix (ι × ι) (ι × ι) K}
    (hG : ∀ a b, ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho)) a b ≠ 0 →
      col a = col b)
    (hc : ∀ p q, c p q ≠ 0 → col p.1 = col q.2 ∧ col p.2 = col q.1)
    (w : List (Fin (n - 1) × Bool)) (κ : ReshetikhinTuraev.Component w → I → ℤ) :
    braidValue C s ρ col c w (fun k μ => if κ k = μ then 1 else 0) =
      (colourProj col (κ ∘ ReshetikhinTuraev.Component.mk w) *
        (powOp (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho))) *
          wordOp c w)).trace := by
  classical
  have hσ : ∀ k, ReshetikhinTuraev.Component.mk w
      (Function.surjInv (ReshetikhinTuraev.Component.mk_surjective w) k) = k :=
    Function.surjInv_eq _
  refine (sum_first_slot_mul_eq_sum_section col hG hc w (fun k μ => if κ k = μ then 1 else 0) _
    hσ).trans ?_
  unfold Matrix.trace
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Matrix.diag_apply, colourProj, Matrix.diagonal_mul]
  by_cases h : (powOp (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho))) *
      wordOp c w : Matrix (Fin n → ι) (Fin n → ι) K) f f = 0
  · rw [h, mul_zero, mul_zero]
  · congr 1
    rw [Finset.prod_ite_zero, Finset.prod_const_one]
    have hiff : (∀ k ∈ Finset.univ, κ k = col (f (Function.surjInv
        (ReshetikhinTuraev.Component.mk_surjective w) k))) ↔
        col ∘ f = κ ∘ ReshetikhinTuraev.Component.mk w := by
      constructor
      · intro h1
        funext j
        rw [Function.comp_apply, Function.comp_apply,
          h1 (ReshetikhinTuraev.Component.mk w j) (Finset.mem_univ _)]
        exact col_eq_of_powOp_mul_wordOp_ne_zero col hG hc w f h j _ (hσ _).symm
      · intro h1 k _
        have h2 := congrFun h1 (Function.surjInv (ReshetikhinTuraev.Component.mk_surjective w) k)
        rw [Function.comp_apply, Function.comp_apply, hσ] at h2
        exact h2.symm
    by_cases h1 : col ∘ f = κ ∘ ReshetikhinTuraev.Component.mk w
    · rw [if_pos h1, if_pos (hiff.2 h1)]
    · rw [if_neg h1, if_neg fun h2 => h1 (hiff.1 h2)]

end QuantumInvariant
