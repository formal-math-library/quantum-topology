import Canon.Other.Proofs.FiniteType.KZMonodromy
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Half-turns and exchanges

Along a half-turn the points stay distinct and move smoothly, so the coefficients of the
Knizhnik–Zamolodchikov connection are continuous; the exchange of two places is an involution.
-/

noncomputable section

open scoped TensorProduct
open Complex Set Function

namespace Canon.FiniteType.KZ

variable {n : ℕ}

/-- The points of a half-turn stay distinct. -/
theorem halfTurn_injective (i : Fin (n - 1)) (s : ℝ) : Injective (halfTurn (n := n) i s) := by
  have he : ‖exp ((Real.pi : ℂ) * s * I)‖ = 1 := by
    rw [← ofReal_mul]; exact norm_exp_ofReal_mul_I _
  have far : ∀ (e : ℂ) (k : Fin n), ‖e‖ = 1 → k ≠ BraidGroup.left i → k ≠ BraidGroup.right i →
      (i : ℂ) + 1 / 2 + e / 2 ≠ (k : ℂ) := by
    intro e k he hl hr h
    have h' : e = ((2 * ((k : ℕ) : ℝ) - 2 * ((i : ℕ) : ℝ) - 1 : ℝ) : ℂ) := by
      push_cast; linear_combination 2 * h
    rw [h', norm_real, Real.norm_eq_abs, abs_eq zero_le_one] at he
    rcases he with he | he
    · exact hr (Fin.ext (by simp [BraidGroup.right]; exact_mod_cast (by linarith :
        ((k : ℕ) : ℝ) = ((i : ℕ) : ℝ) + 1)))
    · exact hl (Fin.ext (by simp [BraidGroup.left]; exact_mod_cast (by linarith :
        ((k : ℕ) : ℝ) = ((i : ℕ) : ℝ))))
  intro a b h
  have hne : BraidGroup.right i ≠ BraidGroup.left i := by
    simp [BraidGroup.left, BraidGroup.right, Fin.ext_iff]
  by_cases a₁ : a = BraidGroup.left i <;> by_cases a₂ : a = BraidGroup.right i <;>
    by_cases b₁ : b = BraidGroup.left i <;> by_cases b₂ : b = BraidGroup.right i <;>
    simp only [halfTurn, a₁, a₂, b₁, b₂, hne, if_true, if_false] at h
  all_goals first
    | exact a₁.trans b₁.symm
    | exact a₂.trans b₂.symm
    | exact absurd (by linear_combination h) (exp_ne_zero ((Real.pi : ℂ) * s * I))
    | exact absurd (by linear_combination -h) (exp_ne_zero ((Real.pi : ℂ) * s * I))
    | exact absurd (by linear_combination h) (far (-exp ((Real.pi : ℂ) * s * I)) b
        (by rw [norm_neg, he]) b₁ b₂)
    | exact absurd h (far _ b he b₁ b₂)
    | exact absurd h.symm (far _ a he a₁ a₂)
    | exact absurd (by linear_combination -h) (far (-exp ((Real.pi : ℂ) * s * I)) a
        (by rw [norm_neg, he]) a₁ a₂)
    | exact Fin.ext (by exact_mod_cast h)

/-- The velocity of a point of the half-turn. -/
theorem hasDerivAt_halfTurn (i : Fin (n - 1)) (k : Fin n) (s : ℝ) :
    HasDerivAt (fun u => halfTurn i u k)
      (if k = BraidGroup.left i then -(exp (Real.pi * s * I) * (Real.pi * I)) / 2
        else if k = BraidGroup.right i then exp (Real.pi * s * I) * (Real.pi * I) / 2
        else 0) s := by
  have d := (((hasDerivAt_id s).ofReal_comp.const_mul (Real.pi : ℂ)).mul_const I).cexp
  simp only [id] at d
  simp only [halfTurn]
  split_ifs
  · exact ((d.div_const 2).const_sub _).congr_deriv (by simp [neg_div])
  · exact ((d.div_const 2).const_add _).congr_deriv (by simp)
  · exact hasDerivAt_const s _

/-- The logarithmic velocity of a pair of points along a half-turn is continuous. -/
theorem continuousOn_logVelocity_halfTurn (i : Fin (n - 1)) {a b : Fin n} (h : a ≠ b) :
    ContinuousOn (fun s => derivWithin (fun u => halfTurn i u a - halfTurn i u b) (Icc 0 1) s /
      (halfTurn i s a - halfTurn i s b)) (Icc 0 1) := by
  have hc : ∀ k, Continuous fun s => halfTurn i s k := fun k =>
    continuous_iff_continuousAt.2 fun s => (hasDerivAt_halfTurn i k s).continuousAt
  have hd : ∀ k, Continuous fun s : ℝ =>
      if k = BraidGroup.left i then -(exp (Real.pi * s * I) * (Real.pi * I)) / 2
      else if k = BraidGroup.right i then exp (Real.pi * s * I) * (Real.pi * I) / 2
      else 0 := fun k => by split_ifs <;> fun_prop
  refine (((hd a).sub (hd b)).div ((hc a).sub (hc b)) fun s => sub_ne_zero.2
    ((halfTurn_injective i s).ne h)).continuousOn.congr fun s hs => ?_
  rw [((hasDerivAt_halfTurn i a s).fun_sub (hasDerivAt_halfTurn i b s)).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc_zero_one s hs)]
  rfl

/-- Exchanging two places twice is the identity. -/
theorem exchange_mul_exchange {V : Type*} [AddCommGroup V] [Module ℂ V] (i : Fin (n - 1)) :
    exchange V i * exchange V i = (1 : Module.End ℂ (⨂[ℂ] _ : Fin n, V)) := by
  rw [exchange, ← pairMap_mul, show (TensorProduct.comm ℂ V V).toLinearMap *
    (TensorProduct.comm ℂ V V).toLinearMap = 1 from TensorProduct.ext' fun x y => rfl, pairMap_one]

end Canon.FiniteType.KZ
