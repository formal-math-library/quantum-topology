/-
Virtual integrals of genus zero over the stable maps to the resolved conifold.
-/
import Canon.Lemmas.StatementNotions.GromovWitten.StarSum
import Canon.Lemmas.StatementNotions.GromovWitten.VirtualClass

/-!
# Virtual integrals of genus zero

The invariants of genus zero of the resolved conifold are computed for tori that do not fix the
volume form.

## Main results

* `StatementNotions.GromovWitten.virtualIntegral_genus_zero`: for five families of tori the virtual
  integral is `1 / d ^ 3`, the contribution of the `d`-fold covers of a line.
-/

noncomputable section

open Finset GromovWitten

namespace StatementNotions.GromovWitten

variable {K : Type*} [Field K] [Algebra ℚ K]

/-- The two summands may be exchanged. -/
theorem conifoldSum_swap (t : K) (g d : ℕ) (a b : K) :
    conifoldSum t g d b a = conifoldSum t g d a b := by
  refine finsum_congr fun Γ => ?_
  have hw (σ) : conifoldWeight t b a σ = fun i => conifoldWeight t a b σ (Equiv.swap 1 2 i) := by
    funext i
    rw [conifoldWeight, conifoldWeight]
    split_ifs <;> fin_cases i <;> rfl
  have h0 (σ) : conifoldWeight t b a σ 0 = conifoldWeight t a b σ 0 := congrFun (hw σ) 0
  rw [conifoldTerm, conifoldTerm]
  simp only [h0, hw, vertex_perm]
  simp only [edgeContribution, mul_right_comm _ (lineBundleFactor t b (-1) _)]

/-- **The graph sum of genus zero, where the torus fixes one of the fibres** over the two fixed
points. -/
theorem conifoldSum_genus_zero {t : K} (ht : t ≠ 0) {d : ℕ} (hd : 0 < d) {a b : K}
    (h : a = 0 ∨ b = 0 ∨ a + t = 0 ∨ b + t = 0) : conifoldSum t 0 d a b = 1 / (d : K) ^ 3 := by
  have h0 {t : K} (ht : t ≠ 0) (b : K) : conifoldSum t 0 d 0 b = 1 / (d : K) ^ 3 := by
    rw [← conifoldSum_zero_left hd (b / t)]
    refine finsum_congr fun Γ => ?_
    rw [← conifoldTerm_smul (t := 1) ht, mul_one, mul_zero, mul_div_cancel₀ _ ht]
  obtain rfl | rfl | h | h := h
  · exact h0 ht b
  · rw [conifoldSum_swap, h0 ht]
  · rw [← conifoldSum_exchange, h, h0 (neg_ne_zero.2 ht)]
  · rw [← conifoldSum_exchange, h, conifoldSum_swap, h0 (neg_ne_zero.2 ht)]

/-- **The virtual integral of genus zero** is `1 / d ^ 3` for every torus that fixes the volume form
of the threefold or one of the fibres over the two fixed points. -/
theorem virtualIntegral_genus_zero {d : ℕ} (hd : 0 < d) {t a b : ℂ}
    (h : a = 0 ∨ b = 0 ∨ a + t = 0 ∨ b + t = 0 ∨ t + a + b = 0) :
    virtualIntegral t 0 d a b = 1 / (d : ℂ) ^ 3 := by
  wlog ht : t ≠ 0 generalizing t a b
  · rw [not_not.1 ht, virtualIntegral_zero]
    exact this (.inl rfl) one_ne_zero
  rw [virtualIntegral_eq_conifoldSum ht 0 hd]
  obtain h | h | h | h | h := h
  · exact conifoldSum_genus_zero ht hd (.inl h)
  · exact conifoldSum_genus_zero ht hd (.inr (.inl h))
  · exact conifoldSum_genus_zero ht hd (.inr (.inr (.inl h)))
  · exact conifoldSum_genus_zero ht hd (.inr (.inr (.inr h)))
  · rw [conifoldSum_eq (hasHodgeNumbers_one.mono zero_le_one) hd ht h,
      GopakumarVafa.conifoldNumber_zero]
    simp

end StatementNotions.GromovWitten
