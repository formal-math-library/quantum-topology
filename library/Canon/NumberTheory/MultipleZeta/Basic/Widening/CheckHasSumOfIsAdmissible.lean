import Canon.NumberTheory.MultipleZeta.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum

noncomputable section

namespace MultipleZeta

/-- At an admissible index `s = (s₁, …, s_k)` (non-empty, every entry `≥ 1`, last entry `≥ 2`)
the series `∑_{0 < n₁ < ⋯ < n_k} n₁^{-s₁} ⋯ n_k^{-s_k}`, summed over the order embeddings
`Fin k ↪o ℕ+`, converges and has sum `multipleZeta s`. The proof bounds each term by
`∏ᵢ nᵢ^{-(1 + 1/k)}`, a product of convergent `p`-series.
Catalogue: qt-def-multiple-zeta-values. -/
theorem hasSum_of_isAdmissible (s : List ℕ) (hs : IsAdmissible s) :
    HasSum (fun n : Fin s.length ↪o ℕ+ => ∏ i, (((n i : ℕ) : ℝ) ^ s[i])⁻¹) (multipleZeta s) := by
  obtain ⟨hlen, hpos, hlast⟩ := hs
  have hpi : ∀ g : ℕ+ → ℝ, 0 ≤ g → Summable g → ∀ k : ℕ,
      Summable (fun f : Fin k → ℕ+ => ∏ i, g (f i)) := by
    intro g hg0 hg k
    induction k with
    | zero => exact Summable.of_finite
    | succ k ih =>
      have h2 := hg.mul_of_nonneg ih hg0 (fun f => Finset.prod_nonneg fun i _ => hg0 (f i))
      rw [← (Fin.consEquiv fun _ : Fin (k + 1) => ℕ+).summable_iff]
      refine h2.congr fun p => ?_
      simp [Fin.prod_univ_succ]
  have hk0 : (0 : ℝ) < s.length := by exact_mod_cast hlen
  have hδ0 : (0 : ℝ) ≤ 1 / s.length := by positivity
  have hgs : Summable (fun m : ℕ+ => (((m : ℕ) : ℝ) ^ (1 + 1 / (s.length : ℝ)))⁻¹) :=
    (Real.summable_nat_rpow_inv.2 (lt_add_of_pos_right 1 (by positivity))).comp_injective
      PNat.coe_injective
  have hG := (hpi _ (fun m => by positivity) hgs s.length).comp_injective
    (DFunLike.coe_injective : Function.Injective fun n : Fin s.length ↪o ℕ+ => (n : Fin _ → ℕ+))
  let l : Fin s.length := ⟨s.length - 1, by omega⟩
  have hl : 2 ≤ s[l] := by
    apply hlast
    simp [l, List.getLast?_eq_getElem?]
  have hF : Summable (fun n : Fin s.length ↪o ℕ+ => ∏ i, (((n i : ℕ) : ℝ) ^ s[i])⁻¹) := by
    refine hG.of_nonneg_of_le (fun n => Finset.prod_nonneg fun i _ => by positivity) fun n => ?_
    simp only [Function.comp_apply]
    rw [Finset.prod_inv_distrib, Finset.prod_inv_distrib]
    have hx : ∀ i, (0 : ℝ) < ((n i : ℕ) : ℝ) := fun i => by exact_mod_cast (n i).pos
    have hx1 : ∀ i, (1 : ℝ) ≤ ((n i : ℕ) : ℝ) := fun i => Nat.one_le_cast.2 (n i).pos
    have hmono : ∀ i, ((n i : ℕ) : ℝ) ≤ ((n l : ℕ) : ℝ) := fun i => by
      have hil : i ≤ l := by
        rw [Fin.le_iff_val_le_val]
        have := i.isLt
        simp only [l]
        omega
      exact_mod_cast n.monotone hil
    have hite : ∀ i, ((n i : ℕ) : ℝ) ^ (1 + if i = l then 1 else 0)
        = ((n i : ℕ) : ℝ) * if i = l then ((n i : ℕ) : ℝ) else 1 := by
      intro i
      split_ifs <;> ring
    apply inv_anti₀ (Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (hx i) _)
    calc ∏ i, ((n i : ℕ) : ℝ) ^ (1 + 1 / (s.length : ℝ))
        = (∏ i, ((n i : ℕ) : ℝ)) * ∏ i, ((n i : ℕ) : ℝ) ^ (1 / (s.length : ℝ)) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [Real.rpow_add (hx i), Real.rpow_one]
      _ ≤ (∏ i, ((n i : ℕ) : ℝ)) * ∏ _i : Fin s.length, ((n l : ℕ) : ℝ) ^ (1 / (s.length : ℝ)) :=
          mul_le_mul_of_nonneg_left (Finset.prod_le_prod (fun i _ => by positivity)
            fun i _ => Real.rpow_le_rpow (hx i).le (hmono i) hδ0)
            (Finset.prod_nonneg fun i _ => (hx i).le)
      _ = (∏ i, ((n i : ℕ) : ℝ)) * ((n l : ℕ) : ℝ) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.rpow_natCast,
            ← Real.rpow_mul (hx l).le, one_div_mul_cancel hk0.ne', Real.rpow_one]
      _ = ∏ i, ((n i : ℕ) : ℝ) ^ (1 + if i = l then 1 else 0) := by
          simp only [hite, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ,
            if_true]
      _ ≤ ∏ i, ((n i : ℕ) : ℝ) ^ s[i] := by
          refine Finset.prod_le_prod (fun i _ => by positivity) fun i _ => ?_
          apply pow_le_pow_right₀ (hx1 i)
          split_ifs with h
          · subst h
            exact hl
          · exact hpos _ (List.getElem_mem _)
  exact hF.hasSum

end MultipleZeta

end
