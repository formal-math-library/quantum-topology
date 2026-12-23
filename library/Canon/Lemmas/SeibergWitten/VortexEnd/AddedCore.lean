/-
Sheets of a curve together with copies of the core of the tube.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.Hessian

/-!
# Sheets and the core

## Main results

* `SeibergWitten.VortexEnd.IsSheets.exists_core`: the sheets of a curve remain sheets if some copies
  of the core of the tube are added.
-/

open Polynomial

namespace SeibergWitten.VortexEnd

/-- **Copies of the core** are sheets, too. -/
theorem IsSheets.exists_core {τ φ S : ℝ} {k n m : ℕ} {a : Fin n → ℂ → ℂ} (ha : IsSheets τ φ S a)
    (hm : k + n = m) : ∃ a' : Fin m → ℂ → ℂ, IsSheets τ φ S a' ∧
      (∀ b, sheetPolynomial 1 a' b = X ^ k * ∏ j, (X - C (a j b))) ∧
      ∀ μ, HasRate μ S a n → HasRate μ S a' n := by
  obtain ⟨σ, hσ⟩ := ha.exists_apply_add
  obtain ⟨c₀, hc₀, hle⟩ := ha.exists_le
  let E : Fin k ⊕ Fin n ≃ Fin m := finSumFinEquiv.trans (finCongr hm)
  let a' (j : Fin m) : ℂ → ℂ := Sum.elim (fun _ _ => 0) a (E.symm j)
  have hl (l) (b : ℂ) : a' (E (.inl l)) b = 0 := by simp [a']
  have hr (j) : a' (E (.inr j)) = a j := by simp [a']
  refine ⟨a', ⟨E.surjective.forall.2 (Sum.forall.2 ⟨fun l =>
      (differentiableOn_const 0).congr fun b _ => hl l b, fun j => hr j ▸ ha.differentiableOn j⟩),
    ⟨E.permCongr (Equiv.sumCongr 1 σ), E.surjective.forall.2 (Sum.forall.2 ⟨fun l b _ => ?_,
      fun j b hb => ?_⟩)⟩, E.surjective.forall.2 (Sum.forall.2 ⟨fun l => ?_, fun j => ?_⟩),
    min c₀ 1, by positivity, ?_⟩, fun b => ?_, fun μ ⟨Z, B, hZ, h0, h⟩ =>
    ⟨Z.map (Function.Embedding.inr.trans E.toEmbedding), B, by rw [Finset.card_map, hZ], ?_, ?_⟩⟩
  · simp [hl]
  · simp [hr, hσ j b hb]
  · exact tendsto_const_nhds.congr fun b => (hl l b).symm
  · exact hr j ▸ ha.tendsto j
  · refine E.surjective.forall.2 (Sum.forall.2 ⟨fun l j _ b _ => ?_, fun j =>
      E.surjective.forall.2 (Sum.forall.2 ⟨fun l _ b _ => ?_, fun j' hj b hb => ?_⟩)⟩)
    · rw [hl, norm_zero, mul_zero]
      exact norm_nonneg _
    · rw [hl, sub_zero]
      exact mul_le_of_le_one_left (norm_nonneg _) (min_le_right _ _)
    · rw [hr, hr]
      exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)).trans
        (hle j j' (fun h => hj (congrArg (fun j => E (.inr j)) h)) b hb)
  · rw [sheetPolynomial, ← E.prod_comp, Fintype.prod_sum_type]
    simp [hl, hr]
  · refine E.surjective.forall.2 (Sum.forall.2 ⟨fun l _ b _ => hl l b, fun j hj b hb => ?_⟩)
    rw [hr]
    exact h0 j (fun h1 => hj (Finset.mem_map_of_mem _ h1)) b hb
  · intro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hi
    exact (hr j).symm ▸ h j hj

end SeibergWitten.VortexEnd
