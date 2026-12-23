import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.PetalCount

/-!
# Multiplicities of a row of petals as numbers of paths

The multiplicity of a colour in a row of petals is the number of paths of colours from `0` to it,
each step of which is a truncated Clebsch–Gordan product with the colour of the next bundle of the
row, every petal giving two bundles.

## Main results

* `Canon.TL.card_colourPaths_succ`: paths one step longer;
* `Canon.TL.petalMultiplicity_eq_card_colourPaths`
-/

noncomputable section

open Finset

namespace Canon.TL

variable {k : ℕ}

/-- The paths of colours from `0` to `c` whose step `t` is a product with the colour `b t`. -/
def colourPaths (k : ℕ) {N : ℕ} (b : Fin N → ℕ) (c : ℕ) :
    Finset (Fin (N + 1) → Fin (k + 1)) :=
  univ.filter fun p => (p 0 : ℕ) = 0 ∧ (p (Fin.last N) : ℕ) = c ∧
    ∀ t : Fin N, truncatedCG k (p t.castSucc) (b t) (p t.succ) = 1

lemma truncatedCG_le_one (k a b c : ℕ) : truncatedCG k a b c ≤ 1 := by
  unfold truncatedCG
  split_ifs <;> simp

lemma card_colourPaths_zero (b : Fin 0 → ℕ) (c : ℕ) :
    (colourPaths k b c).card = if c = 0 then 1 else 0 := by
  split_ifs with h
  · subst h
    rw [card_eq_one]
    refine ⟨fun _ => 0, ?_⟩
    ext p
    simp only [colourPaths, mem_filter, mem_univ, true_and, mem_singleton]
    refine ⟨fun h => funext fun i => ?_, fun h => by subst h; exact ⟨rfl, rfl, fun t => t.elim0⟩⟩
    rw [Subsingleton.elim (α := Fin 1) i 0]
    exact Fin.ext h.1
  · refine card_eq_zero.2 (filter_eq_empty_iff.2 fun p _ hp => h ?_)
    rw [← hp.2.1]
    exact hp.1

/-- Paths one step longer. -/
theorem card_colourPaths_succ {N : ℕ} (b : Fin (N + 1) → ℕ) {c : ℕ} (hc : c ≤ k) :
    (colourPaths k b c).card = ∑ e : Fin (k + 1),
      (colourPaths k (fun t : Fin N => b t.castSucc) e).card *
        truncatedCG k e (b (Fin.last N)) c := by
  rw [card_eq_sum_card_fiberwise (f := fun p => p (Fin.last N).castSucc) (t := univ)
    (fun p _ => mem_univ _)]
  refine sum_congr rfl fun e _ => ?_
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (truncatedCG_le_one k e (b (Fin.last N)) c) with h | h
  · rw [h, mul_zero, card_eq_zero, filter_eq_empty_iff]
    intro p hp hpe
    simp only [colourPaths, mem_filter] at hp
    have := hp.2.2.2 (Fin.last N)
    rw [hpe, Fin.succ_last, hp.2.2.1, h] at this
    exact zero_ne_one this
  · rw [h, mul_one]
    refine card_bij' (fun p _ => fun i => p i.castSucc)
      (fun q _ => Fin.snoc q ⟨c, Nat.lt_succ_of_le hc⟩) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [colourPaths, mem_filter, mem_univ, true_and] at hp ⊢
      refine ⟨hp.1.1, congrArg Fin.val hp.2, fun t => ?_⟩
      have := hp.1.2.2 t.castSucc
      rwa [Fin.succ_castSucc] at this
    · intro q hq
      simp only [colourPaths, mem_filter, mem_univ, true_and] at hq ⊢
      refine ⟨⟨?_, by simp [Fin.snoc_last], fun t => ?_⟩, ?_⟩
      · rw [← Fin.castSucc_zero, Fin.snoc_castSucc]
        exact hq.1
      · induction t using Fin.lastCases with
        | last =>
          rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, hq.2.1]
          exact h
        | cast s =>
          rw [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]
          exact hq.2.2 s
      · rw [Fin.snoc_castSucc]
        exact Fin.ext hq.2.1
    · intro p hp
      simp only [colourPaths, mem_filter, mem_univ, true_and] at hp
      funext i
      induction i using Fin.lastCases with
      | last => rw [Fin.snoc_last]; exact Fin.ext hp.1.2.1.symm
      | cast s => rw [Fin.snoc_castSucc]
    · intro q _
      funext i
      simp [Fin.snoc_castSucc]

/-- The multiplicity in a row of petals is the number of paths along its bundles. -/
theorem petalMultiplicity_eq_card_colourPaths : ∀ {g : ℕ} (a : Fin g → ℕ) {c : ℕ}, c ≤ k →
    petalMultiplicity k a c =
      (colourPaths k (fun t : Fin (2 * g) => a ⟨(t : ℕ) / 2, by omega⟩) c).card
  | 0, a, c, _ => (card_colourPaths_zero _ c).symm
  | g + 1, a, c, hc => by
    rw [petalMultiplicity, card_colourPaths_succ (N := 2 * g + 1) _ hc]
    refine sum_congr rfl fun e _ => ?_
    rw [card_colourPaths_succ (N := 2 * g) _ (Nat.le_of_lt_succ e.isLt)]
    refine congrArg₂ (· * ·) (sum_congr rfl fun d _ => congrArg₂ (· * ·) ?_ ?_) ?_
    · rw [petalMultiplicity_eq_card_colourPaths _ (Nat.le_of_lt_succ d.isLt)]
      rfl
    all_goals
      congr 1
      congr 1
      refine Fin.ext ?_
      simp only [Fin.val_last, Fin.val_castSucc]
      omega

end Canon.TL

end
