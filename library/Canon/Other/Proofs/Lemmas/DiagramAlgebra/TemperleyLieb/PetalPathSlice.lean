import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.PetalPaths

/-!
# Paths through a first petal of given colours

The paths from `0` to `0` along a row of one more petal that leave the first petal, of colour
`j / 2`, in the colour `j` are as many as the multiplicity of `j` in the rows of the other petals
adds up to: read from the far end, they are the paths from `0` to `j`.

## Main results

* `Canon.TL.sum_petalMultiplicity_eq_card_slice`
-/

noncomputable section

open Finset

namespace Canon.TL

/-- A truncated Clebsch–Gordan coefficient does not see the order of its ends. -/
lemma truncatedCG_swap_ends (k a b c : ℕ) : truncatedCG k a b c = truncatedCG k c b a := by
  unfold truncatedCG
  split_ifs <;> omega

/-- The colourings of `g + 1` petals with paths from `0` to `0` along their bundles whose first
petal has the colour `j / 2` and ends in `j`. -/
def slicePaths (k m g j : ℕ) :
    Finset ((Fin (g + 1) → Fin m) × (Fin (2 * (g + 1) + 1) → Fin (k + 1))) :=
  univ.filter fun x =>
    x.2 ∈ colourPaths k (fun t : Fin (2 * (g + 1)) => (x.1 ⟨(t : ℕ) / 2, by omega⟩ : ℕ)) 0 ∧
      (x.1 0 : ℕ) = j / 2 ∧ (x.2 ⟨2, by omega⟩ : ℕ) = j

/-- The paths through a first petal, counted by the other petals read backwards. -/
theorem sum_petalMultiplicity_eq_card_slice {k m g j : ℕ} (hj : Even j) (hjk : j ≤ k)
    (hjm : j / 2 < m) :
    ∑ a : Fin g → Fin m, petalMultiplicity k
        (fun i => (a i : ℕ)) j = (slicePaths k m g j).card := by
  obtain ⟨i₀, rfl⟩ := hj
  simp only [petalMultiplicity_eq_card_colourPaths _ hjk]
  rw [← card_sigma]
  refine card_bij'
    (fun y _ => (fun i => if h : (i : ℕ) = 0 then ⟨(i₀ + i₀) / 2, hjm⟩ else y.1 ⟨g - i, by omega⟩,
      fun t => if h : (t : ℕ) ≤ 1 then ⟨(t : ℕ) * ((i₀ + i₀) / 2), by
          have := Nat.le_one_iff_eq_zero_or_eq_one.1 h
          rcases this with h | h <;> rw [h] <;> omega⟩
        else y.2 ⟨2 * g + 2 - t, by omega⟩))
    (fun x _ => ⟨fun i => x.1 ⟨g - i, by omega⟩, fun t => x.2 ⟨2 * g + 2 - t, by omega⟩⟩) ?_ ?_ ?_ ?_
  · rintro ⟨a, q⟩ hq
    simp only [mem_sigma, mem_univ, true_and, colourPaths, mem_filter] at hq
    obtain ⟨h₀, hl, hs⟩ := hq
    simp only [slicePaths, colourPaths, mem_filter, mem_univ, true_and, Fin.val_zero,
      Fin.val_last, Fin.val_castSucc, Fin.val_succ]
    refine ⟨⟨by simp, ?_, fun t => ?_⟩, by simp, ?_⟩
    · rw [dif_neg (by omega)]
      simpa [show 2 * g + 2 - 2 * (g + 1) = 0 by omega] using h₀
    · obtain ⟨t, ht⟩ := t
      rcases t with - | - | t
      · simp [truncatedCG]
        omega
      · simp
        rw [show ((q ⟨2 * g, by omega⟩ : Fin (k + 1)) : ℕ) = i₀ + i₀ from hl]
        unfold truncatedCG
        rw [if_pos]
        omega
      · simp only [dif_neg (show ¬(t + 1 + 1) / 2 = 0 by
            omega), dif_neg (show ¬t + 1 + 1 ≤ 1 by omega),
          dif_neg (show ¬t + 1 + 1 + 1 ≤ 1 by omega)]
        have := hs ⟨2 * g - 1 - t, by omega⟩
        rw [truncatedCG_swap_ends] at this
        simp only [Fin.castSucc_mk, Fin.succ_mk] at this
        simp only [show g - (t + 1 + 1) / 2 = (2 * g - 1 - t) / 2 by omega,
          show 2 * g + 2 - (t + 1 + 1) = 2 * g - 1 - t + 1 by omega,
          show 2 * g + 2 - (t + 1 + 1 + 1) = 2 * g - 1 - t by omega]
        exact this
    · rw [dif_neg (by omega)]
      rw [← hl]
      exact congrArg (fun i => (q i : ℕ)) (Fin.ext (by simp))
  · rintro ⟨a, p⟩ hp
    simp only [slicePaths, colourPaths, mem_filter, mem_univ, true_and] at hp
    obtain ⟨⟨h₀, hl, hs⟩, ha, h2⟩ := hp
    simp only [mem_sigma, mem_univ, true_and, colourPaths, mem_filter, Fin.val_zero, Fin.val_last]
    refine ⟨by simpa [show Fin.last (2 * (g + 1)) = (⟨2 * g + 2, by omega⟩ :
      Fin (2 * (g + 1) + 1)) from Fin.ext (by simp; omega)] using hl, ?_, fun t => ?_⟩
    · simpa [show 2 * g + 2 - 2 * g = 2 by omega] using h2
    · obtain ⟨t, ht⟩ := t
      have := hs ⟨2 * g + 1 - t, by omega⟩
      rw [truncatedCG_swap_ends] at this
      simp only [Fin.castSucc_mk, Fin.succ_mk, show (2 * g + 1 - t) / 2 = g - t / 2 by omega,
        show 2 * g + 1 - t + 1 = 2 * g + 2 - t by omega] at this
      simpa [show 2 * g + 2 - (t + 1) = 2 * g + 1 - t by omega] using this
  · rintro ⟨a, q⟩ -
    refine Sigma.ext (funext fun i => ?_) (heq_of_eq (funext fun t => ?_))
    · simp only [dif_neg (show ¬g - (i : ℕ) = 0 by omega),
        show g - (g - (i : ℕ)) = i by omega]
    · simp only [dif_neg (show ¬2 * g + 2 - (t : ℕ) ≤ 1 by omega),
        show 2 * g + 2 - (2 * g + 2 - (t : ℕ)) = t by omega]
  · rintro ⟨a, p⟩ hp
    simp only [slicePaths, colourPaths, mem_filter, mem_univ, true_and] at hp
    obtain ⟨⟨h₀, hl, hs⟩, ha, h2⟩ := hp
    refine Prod.ext (funext fun i => ?_) (funext fun t => ?_) <;> simp only
    · split_ifs with h
      · refine Fin.ext ?_
        rw [show i = 0 from Fin.ext h]
        exact ha.symm
      · exact congrArg a (Fin.ext (by omega : g - (g - (i : ℕ)) = i))
    · split_ifs with h
      · refine Fin.ext ?_
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h with h' | h'
        · obtain rfl : t = 0 := Fin.ext h'
          simp [h₀]
        · have := hs ⟨0, by omega⟩
          simp only [Fin.castSucc_mk, Fin.succ_mk, truncatedCG] at this
          have et : p t = p ⟨1, by omega⟩ := congrArg p (Fin.ext h')
          have e : ((⟨0, by omega⟩ : Fin (2 * (g + 1) + 1))) = 0 := rfl
          simp only [e, h₀] at this
          have e' : (⟨0 / 2, by omega⟩ : Fin (g + 1)) = 0 := rfl
          rw [e', ha] at this
          split_ifs at this with hc
          simp [et, h'] at hc ⊢
          omega
      · exact congrArg p (Fin.ext (by omega : 2 * g + 2 - (2 * g + 2 - (t : ℕ)) = t))

end Canon.TL

end
