import Canon.Lemmas.Braid.Cable.Split
import Canon.Lemmas.Soergel.Singular.NonExact
import Canon.Lemmas.Soergel.Singular.Split.Transfer

/-!
# Every letter is modelled by its cable

A crossing of colours `a` and `b` is modelled by its cable if a crossing of colours one is and the
composites of two crossings retract onto the crossing of the joined strands: one strand is split
off the second while its colour is at least two, and then off the first.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `Soergel.Singular.Split.isCableModel_letter`: every letter, from the two steps and colours one.
-/

noncomputable section

namespace Soergel.Singular.Split

open GradedBimoduleComplex Braid Braid.BraidGroup

variable {n : ℕ} (μ : Fin n → ℕ) (j : Fin (n - 1))

/-- The colours themselves, at the crossing. -/
theorem pairAt_self {a b : ℕ} (ha : μ (lo n j) = a) (hb : μ (hi n j) = b) : PairAt μ j μ a b :=
  ⟨ha, hb, fun _ _ _ => rfl⟩

/-- The second strand split gives three blocks. -/
theorem tripleAt_splitSlot_hi {x y : ℕ} :
    TripleAt μ j (splitSlot μ (hi n j) x y) (μ (lo n j)) x y where
  fst z hz := splitSlot_of_lt μ x y (show z.val < (hi n j).val by simp [hi, hz]) hz.symm
  snd z hz := splitSlot_fst μ x y hz
  thd z hz := splitSlot_snd μ x y (show z.val = (hi n j).val + 1 by simp [hi, hz])
  outer z hz := by
    rcases hz with h | h
    · refine splitSlot_of_lt μ x y (show z.val < (hi n j).val by simp only [hi]; omega) ?_
      rw [val_outerSlot, if_pos (by omega)]
    · refine splitSlot_of_gt μ x y (show (hi n j).val + 1 < z.val by simp only [hi]; omega) ?_
      rw [val_outerSlot, if_neg (by omega)]
      omega

/-- The first strand split gives three blocks. -/
theorem tripleAt_splitSlot_lo {x y : ℕ} :
    TripleAt μ j (splitSlot μ (lo n j) x y) x y (μ (hi n j)) where
  fst z hz := splitSlot_fst μ x y hz
  snd z hz := splitSlot_snd μ x y hz
  thd z hz := splitSlot_of_gt μ x y (show (lo n j).val + 1 < z.val by simp only [lo]; omega)
    (show (hi n j).val + 1 = z.val by simp only [hi]; omega)
  outer z hz := by
    rcases hz with h | h
    · refine splitSlot_of_lt μ x y (show z.val < (lo n j).val from h) ?_
      rw [val_outerSlot, if_pos (by omega)]
    · refine splitSlot_of_gt μ x y (show (lo n j).val + 1 < z.val by simp only [lo]; omega) ?_
      rw [val_outerSlot, if_neg (by omega)]
      omega

variable {μ}

/-- Split sizes of at least one. -/
theorem one_le_splitSlot (hμ : ∀ s, 1 ≤ μ s) (p : Fin n) {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (z : Fin (n + 1)) : 1 ≤ splitSlot μ p x y z := by
  rw [splitSlot]
  split_ifs
  exacts [hx, hy, hμ _]

variable (k : Type) [Field k]

/-- The complex of one letter is that of the letter. -/
theorem htpyEquiv_braidComplex_singleton (μ : Fin n → ℕ) (e : Bool) :
    HtpyEquiv (braidComplex k μ [(j, e)]) (letterComplex μ j k e) :=
  HtpyEquiv.rightUnit _

/-- The complex of two letters is their tensor product. -/
theorem htpyEquiv_braidComplex_pair (μ : Fin n → ℕ) (j' : Fin (n - 1)) (e : Bool) :
    HtpyEquiv (braidComplex k μ [(j, e), (j', e)])
      ((letterComplex μ j k e).tensor (letterComplex (μ ∘ adjSwap n j) j' k e)) :=
  (HtpyEquiv.refl _).tensor (HtpyEquiv.rightUnit _)

/-- **A letter whose second strand is split.** -/
theorem isCableModel_split_hi {x y : ℕ} (hxy : μ (hi n j) = x + y) {N : ℕ} (hN : ∑ a, μ a = N)
    (e : Bool)
    (hret : IsStrictRetract (targetHi k e (μ (lo n j)) x y) (sourceHi k e (μ (lo n j)) x y))
    (hN' : ∑ z, splitSlot μ (hi n j) x y z = N)
    (h : IsCableModel k (splitSlot μ (hi n j) x y) hN' [liftLetter (j, e), raiseLetter (j, e)]) :
    IsCableModel k μ hN [(j, e)] := by
  have hblk := cableBlock_splitSlot μ hxy hN hN'
  have hend : ∀ t, (lo n j).predAbove
      (cableBlock (endColours [liftLetter (j, e), raiseLetter (j, e)] (splitSlot μ (hi n j) x y))
        (sum_endColours _ hN' _) t) =
      cableBlock (endColours [(j, e)] μ) (sum_endColours μ hN _) t := fun t => by
    have hxy' : endColours [(j, e)] μ (lo n j) = x + y := (colour_swap_lo μ j).trans hxy
    rw [Soergel.cableBlock_congr (endColours_split_hi μ j e x y) _
      ((sum_splitSlot _ hxy').trans (sum_endColours μ hN _))]
    exact cableBlock_splitSlot _ hxy' _ _ t
  refine isCableModel_of_retract k hblk (hM' := sum_endColours _ hN' _) hend
    (cableBraid_split_hi μ j (!e) hxy hN hN') h ?_
    (not_exact_braidComplex_singleton_tensor k μ hN j e)
  refine (isHtpyRetract_hi k (pairAt_self μ j rfl hxy) (tripleAt_splitSlot_hi μ j) e
    (liftLetter (j, e)).1 (raiseLetter (j, e)).1 rfl rfl hret (joinsSnd_predAbove j)
    (joinsFst_predAbove j) (mergeVar_family k hblk) (mergeVar_family k hend)).htpy_trans ?_ ?_
  · exact (htpyEquiv_braidComplex_singleton j k μ e).symm.tensor (HtpyEquiv.refl _)
  · exact ((htpyEquiv_braidComplex_pair _ k _ _ e).symm).restrictLeft _ _

/-- **A letter whose first strand is split.** -/
theorem isCableModel_split_lo {x y : ℕ} (hxy : μ (lo n j) = x + y) {N : ℕ} (hN : ∑ a, μ a = N)
    (e : Bool)
    (hret : IsStrictRetract (targetLo k e x y (μ (hi n j))) (sourceLo k e x y (μ (hi n j))))
    (hN' : ∑ z, splitSlot μ (lo n j) x y z = N)
    (h : IsCableModel k (splitSlot μ (lo n j) x y) hN' [raiseLetter (j, e), liftLetter (j, e)]) :
    IsCableModel k μ hN [(j, e)] := by
  have hblk := cableBlock_splitSlot μ hxy hN hN'
  have hend : ∀ t, (hi n j).predAbove
      (cableBlock (endColours [raiseLetter (j, e), liftLetter (j, e)] (splitSlot μ (lo n j) x y))
        (sum_endColours _ hN' _) t) =
      cableBlock (endColours [(j, e)] μ) (sum_endColours μ hN _) t := fun t => by
    have hxy' : endColours [(j, e)] μ (hi n j) = x + y := (colour_swap_hi μ j).trans hxy
    rw [Soergel.cableBlock_congr (endColours_split_lo μ j e x y) _
      ((sum_splitSlot _ hxy').trans (sum_endColours μ hN _))]
    exact cableBlock_splitSlot _ hxy' _ _ t
  refine isCableModel_of_retract k hblk (hM' := sum_endColours _ hN' _) hend
    (cableBraid_split_lo μ j (!e) hxy hN hN') h ?_
    (not_exact_braidComplex_singleton_tensor k μ hN j e)
  refine (isHtpyRetract_lo k (pairAt_self μ j hxy rfl) (tripleAt_splitSlot_lo μ j) e
    (raiseLetter (j, e)).1 (liftLetter (j, e)).1 rfl rfl hret (joinsFst_predAbove j)
    (joinsSnd_predAbove j) (mergeVar_family k hblk) (mergeVar_family k hend)).htpy_trans ?_ ?_
  · exact (htpyEquiv_braidComplex_singleton j k μ e).symm.tensor (HtpyEquiv.refl _)
  · exact ((htpyEquiv_braidComplex_pair _ k _ _ e).symm).restrictLeft _ _

/-- **Every letter is modelled by its cable**, given that for colours one and the two steps. -/
theorem isCableModel_letter
    (hbase : ∀ (m : ℕ) (κ : Fin m → ℕ) (i : Fin (m - 1)) (e : Bool), (∀ s, 1 ≤ κ s) →
      κ (lo m i) = 1 → κ (hi m i) = 1 → ∀ (N : ℕ) (hN : ∑ a, κ a = N),
        IsCableModel k κ hN [(i, e)])
    (hhi : ∀ e a c, 1 ≤ a → 1 ≤ c → IsStrictRetract (targetHi k e a c 1) (sourceHi k e a c 1))
    (hlo : ∀ e y, 1 ≤ y → IsStrictRetract (targetLo k e 1 y 1) (sourceLo k e 1 y 1))
    (hμ : ∀ s, 1 ≤ μ s) {N : ℕ} (hN : ∑ a, μ a = N) (e : Bool) :
    IsCableModel k μ hN [(j, e)] := by
  obtain ⟨T, hT⟩ : ∃ T, μ (lo n j) + μ (hi n j) = T := ⟨_, rfl⟩
  induction T using Nat.strong_induction_on generalizing n μ j N with
  | _ T ih => ?_
  rcases Nat.lt_or_ge 1 (μ (hi n j)) with hb | hb
  · have hxy : μ (hi n j) = (μ (hi n j) - 1) + 1 := by omega
    set x := μ (hi n j) - 1
    have hsum : ∑ z, splitSlot μ (hi n j) x 1 z = N := (sum_splitSlot μ hxy).trans hN
    have hν := one_le_splitSlot hμ (hi n j) (show 1 ≤ x by omega) le_rfl
    have H := tripleAt_splitSlot_hi μ j (x := x) (y := 1)
    refine isCableModel_split_hi j k hxy hN e (hhi e _ x (hμ _) (by omega)) hsum ?_
    refine isCableModel_cons k _ hsum _ _ _ ?_ ?_
    · refine ih (μ (lo n j) + x) (by omega) _ hν hsum ?_
      exact congrArg₂ (· + ·) (H.fst _ rfl) (H.snd _ rfl)
    · refine ih (μ (lo n j) + 1) (by omega) _ (fun s => hν _) _ ?_
      exact congrArg₂ (· + ·) ((H.swapFst _ rfl).snd _ rfl) ((H.swapFst _ rfl).thd _ rfl)
  · have hb1 : μ (hi n j) = 1 := le_antisymm hb (hμ _)
    rcases Nat.lt_or_ge 1 (μ (lo n j)) with ha | ha
    · have hxy : μ (lo n j) = 1 + (μ (lo n j) - 1) := by omega
      set y := μ (lo n j) - 1
      have hsum : ∑ z, splitSlot μ (lo n j) 1 y z = N := (sum_splitSlot μ hxy).trans hN
      have hν := one_le_splitSlot hμ (lo n j) le_rfl (show 1 ≤ y by omega)
      have H := tripleAt_splitSlot_lo μ j (x := 1) (y := y)
      refine isCableModel_split_lo j k hxy hN e (by rw [hb1]; exact hlo e y (by omega)) hsum ?_
      refine isCableModel_cons k _ hsum _ _ _ ?_ ?_
      · refine ih (y + 1) (by omega) _ hν hsum ?_
        exact (congrArg₂ (· + ·) (H.snd _ rfl) (H.thd _ rfl)).trans (by rw [hb1])
      · refine ih (1 + 1) (by omega) _ (fun s => hν _) _ ?_
        exact congrArg₂ (· + ·) ((H.swapSnd _ rfl).fst _ rfl)
          (((H.swapSnd _ rfl).snd _ rfl).trans hb1)
    · exact hbase n μ j e hμ (le_antisymm ha (hμ _)) hb1 N hN

end Soergel.Singular.Split
