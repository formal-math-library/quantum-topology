import Canon.Other.Proofs.Lemmas.Braid.BlockCable.Group
import Canon.Other.Proofs.Lemmas.Braid.Traced.Labels

/-!
# The cable of a slide over a twisted unknot

The word `σ₁ σ₁⁻¹ σ₀^±` on three strands closes to a twisted unknot beside a separate unknot, and
has a positive letter between them. Its cable with the twisted unknot doubled and one letter of the
grid of that letter left out differs by labelled Markov moves from the clasp `σ₀^±2` of two
strands.

## Main results

* `Canon.TracedBraid.labelEquiv_destab`: a destabilisation keeps the labels below the last strand.
* `Canon.BraidWord.labelEquiv_slidTwist`
-/

noncomputable section

namespace Canon

open BraidGroup

namespace TracedBraid

variable {κ : Type*} {n : ℕ}

/-- A consistent labelling is carried through a destabilisation unchanged, and the last strand has
the label of an earlier one. -/
theorem labelEquiv_destab (hn : 0 < n) (α β : BraidGroup n) (o : Bool) {g : ℕ → κ}
    (hg : IsConsistent 0 (((⟨n + 1, widen α * letter (n + 1) (n - 1) o * widen β⟩ :
      Σ n, BraidGroup n), g) : Labelled κ)) :
    LabelEquiv 0 (((⟨n + 1, widen α * letter (n + 1) (n - 1) o * widen β⟩ :
        Σ n, BraidGroup n), g) : Labelled κ) (⟨n, α * β⟩, g) ∧
      ∃ q < n, g n = g q := by
  have h := hg n n.zero_le n.lt_succ_self
  change g (strandPerm (n + 1) _ n) = g n at h
  rw [strandPerm_stab hn, strandPerm_apply_of_le β le_rfl, Equiv.swap_apply_right] at h
  refine ⟨LabelEquiv.symm (LabelEquiv.trans (.rel _ _ (.stab n.zero_le hn α β o g))
    (.mk_congr rfl fun x _ => ?_)), _, strandPerm_lt α (by omega), h.symm⟩
  rcases eq_or_ne x n with rfl | hx
  · rw [Function.update_self, h]
  · rw [Function.update_of_ne hx]

end TracedBraid

namespace BraidWord

open TracedBraid

variable {κ : Type*}

private theorem gen_eq_natGen (n i : ℕ) : gen n i = natGen n i := by
  unfold gen natGen
  split_ifs <;> first | rfl | omega

private theorem widen_natGen {n i : ℕ} (h : i + 1 < n) :
    widen (natGen n i) = natGen (n + 1) i :=
  inclusion_natGen n.le_succ (by omega)

private theorem letter_eq (n i : ℕ) (o : Bool) : letter n i o = letterElement n (i, o) := by
  simp [letterElement, letter, gen_eq_natGen]

private theorem widen_letterElement {n i : ℕ} (h : i + 1 < n) (o : Bool) :
    widen (letterElement n (i, o)) = letterElement (n + 1) (i, o) := by
  cases o <;> simp [letterElement, widen_natGen h]

private theorem letterElement_braid (n i : ℕ) (h : i + 2 < n) (o : Bool) :
    letterElement n (i + 1, o) * letterElement n (i, o) * letterElement n (i + 1, o) =
      letterElement n (i, o) * letterElement n (i + 1, o) * letterElement n (i, o) := by
  cases o
  · simpa [letterElement, mul_assoc] using (congrArg (·⁻¹) (natGen_braid (n := n) h)).symm
  · exact (natGen_braid h).symm

/-- The part of the cable on the four strands of the doubled component and the parallel copy. -/
private theorem labelEquiv_twistGrid (o : Bool) {g : ℕ → κ}
    (hg : IsConsistent 0 (((⟨4, lettersValue 4 [(1, o), (2, o), (0, o), (1, o)]⟩ :
      Σ n, BraidGroup n), g) : Labelled κ)) :
    LabelEquiv 0 (((⟨4, lettersValue 4 [(1, o), (2, o), (0, o), (1, o)]⟩ : Σ n, BraidGroup n), g) :
        Labelled κ) (⟨2, lettersValue 2 [(0, o), (0, o)]⟩, g) ∧
      ∀ q < 4, g q = g 0 ∨ g q = g 1 := by
  have e4 : lettersValue 4 [(1, o), (2, o), (0, o), (1, o)] =
      widen (letterElement 3 (1, o)) * letter (3 + 1) (3 - 1) o *
        widen (letterElement 3 (0, o) * letterElement 3 (1, o)) := by
    simp [lettersValue, widen_letterElement, letter_eq, mul_assoc]
  rw [e4] at hg ⊢
  obtain ⟨h₄, q₄, hq₄, e₄⟩ := labelEquiv_destab (by norm_num) _ _ o hg
  have e3 : letterElement 3 (1, o) * (letterElement 3 (0, o) * letterElement 3 (1, o)) =
      widen (letterElement 2 (0, o)) * letter (2 + 1) (2 - 1) o *
        widen (letterElement 2 (0, o)) := by
    rw [widen_letterElement (by norm_num), ← mul_assoc, letterElement_braid 3 0 (by norm_num)]
    simp [letter_eq]
  rw [e3] at h₄
  obtain ⟨h₃, q₃, hq₃, e₃⟩ := labelEquiv_destab (by norm_num) _ _ o (h₄.isConsistent_iff.1 hg)
  refine ⟨h₄.trans (h₃.trans (.mk_congr (by simp [lettersValue]) fun _ _ => rfl)), ?_⟩
  intro q hq
  interval_cases q
  · exact .inl rfl
  · exact .inr rfl
  · interval_cases q₃ <;> simp [e₃]
  · interval_cases q₄
    · simp [e₄]
    · simp [e₄]
    · interval_cases q₃ <;> simp [e₄, e₃]

/-- The cable of `σ₁ σ₁⁻¹ σ₀^±` with blocks `2, 2, 1`, one of the two letters of its first grid
left out, differs by labelled Markov moves from the clasp, with the labels of its first two
strands, and has no other labels. -/
theorem labelEquiv_slidTwist (o : Bool) {d : ℕ} (hd : d < 2) {g : ℕ → κ}
    (hg : IsConsistent 0 (((⟨5, lettersValue 5 ((blockLetters
      ([(1, true), (1, false), (0, o)] : BraidWord 3) ![2, 2, 1]).eraseIdx d)⟩ :
      Σ n, BraidGroup n), g) : Labelled κ)) :
    LabelEquiv 0 (((⟨5, lettersValue 5 ((blockLetters
        ([(1, true), (1, false), (0, o)] : BraidWord 3) ![2, 2, 1]).eraseIdx d)⟩ :
        Σ n, BraidGroup n), g) : Labelled κ) (⟨2, lettersValue 2 [(0, o), (0, o)]⟩, g) ∧
      ∀ q < 5, g q = g 0 ∨ g q = g 1 := by
  have hL : blockLetters ([(1, true), (1, false), (0, o)] : BraidWord 3) ![2, 2, 1] =
      [(3, true), (2, true), (2, false), (3, false), (1, o), (2, o), (0, o), (1, o)] := by
    cases o <;> decide
  obtain ⟨α, β, he, hαβ⟩ : ∃ α β : BraidGroup 4,
      lettersValue 5 ((blockLetters
        ([(1, true), (1, false), (0, o)] : BraidWord 3) ![2, 2, 1]).eraseIdx d) =
        widen α * letter (4 + 1) (4 - 1) false * widen β ∧
      α * β = lettersValue 4 [(1, o), (2, o), (0, o), (1, o)] := by
    rw [hL]
    interval_cases d
    · refine ⟨1, lettersValue 4 [(1, o), (2, o), (0, o), (1, o)], ?_, one_mul _⟩
      simp only [List.eraseIdx_zero, List.tail_cons]
      simp [lettersValue, widen_letterElement, letter_eq]
      simp [letterElement]
    · refine ⟨(natGen 4 2)⁻¹, natGen 4 2 * lettersValue 4 [(1, o), (2, o), (0, o), (1, o)], ?_,
        inv_mul_cancel_left _ _⟩
      have hb := natGen_braid (n := 5) (i := 2) (by norm_num)
      simp only [List.eraseIdx_cons_succ, List.eraseIdx_zero, List.tail_cons]
      simp [lettersValue, widen_letterElement, widen_natGen, letter_eq]
      simp only [letterElement, cond_true, cond_false, ← mul_assoc]
      have hb' : natGen 5 3 * (natGen 5 2)⁻¹ * (natGen 5 3)⁻¹ =
          (natGen 5 2)⁻¹ * (natGen 5 3)⁻¹ * natGen 5 2 := by
        refine mul_left_cancel (a := natGen 5 2) ?_
        rw [← mul_assoc, ← mul_assoc, mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul]
        simp only [mul_assoc] at hb ⊢
        rw [eq_inv_mul_iff_mul_eq.2 hb.symm]
        group
      rw [hb']
  rw [he] at hg ⊢
  obtain ⟨h₅, q₅, hq₅, e₅⟩ := labelEquiv_destab (by norm_num) α β false hg
  have h₅' := h₅.isConsistent_iff.1 hg
  rw [hαβ] at h₅ h₅'
  obtain ⟨h, h'⟩ := labelEquiv_twistGrid o h₅'
  refine ⟨h₅.trans h, fun q hq => ?_⟩
  rcases Nat.lt_or_ge q 4 with hq' | hq'
  · exact h' q hq'
  · obtain rfl : q = 4 := by omega
    rw [e₅]
    exact h' q₅ hq₅

end BraidWord

end Canon

end
