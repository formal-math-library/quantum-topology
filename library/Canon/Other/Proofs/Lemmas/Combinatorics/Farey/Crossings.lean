import Canon.Other.Proofs.Lemmas.Combinatorics.Farey.Word

/-!
# Translates of a chord crossing a chord

A chord crossing a chord `a b`, which in turn crosses the Farey edge `c d`, is that edge or crosses
a side of the quadrilateral `a c b d`, and these sides have smaller determinants. Hence only
finitely many translates of a chord by the modular group cross a given chord.

## Main results

* `Canon.FareyCusp.crosses_cases`
* `Canon.ModularWord.finite_setOf_crosses_smul`
-/

noncomputable section

namespace Canon

namespace FareyCusp

variable {a b c d x y : FareyCusp}

/-- A chord from the side of `c` of the chord `a b` to the other side, not at `c`, crosses one of
`b c` and `a c`. -/
lemma crosses_or_of_turn (hc : 0 < turn a b c) (hx : 0 < turn a b x) (hy : turn a b y < 0)
    (hne : x ≠ c) : Crosses b c x y ∨ Crosses a c x y := by
  -- cut at `a`, the order is `y, b`, then `c` and `x`
  have hy' : 0 < turn a y b := by
    have h₁ := turn_cyclic a y b
    have h₂ := turn_reverse a b y
    have h₃ := turn_cyclic b y a
    have h₄ := turn_cyclic y a b
    linarith
  have inner : ∀ {p q r : FareyCusp}, sbtw a p q → sbtw a q r → sbtw p q r := fun h h' =>
    sbtw_cyclic_left (sbtw_cyclic_left (sbtw_trans_right (sbtw_cyclic_left h')
      (sbtw_cyclic_left (sbtw_cyclic_left h))))
  have hac : a ≠ c := fun e => by simp [turn, e] at hc
  have hxa : x ≠ a := fun e => by simp [turn, e] at hx
  have hne' : turn a x c ≠ 0 := fun e => by
    simp only [turn, mul_eq_zero, det_eq_zero_iff] at e
    rcases e with (e | e) | e
    exacts [hxa e.symm, hne e, hac e.symm]
  rcases lt_or_gt_of_ne hne' with hlt | hgt
  · -- `b, c, x`
    refine .inr (crosses_iff_turn.2 (mul_neg_of_neg_of_pos hlt ?_))
    exact sbtw_trans_right (show sbtw a y b from hy') (show sbtw a b c from hc)
  · -- `b, x, c`
    refine .inl (crosses_iff_turn.2 (mul_neg_of_pos_of_neg ?_ ?_))
    · exact inner (show sbtw a b x from hx) (show sbtw a x c from hgt)
    · have h : 0 < turn y b c := inner (show sbtw a y b from hy') (show sbtw a b c from hc)
      have h₁ := turn_reverse b c y
      have h₂ := turn_cyclic y b c
      have h₃ := turn_reverse y b c
      have h₄ := turn_cyclic c b y
      have h₅ := turn_cyclic b y c
      linarith

/-- A chord crossing `a b`, which crosses `c d`, is `c d` or crosses a side of the quadrilateral
`a c b d`. -/
lemma crosses_cases (h : Crosses a b c d) (h' : Crosses a b x y) :
    (x = c ∧ y = d ∨ x = d ∧ y = c) ∨ Crosses b c x y ∨ Crosses a c x y ∨ Crosses a d x y ∨
      Crosses b d x y := by
  have side : ∀ {c d : FareyCusp}, Crosses a b c d → turn a b c * turn a b d < 0 := by
    intro c d h
    rw [crosses_iff_turn] at h
    have e : ∀ p, turn a p b = -turn a b p := fun p => by simp only [turn, det]; ring
    rwa [e, e, neg_mul_neg] at h
  have hswap : ∀ p, turn b a p = -turn a b p := fun p => by simp only [turn, det]; ring
  wlog hc : 0 < turn a b c generalizing c d
  · have hd : 0 < turn a b d := by
      rcases mul_neg_iff.1 (side h) with ⟨h₁, -⟩ | ⟨-, h₂⟩
      exacts [absurd h₁ hc, h₂]
    rcases this (crosses_swap_right.1 h) hd with (⟨e, e'⟩ | ⟨e, e'⟩) | e | e | e | e
    · exact .inl (.inr ⟨e, e'⟩)
    · exact .inl (.inl ⟨e, e'⟩)
    · exact .inr (.inr (.inr (.inr e)))
    · exact .inr (.inr (.inr (.inl e)))
    · exact .inr (.inr (.inl e))
    · exact .inr (.inl e)
  wlog hx : 0 < turn a b x generalizing x y
  · have hy : 0 < turn a b y := by
      rcases mul_neg_iff.1 (side h') with ⟨h₁, -⟩ | ⟨-, h₂⟩
      exacts [absurd h₁ hx, h₂]
    rcases this (crosses_swap_right.1 h') hy with (⟨e, e'⟩ | ⟨e, e'⟩) | e | e | e | e
    · exact .inl (.inr ⟨e', e⟩)
    · exact .inl (.inl ⟨e', e⟩)
    · exact .inr (.inl (crosses_swap_right.1 e))
    · exact .inr (.inr (.inl (crosses_swap_right.1 e)))
    · exact .inr (.inr (.inr (.inl (crosses_swap_right.1 e))))
    · exact .inr (.inr (.inr (.inr (crosses_swap_right.1 e))))
  have hy : turn a b y < 0 := by nlinarith [side h']
  have hd : turn a b d < 0 := by nlinarith [side h]
  rcases ne_or_eq x c with hne | rfl
  · rcases crosses_or_of_turn hc hx hy hne with e | e
    · exact .inr (.inl e)
    · exact .inr (.inr (.inl e))
  rcases ne_or_eq y d with hne | rfl
  · rcases crosses_or_of_turn (a := b) (b := a) (c := d) (x := y) (y := x)
      (by rw [hswap]; linarith) (by rw [hswap]; linarith) (by rw [hswap]; linarith) hne with e | e
    · exact .inr (.inr (.inr (.inl (crosses_swap_right.1 e))))
    · exact .inr (.inr (.inr (.inr (crosses_swap_right.1 e))))
  exact .inl (.inl ⟨rfl, rfl⟩)

/-- The sides of the quadrilateral of a chord and a crossing Farey edge have smaller determinants
than the chord. -/
lemma natAbs_det_lt_of_crosses (h : Crosses a b c d) (he : IsEdge c d) :
    (det b c).natAbs < (det a b).natAbs ∧ (det a c).natAbs < (det a b).natAbs ∧
      (det a d).natAbs < (det a b).natAbs ∧ (det b d).natAbs < (det a b).natAbs := by
  have hp : det a b * det c d = det a c * det b d - det a d * det b c := by
    linear_combination det_plucker a b c d
  have hx : (det a c * det b d) * (det a d * det b c) < 0 := by unfold Crosses at h; linarith
  have hN : |det a c * det b d| + |det a d * det b c| = |det a b| := by
    have h₁ : |det a c * det b d - det a d * det b c| = |det a b| := by
      rw [← hp, abs_mul]
      rcases he with he | he <;> simp [he]
    rw [← h₁]
    rcases mul_neg_iff.1 hx with ⟨p₁, p₂⟩ | ⟨p₁, p₂⟩
    · rw [abs_of_pos p₁, abs_of_neg p₂, abs_of_pos (by linarith)]; ring
    · rw [abs_of_neg p₁, abs_of_pos p₂, abs_of_neg (by linarith)]; ring
  obtain ⟨hac, hbd, had, hbc⟩ :
      1 ≤ |det a c| ∧ 1 ≤ |det b d| ∧ 1 ≤ |det a d| ∧ 1 ≤ |det b c| := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> apply Int.one_le_abs <;> intro h₀ <;> simp [h₀] at hx
  rw [abs_mul, abs_mul] at hN
  simp only [← Int.ofNat_lt, Int.natCast_natAbs]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

end FareyCusp

namespace ModularWord

open FareyCusp

/-- Only finitely many words send the ends of a chord to those of a Farey edge. -/
lemma finite_setOf_smul_eq {c d : FareyCusp} (he : IsEdge c d) (x y : FareyCusp) :
    {g : ModularWord | g • x = c ∧ g • y = d}.Finite := by
  refine Set.Subsingleton.finite fun g hg g' hg' => ?_
  have hxy : IsEdge x y := (isEdge_smul g).1 (hg.1.symm ▸ hg.2.symm ▸ he)
  obtain ⟨w, ⟨hw₁, hw₂⟩, -⟩ := existsUnique_smul_eq hxy
  refine mul_right_cancel (b := w) (eq_of_smul_eq ?_ ?_)
  · rw [mul_smul, mul_smul, hw₁, hg.1, hg'.1]
  · rw [mul_smul, mul_smul, hw₂, hg.2, hg'.2]

/-- **Local finiteness**: only finitely many translates of a chord cross a given chord. -/
theorem finite_setOf_crosses_smul (a b x y : FareyCusp) :
    {g : ModularWord | Crosses a b (g • x) (g • y)}.Finite := by
  induction hn : (det a b).natAbs using Nat.strong_induction_on generalizing a b with
  | _ n ih =>
    subst hn
    rcases eq_or_ne a b with rfl | hab
    · exact Set.finite_empty.subset fun g hg => absurd rfl hg.ne
    by_cases hedge : IsEdge a b
    · -- the inverse translates of `a b` are Farey edges crossing `x y`
      refine ((finite_setOf_crosses x y).biUnion fun p hp =>
        (finite_setOf_smul_eq hp.1 a b).image (·⁻¹)).subset fun g hg => ?_
      refine Set.mem_biUnion (show (g⁻¹ • a, g⁻¹ • b) ∈ _ from ⟨(isEdge_smul _).2 hedge, ?_⟩)
        ⟨g⁻¹, ⟨rfl, rfl⟩, inv_inv g⟩
      rw [crosses_comm, ← crosses_smul g, smul_inv_smul, smul_inv_smul]
      exact hg
    obtain ⟨c, d, he, hx⟩ := exists_crosses hab hedge
    obtain ⟨h₁, h₂, h₃, h₄⟩ := natAbs_det_lt_of_crosses hx he
    refine (((finite_setOf_smul_eq he x y).union (finite_setOf_smul_eq he.symm x y)).union
      ((ih _ h₁ b c rfl).union ((ih _ h₂ a c rfl).union
        ((ih _ h₃ a d rfl).union (ih _ h₄ b d rfl))))).subset fun g hg => ?_
    rcases crosses_cases hx hg with e | e
    · exact .inl e
    · exact .inr e

end ModularWord

end Canon

end
