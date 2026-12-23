import Canon.Other.Proofs.Lemmas.Knot.SmoothingCircles
import Canon.Other.Proofs.Lemmas.KnotPolynomial.StateSum

/-!
# The bracket recursion at a crossing

The states split by the smoothing at one crossing, so a bracket is `A` times that of the
`A`-smoothed diagram plus `A⁻¹` times that of the `B`-smoothed one.
-/

noncomputable section

open LaurentPolynomial Finset

namespace Canon.UnorientedDiagram

variable (D : UnorientedDiagram) (c : Fin D.numCrossings)

/-- The crossings other than `c`, as an embedding. -/
def awayEmbedding : Fin (D.numCrossings - 1) ↪ Fin D.numCrossings :=
  (skipEquiv c).symm.toEmbedding.trans (Function.Embedding.subtype _)

theorem extendState_eq (b : Bool) (B' : Finset (Fin (D.numCrossings - 1))) :
    D.extendState c b B' =
      if b then insert c (B'.map (D.awayEmbedding c)) else B'.map (D.awayEmbedding c) := by
  have hmap : ∀ d, d ∈ B'.map (D.awayEmbedding c) ↔ ∃ h : d ≠ c, skipEquiv c ⟨d, h⟩ ∈ B' := by
    intro d
    simp only [mem_map, awayEmbedding, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
      Function.Embedding.subtype_apply]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨((skipEquiv c).symm i).2, by simpa using hi⟩
    · exact fun ⟨h, hd⟩ => ⟨_, hd, by simp⟩
  ext d
  by_cases hd : d = c
  · subst hd
    cases b <;> simp [extendState, hmap]
  · rw [mem_extendState D c b B' hd]
    cases b <;> simp [hmap, hd]

theorem card_extendState (b : Bool) (B' : Finset (Fin (D.numCrossings - 1))) :
    (D.extendState c b B').card = B'.card + if b then 1 else 0 := by
  rw [extendState_eq]
  cases b
  · simp
  · simp [card_insert_of_notMem, mem_map, awayEmbedding,
      ((skipEquiv c).symm _).2]

theorem extendState_bijective :
    Function.Bijective fun p : Bool × Finset (Fin (D.numCrossings - 1)) =>
      D.extendState c p.1 p.2 := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, ?_⟩
  · rintro ⟨b, B'⟩ ⟨b', B''⟩ h
    simp only at h
    have hb : b = b' := by
      have := (D.mem_extendState_self c b B').symm.trans
        ((Finset.ext_iff.1 h c).trans (D.mem_extendState_self c b' B''))
      cases b <;> cases b' <;> simp_all
    subst hb
    refine Prod.ext rfl (Finset.ext fun i => ?_)
    obtain ⟨⟨d, hd⟩, rfl⟩ := (skipEquiv c).surjective i
    rw [← D.mem_extendState c b B' hd, ← D.mem_extendState c b B'' hd, h]
  · have := c.pos
    simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_finset, Fintype.card_fin]
    rw [← pow_succ', Nat.sub_add_cancel this]

theorem sum_eq_sum_smooth {M : Type*} [AddCommMonoid M] (F : Finset (Fin D.numCrossings) → M) :
    ∑ B, F B = (∑ B', F (D.extendState c false B')) + ∑ B', F (D.extendState c true B') := by
  rw [← Fintype.sum_equiv (Equiv.ofBijective _ (D.extendState_bijective c))
    (fun p => F (D.extendState c p.1 p.2)) F fun _ => rfl, Fintype.sum_prod_type, Fintype.sum_bool,
    add_comm]

/-- The bracket recursion. -/
theorem kauffmanBracket_eq_smooth :
    D.kauffmanBracket = T 1 * (D.smooth c false).kauffmanBracket +
      T (-1) * (D.smooth c true).kauffmanBracket := by
  have key : ∀ b, ∑ B', T ((D.numCrossings : ℤ) - 2 * (D.extendState c b B').card) *
      circleValue ^ D.stateCircles (D.extendState c b B') =
      T (if b then -1 else 1) * (D.smooth c b).kauffmanBracket := by
    intro b
    rw [kauffmanBracket, mul_sum]
    refine Fintype.sum_congr _ _ fun (B' : Finset (Fin (D.numCrossings - 1))) => ?_
    have hn : ((D.numCrossings - 1 : ℕ) : ℤ) = (D.numCrossings : ℤ) - 1 := by
      have := c.pos; omega
    show _ = T _ * (T (((D.numCrossings - 1 : ℕ) : ℤ) - 2 * B'.card) *
      circleValue ^ (D.smooth c b).stateCircles B')
    rw [← mul_assoc, ← T_add, D.card_extendState c b B', hn]
    refine congrArg₂ (fun e m => T e * circleValue ^ m) ?_ (D.stateCircles_smooth c b B').symm
    cases b <;> simp <;> ring
  conv_lhs => rw [kauffmanBracket, D.sum_eq_sum_smooth c]
  rw [key false, key true]
  rfl

/-- A smoothing of a diagram with a crossing is not empty. -/
theorem smooth_numCrossings_ne_zero_or (b : Bool) :
    (D.smooth c b).numCrossings ≠ 0 ∨ (D.smooth c b).numFreeCircles ≠ 0 := by
  by_contra h
  simp only [not_or, ne_eq, not_not] at h
  have hD : 1 ≤ D.stateCircles (D.extendState c b ∅) :=
    D.one_le_stateCircles (Or.inl (Nat.pos_iff_ne_zero.1 c.pos)) _
  rw [← D.stateCircles_smooth c b ∅] at hD
  have hcl : IsEmpty (Fin (D.smooth c b).numCrossings) := by rw [h.1]; infer_instance
  simp [stateCircles, numClassesUnder, univ_eq_empty, h.2] at hD

/-- The bracket that is `1` on a circle obeys the same recursion. -/
theorem reducedKauffmanBracket_eq_smooth :
    D.reducedKauffmanBracket = T 1 * (D.smooth c false).reducedKauffmanBracket +
      T (-1) * (D.smooth c true).reducedKauffmanBracket := by
  have hne := D.smooth_numCrossings_ne_zero_or c
  apply mul_left_cancel₀ circleValue_ne_zero
  rw [mul_add, mul_left_comm circleValue, mul_left_comm circleValue,
    circleValue_mul_reducedKauffmanBracket (hne false),
    circleValue_mul_reducedKauffmanBracket (hne true),
    circleValue_mul_reducedKauffmanBracket (Or.inl (Nat.pos_iff_ne_zero.1 c.pos))]
  exact D.kauffmanBracket_eq_smooth c

end Canon.UnorientedDiagram
