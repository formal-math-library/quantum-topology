import Canon.Other.Proofs.KnotPolynomial.KauffmanBracket
import Canon.Other.Proofs.KnotPolynomial.KhovanovBracket
import Canon.Other.Proofs.Lemmas.Knot.Erasure

/-!
# Sums over the states of a diagram

The Kauffman bracket and its `q`-form are instances of one sum over states, with weights `a`, `b`
for the two smoothings and `d` for a circle. The states can be split along a set of crossings,
in particular along the crossings that a move erases.
-/

namespace Canon.UnorientedDiagram

open Finset LaurentPolynomial

variable {R : Type*} [CommRing R] {D D' : UnorientedDiagram} (a b d : R)

/-- The sum over states with weight `a` for an `A`-smoothing, `b` for a `B`-smoothing and `d` for
a circle. -/
def smoothingSum (D : UnorientedDiagram) : R :=
  ∑ B : Finset (Fin D.numCrossings),
    a ^ (D.numCrossings - B.card) * b ^ B.card * d ^ D.stateCircles B

/-- The Kauffman bracket as a sum over states. -/
theorem kauffmanBracket_eq_smoothingSum (D : UnorientedDiagram) :
    D.kauffmanBracket = D.smoothingSum (T 1) (T (-1)) circleValue := by
  refine Finset.sum_congr rfl fun B _ => ?_
  have hB : B.card ≤ D.numCrossings := by simpa using B.card_le_univ
  rw [T_pow, T_pow, ← T_add]
  congr 2
  push_cast [Nat.cast_sub hB]
  ring

/-- The `q`-form of the bracket as a sum over states. -/
theorem khovanovBracket_eq_smoothingSum (D : UnorientedDiagram) :
    D.khovanovBracket = D.smoothingSum 1 (-T 1) (T 1 + T (-1)) := by
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [one_pow, one_mul, neg_pow (T 1 : ℤ[T;T⁻¹]), T_pow, mul_one]

/-- The states split into their part at the crossings in `S` and their part elsewhere. -/
theorem smoothingSum_eq_sum_split (S : Finset (Fin D.numCrossings)) :
    D.smoothingSum a b d = ∑ Z ∈ Sᶜ.powerset,
      a ^ (D.numCrossings - S.card - Z.card) * b ^ Z.card *
        ∑ X ∈ S.powerset, a ^ (S.card - X.card) * b ^ X.card * d ^ D.stateCircles (X ∪ Z) := by
  classical
  simp only [smoothingSum, mul_sum, ← sum_product']
  refine sum_bij' (fun B _ => (B \ S, B ∩ S)) (fun p _ => p.2 ∪ p.1)
    (fun B _ => by simp [subset_iff]) (fun _ _ => mem_univ _) (fun B _ => by ext x; simp; tauto)
    (fun p hp => ?_) fun B _ => ?_
  · simp only [mem_product, mem_powerset] at hp
    ext x <;> have h1 := @hp.1 x <;> have h2 := @hp.2 x <;> simp at h1 <;> simp <;> tauto
  · have hu : B ∩ S ∪ B \ S = B := by ext x; simp; tauto
    have hc := card_sdiff_add_card_inter B S
    have h1 : (B ∩ S).card ≤ S.card := card_le_card inter_subset_right
    have h2 : (B \ S).card + S.card ≤ D.numCrossings := by
      rw [← card_union_of_disjoint sdiff_disjoint]
      simpa using (B \ S ∪ S).card_le_univ
    rw [hu, show D.numCrossings - B.card =
      (D.numCrossings - S.card - (B \ S).card) + (S.card - (B ∩ S).card) by omega, ← hc,
      pow_add, pow_add]
    ring

/-- The states split at an erased set of crossings. -/
theorem IsErasure.smoothingSum_eq {S : Finset (Fin D.numCrossings)}
    {e : Fin D'.numCrossings → Fin D.numCrossings} (h : D.IsErasure S D' e) :
    D.smoothingSum a b d = ∑ B : Finset (Fin D'.numCrossings),
      a ^ (D'.numCrossings - B.card) * b ^ B.card *
        ∑ X ∈ S.powerset, a ^ (S.card - X.card) * b ^ X.card *
          d ^ D.stateCircles (X ∪ B.image e) := by
  classical
  have hn := h.numCrossings_add
  have hS : Sᶜ = Finset.univ.image e := by
    ext c
    simpa [eq_comm] using (h.mem_range c).symm
  rw [smoothingSum_eq_sum_split a b d S, hS, powerset_image, powerset_univ,
    sum_image (image_injective h.injective).injOn]
  refine sum_congr rfl fun B _ => ?_
  rw [card_image_of_injective _ h.injective,
    show D.numCrossings - S.card = D'.numCrossings by omega]

/-- A crossing of the smaller code is smoothed the same way in the split state. -/
theorem IsErasure.mem_union_image_iff {S X : Finset (Fin D.numCrossings)}
    {e : Fin D'.numCrossings → Fin D.numCrossings} (h : D.IsErasure S D' e) (hX : X ⊆ S)
    (B : Finset (Fin D'.numCrossings)) (x : Fin D'.numCrossings) :
    x ∈ B ↔ e x ∈ X ∪ B.image e := by
  have : e x ∉ X := fun hx => h.apply_not_mem x (hX hx)
  simp [this, h.injective.eq_iff]

/-- A circle that is one of two slots of a crossing: switching that crossing joins it to another. -/
theorem stateCircles_add_one_eq_of_mapsTo {B B' : Finset (Fin D.numCrossings)}
    {c : Fin D.numCrossings} (L : Finset (Fin D.numCrossings × Fin 4))
    (hedge : ∀ x ∈ L, D.edge x ∈ L) (hpair : ∀ x ∈ L, D.smoothPartner B x ∈ L)
    (hL : ¬((c, (0 : Fin 4)) ∈ L ↔ (c, (2 : Fin 4)) ∈ L)) (h : ∀ x, x ≠ c → (x ∈ B ↔ x ∈ B'))
    (hc : ¬(c ∈ B ↔ c ∈ B')) : D.stateCircles B' + 1 = D.stateCircles B := by
  refine D.stateCircles_add_one_eq h hc fun hr => hL ?_
  have key : D.stateSetoid B ≤ Setoid.ker (fun x => x ∈ L) := by
    refine Setoid.eqvGen_le ?_
    rintro x y (rfl | rfl) <;> refine propext ⟨?_, fun hy => ?_⟩
    · exact hedge x
    · exact D.edge_edge x ▸ hedge _ hy
    · exact hpair x
    · exact D.smoothPartner_involutive B x ▸ hpair _ hy
  exact iff_of_eq (key hr)

/-- The pairing of a state, in slots counted from `s`. -/
theorem smoothPartner_add (B : Finset (Fin D.numCrossings)) (c : Fin D.numCrossings)
    (s r : Fin 4) :
    D.smoothPartner B (c, s + r) = (c, s +
      if (c ∈ B ↔ (s : ℕ) % 2 = 0) then ![3, 2, 1, 0] r else ![1, 0, 3, 2] r) := by
  by_cases h : c ∈ B <;> simp only [smoothPartner, h, if_true, if_false, true_iff, false_iff,
    Prod.mk.injEq, true_and] <;> revert s r <;> decide

end Canon.UnorientedDiagram
