import Canon.Other.Proofs.Lemmas.Knot.Tangle.LocalMove
import Canon.Other.Proofs.Lemmas.Knot.Tangle.Splice

/-!
# Bigons of parallel strands

The bigons whose strands run the same way are, up to isomorphism of codes, four stacks of two
crossings of opposite sign: the sign of the upper crossing and the pair of ends above are free.
-/

namespace Canon.VirtualTangleDiagram

/-- The ends of a bigon turned half round. -/
def halfTurnEnds (r : Bool) : Fin 4 ≃ Fin 4 where
  toFun j := if r then j + 2 else j
  invFun j := if r then j + 2 else j
  left_inv := by revert r; decide
  right_inv := by revert r; decide

lemma isBigonShape_stacked (p : Bool) :
    IsBigonShape p (!p) (if p then 0 else 1) (if p then 2 else 1) := by
  revert p; decide

/-- The stack of a crossing of sign `p` on one of the opposite sign, with the ends `0, 1` above or,
if `r`, the ends `2, 3`. -/
def stackedBigon (p r : Bool) : VirtualTangleDiagram 4 :=
  renumberEnds (halfTurnEnds r)
    (bigonAt p (!p) (if p then 0 else 1) (if p then 2 else 1) (isBigonShape_stacked p))

lemma isInward_stackedBigon (p r : Bool) (j : Fin 4) :
    (stackedBigon p r).isInward j = (arcsPair r r).isInward j := by
  revert p r j
  set_option synthInstance.maxSize 1024 in decide +kernel

/-- A bigon of parallel strands is one of the stacks. -/
theorem exists_isIso_stackedBigon {p q : Bool} {s t : Fin 4} (h : IsBigonShape p q s t)
    (hpar : (bigonAt p q s t h).isInward 0 = (bigonAt p q s t h).isInward 1) :
    ∃ p' r, (bigonAt p q s t h).IsIso (stackedBigon p' r) ∧
      (bigonAt p q s t h).isInward 0 = r := by
  let φ : Bool → (Fin 2 × Fin 4) ⊕ Fin 4 → (Fin 2 × Fin 4) ⊕ Fin 4 := fun c =>
    Sum.map (fun y => (if c then y.1 + 1 else y.1, y.2)) id
  let edge : Fin 4 → Fin 4 → (Fin 2 × Fin 4) ⊕ Fin 4 → (Fin 2 × Fin 4) ⊕ Fin 4 := fun s t =>
    Sum.elim (bigonSlots s t) fun j => Sum.inl (bigonEnds s t j)
  let inward : Bool → Bool → Fin 4 → Fin 4 → Fin 4 → Bool := fun p q s t j =>
    !slotLeaves (![p, q] (bigonEnds s t j).1) (bigonEnds s t j).2
  suffices key : ∀ (p q : Bool) (s t : Fin 4), IsBigonShape p q s t →
      inward p q s t 0 = inward p q s t 1 →
      ∀ r : Bool, inward p q s t 0 = r → ∀ u : Bool, u = (if r then q else p) →
      ∃ c : Bool,
        (∀ j, inward p q s t j = inward u (!u) (if u then 0 else 1) (if u then 2 else 1)
          ((halfTurnEnds r).symm j)) ∧
        (∀ a : Fin 2, ![u, !u] (if c then a + 1 else a) = ![p, q] a) ∧
        ∀ x : (Fin 2 × Fin 4) ⊕ Fin 4, φ c (edge s t x) =
          Sum.map id (halfTurnEnds r) (edge (if u then 0 else 1) (if u then 2 else 1)
            (Sum.map id (halfTurnEnds r).symm (φ c x))) by
    obtain ⟨c, hin, hsign, hedge⟩ := key p q s t h hpar _ rfl _ rfl
    let e : Fin 2 ≃ Fin 2 :=
      { toFun := fun a => if c then a + 1 else a
        invFun := fun a => if c then a + 1 else a
        left_inv := by clear hin hsign hedge; revert c; decide
        right_inv := by clear hin hsign hedge; revert c; decide }
    exact ⟨_, _, ⟨rfl, funext hin, e, hsign, hedge⟩, rfl⟩
  set_option synthInstance.maxSize 1024 in set_option synthInstance.maxHeartbeats 400000 in
    decide +kernel

end Canon.VirtualTangleDiagram
