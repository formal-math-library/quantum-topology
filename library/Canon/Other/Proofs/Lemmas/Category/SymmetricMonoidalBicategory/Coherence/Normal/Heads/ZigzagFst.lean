import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.Heads.Closed
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.Heads.ZigzagFstAt
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.Heads.ZigzagSnd

/-!
# The zigzag on the first letter is compatible with reduction at the head

Behind an inserted and exchanged pair the zigzag on the first letter, with `b` in front, is a
robust cell. So it is compatible at one exchanged pair at the front, hence without the letter in
front at one pair at the front, and along exchanges at every normal form.

## Main results

* `PairNormal.compatible_zigzagFst`: the zigzag on the first letter is compatible with reduction.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory SymmetricMonoidalBicategory

universe w v u o

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  {O : Type o} {obj : O → M} {a b : O} {e : tensorObj (obj a) (obj b) ⟶ unit}
  {c : unit ⟶ tensorObj (obj a) (obj b)}

/-- A word carrying a first letter to the front begins, up to a regauging, with the first pair. -/
theorem SwapWord.exists_partner_fst (hab : a ≠ b) {P : List Unit} {L : List O}
    (w : SwapWord (pairList a b P) (a :: L)) :
    ∃ (P' : List Unit) (g : SwapWord P (() :: P')) (u : SwapWord (b :: pairList a b P') L),
      Nonempty (SwapMove (.comp (g.double a b) (.lift a u)) w) := by
  obtain ⟨i, hi⟩ := w.position_bijective.2 0
  have hia : (pairList a b P)[i]? = some a := by rw [← w.getElem?_position i, hi]; rfl
  obtain ⟨k, hk, hk'⟩ := getElem?_pairList P hia
  obtain ⟨rfl, -⟩ : i = 2 * k ∧ a = a := hk'.resolve_right fun h => hab h.2
  obtain ⟨P₁, Q, rfl⟩ := exists_pick P hk
  let g : SwapWord P (() :: P₁) := Q.bring
  have h₀ : (SwapWord.comp (g.double a b).reverse w).position 0 = 0 := by
    have := congrFun (regauge g w).position_eq (2 * Q.index)
    simpa [g, position, (position_double g _).1, Q.position_bring, hi] using this
  obtain ⟨u, ⟨m⟩⟩ := exists_move_lift (L' := L) _ h₀
  exact ⟨P₁, g, u, ⟨.trans (.whiskerLeft _ m.symm) (regauge g w)⟩⟩

namespace PairNormal

variable {φ' : zigzagFst e (c ≫ braiding (obj a) (obj b)) ≅ 𝟙 (obj a)}
  {φ : zigzagSnd e (c ≫ braiding (obj a) (obj b)) ≅ 𝟙 (obj b)}

/-- A cell robust behind an inserted and exchanged pair is compatible at one exchanged pair at the
front. -/
theorem compatibleAt_lift_zigzagFst (H : GaugeCoherent obj c) (hφ : CancelNatural φ) (hab : a ≠ b)
    (n : ℕ) (P : List Unit)
    (hS : IsRobust φ ((ElbowMove.prepend (.of (.coev (pairList a b P)))
      (.prepend (.swap a b (pairList a b P))
        (.lift b (.zigzagFst (a := a) (b := b) (pairList a b P))))).eval
          (ElbowIsos.ofCusps φ' φ))) :
    CompatibleAt φ (⟨n, () :: P, .swap a b _⟩ : PairNormal a b (b :: a :: pairList a b P))
      ((ElbowMove.lift b (.zigzagFst (a := a) (b := b) (pairList a b P))).eval
        (ElbowIsos.ofCusps φ' φ)) := by
  let Z := pairList a b P
  let N : PairNormal a b Z := ⟨n, P, .id _⟩
  have h₁ := CompatibleAt.of_prepend ((IsExchangeLayer.swap a b Z).steps N.addPair)
    (CompatibleAt.of_prepend_upTo H hφ hab (stepsUpTo_coev N)
      (Compatible.compatibleAt hS.compatible N))
  let m : SwapMove (SwapWord.swap a b Z) (.comp (.lift a (.lift b (.id Z))) (.swap a b Z)) :=
    (SwapMove.symm (.leftUnit _)).trans (.whiskerRight
      ((SwapMove.symm (.liftId a (b :: Z))).trans (.lift a (.symm (.liftId b Z)))) _)
  exact CompatibleAt.of_related H hφ hab (Related.moveWord (P := () :: P) m) h₁

/-- If the zigzag behind `b` is the zigzag behind an exchange up to robust moves, then the zigzag is
compatible at one pair at the front. -/
theorem compatibleAt_zigzagFst_id (H : GaugeCoherent obj c) (hφ : CancelNatural φ) (hab : a ≠ b)
    (n : ℕ) (P : List Unit)
    (hS : IsRobust φ ((ElbowMove.prepend (.of (.coev (pairList a b P)))
      (.prepend (.swap a b (pairList a b P))
        (.lift b (.zigzagFst (a := a) (b := b) (pairList a b P))))).eval
          (ElbowIsos.ofCusps φ' φ)))
    (A : ElbowMove a b
      ((Layers.cons (.cons a (.of (.coev (pairList a b P))))
        (.cons (.cons a (.swap a b (pairList a b P)))
          (.single (.of (.ev (a :: pairList a b P)))))).lift b)
      (.cons (.swap b a (pairList a b P)) (.cons (.cons a (.of (.coev (b :: pairList a b P))))
        (.cons (.cons a (.swap a b (b :: pairList a b P)))
          (.cons (.of (.ev (a :: b :: pairList a b P)))
            (.single (.swap a b (pairList a b P))))))))
    (hA : IsRobust φ (A.eval (ElbowIsos.ofCusps φ' φ)))
    (he : (ElbowMove.lift b (.zigzagFst (a := a) (b := b) (pairList a b P))).eval
        (ElbowIsos.ofCusps φ' φ) =
      (ElbowMove.trans A (.trans
        (.prepend (.swap b a (pairList a b P))
          (.append (.zigzagFst (a := a) (b := b) (b :: pairList a b P))
            (.single (.swap a b (pairList a b P)))))
        (.ofMove (.involution b a (pairList a b P))))).eval (ElbowIsos.ofCusps φ' φ)) :
    CompatibleAt φ (⟨n, () :: P, .id _⟩ : PairNormal a b (a :: b :: pairList a b P))
      ((ElbowMove.zigzagFst (a := a) (b := b) (b :: pairList a b P)).eval
        (ElbowIsos.ofCusps φ' φ)) := by
  let Z := pairList a b P
  let d : ElbowIsos obj a b e c := ElbowIsos.ofCusps φ' φ
  let N : PairNormal a b (b :: a :: Z) := ⟨n, () :: P, .swap a b _⟩
  let ζ := ElbowMove.zigzagFst (a := a) (b := b) (b :: Z)
  have hi : ∀ x y K, IsRobust φ
      ((ElbowMove.ofMove (.involution x y K) : ElbowMove a b _ _).eval d) :=
    fun x y K => isRobust_involution H hφ x y K
  have h₁ : CompatibleAt φ N
      ((ElbowMove.prepend (.swap b a Z) (.append ζ (.single (.swap a b Z)))).eval d) := by
    convert CompatibleAt.trans hab (CompatibleAt.symm H (Compatible.compatibleAt hA.compatible N))
      (CompatibleAt.trans hab
        (compatibleAt_lift_zigzagFst (φ' := φ') H hφ hab n P hS)
        (CompatibleAt.symm H (Compatible.compatibleAt (hi b a Z).compatible N))) using 1
    rw [he]
    ext
    simp [ElbowMove.eval, d, ζ, Z]
  have h₂ := CompatibleAt.append H hφ hab
    (CompatibleAt.of_prepend ((IsExchangeLayer.swap b a Z).steps N) h₁) (.single (.swap b a Z))
  refine CompatibleAt.of_related H hφ hab
    (K := N.appendWord (.swap b a Z)) (Related.moveWord (.symm (.involution a b Z))) ?_
  rw [← eval_append_involution d ζ]
  exact CompatibleAt.trans hab
    (Compatible.compatibleAt
      ((((((hi a b Z).moveSymm H).movePrepend H hφ hab _).movePrepend H hφ hab _).movePrepend H
        hφ hab _).compatible) _)
    (CompatibleAt.trans hab h₂ (Compatible.compatibleAt (hi a b Z).compatible _))

/-- The zigzag on the first letter is compatible with reduction, given that it is at pairs at the
front. -/
theorem compatible_zigzagFst (H : GaugeCoherent obj c) (hφ : CancelNatural φ) (hab : a ≠ b)
    (hslide : ∀ (x y : O) {L L' : List O} (f : Layer (ElbowLayer a b) L L'),
      IsRobust φ ((Move.slide x y f).eval obj (ElbowLayer.eval obj e c)))
    (h : ∀ (n : ℕ) (P : List Unit),
      CompatibleAt φ (⟨n, () :: P, .id _⟩ : PairNormal a b (a :: b :: pairList a b P))
        ((ElbowMove.zigzagFst (a := a) (b := b) (b :: pairList a b P)).eval
          (ElbowIsos.ofCusps φ' φ)))
    (L : List O) :
    Compatible φ ((ElbowMove.zigzagFst (a := a) (b := b) L).eval (ElbowIsos.ofCusps φ' φ)) := by
  refine compatible_iff.2 ?_
  rintro ⟨n, P, w⟩
  obtain ⟨P', g, u, ⟨m⟩⟩ := w.exists_partner_fst hab
  exact CompatibleAt.of_related H hφ hab
    (.mk (.refl n) g (SwapMove.trans (.whiskerLeft _ (.leftUnit _)) m))
    (CompatibleAt.zigzagFst_word H hφ hab hslide u (h n P'))

end PairNormal

end Canon.SymmetricMonoidalBicategoryData
