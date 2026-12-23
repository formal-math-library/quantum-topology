import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.ExchangeMoves
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.Heads.ZigzagCore
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.Heads.ZigzagSndAt

/-!
# The zigzag on the second letter is compatible with reduction at the head

The pair containing the letter in front is brought to the front. With its first letter still in
front the zigzag is compatible; hence so is the zigzag on the exchanged pair, and along exchanges
the zigzag at every normal form.

## Main results

* `PairNormal.compatible_zigzagSnd`: the zigzag on the second letter is compatible with reduction.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory SymmetricMonoidalBicategory

universe w v u o

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  {O : Type o} {obj : O → M} {a b : O} {e : tensorObj (obj a) (obj b) ⟶ unit}
  {c : unit ⟶ tensorObj (obj a) (obj b)}

/-- A cancelling pair of exchanges behind a straightened path is omitted. -/
theorem eval_append_involution (d : ElbowIsos obj a b e c) {L₁ L₂ : List O} {x y : O}
    {L : List O} {f : Layer (ElbowLayer a b) (x :: y :: L) L₁} {g : Layer (ElbowLayer a b) L₁ L₂}
    {h : Layer (ElbowLayer a b) L₂ (x :: y :: L)}
    (m : ElbowMove a b (.cons f (.cons g (.single h))) (.nil (x :: y :: L))) :
    (ElbowMove.trans
        (.prepend f (.prepend g (.prepend h (.symm (.ofMove (.involution x y L))))))
        (.trans (.append (.append m (.single (.swap x y L))) (.single (.swap y x L)))
          (.ofMove (.involution x y L)))).eval d = m.eval d := by
  ext
  simp only [ElbowMove.eval, Layers.evalAppend, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv,
    Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom]
  generalize m.eval d = κ
  generalize (Move.involution (G := ElbowLayer a b) x y L).eval obj (ElbowLayer.eval obj e c) = ι
  dsimp only [Layers.eval, Layer.eval] at κ ι ⊢
  generalize Layer.eval obj _ f = F at κ ⊢
  generalize Layer.eval obj _ g = G at κ ⊢
  generalize Layer.eval obj _ h = K at κ ⊢
  generalize swapHead (obj x) (obj y) (nest obj L) = S at ι ⊢
  generalize swapHead (obj y) (obj x) (nest obj L) = S' at ι ⊢
  calc
    _ = 𝟙 _ ⊗≫ ((F ≫ G ≫ K ≫ 𝟙 _) ◁ ι.inv ≫ κ.hom ▷ (S ≫ S' ≫ 𝟙 _)) ⊗≫ ι.hom := by bicategory
    _ = 𝟙 _ ⊗≫ κ.hom ⊗≫ (ι.inv ≫ ι.hom) := by rw [whisker_exchange]; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- A word carrying a second letter to the front begins, up to a regauging, with the exchange of
the first pair. -/
theorem SwapWord.exists_partner (hab : a ≠ b) {P : List Unit} {L : List O}
    (w : SwapWord (pairList a b P) (b :: L)) :
    ∃ (P' : List Unit) (g : SwapWord P (() :: P')) (u : SwapWord (a :: pairList a b P') L),
      Nonempty (SwapMove
        (.comp (g.double a b) (.comp (.swap a b (pairList a b P')) (.lift b u))) w) := by
  obtain ⟨i, hi⟩ := w.position_bijective.2 0
  have hib : (pairList a b P)[i]? = some b := by rw [← w.getElem?_position i, hi]; rfl
  obtain ⟨k, hk, hk'⟩ := getElem?_pairList P hib
  obtain ⟨rfl, -⟩ : i = 2 * k + 1 ∧ b = b := hk'.resolve_left fun h => hab h.2.symm
  obtain ⟨P₁, Q, rfl⟩ := exists_pick P hk
  let g : SwapWord P (() :: P₁) := Q.bring
  let w₁ := SwapWord.comp (g.double a b).reverse w
  have h₁ : w₁.position 1 = 0 := by
    have := congrFun (regauge g w).position_eq (2 * Q.index + 1)
    simpa [g, w₁, position, (position_double g _).2, Q.position_bring, hi] using this
  let w₂ := SwapWord.comp (.swap b a (pairList a b P₁)) w₁
  obtain ⟨u, ⟨m⟩⟩ := exists_move_lift (L' := L) w₂ (by simp [w₂, position, h₁])
  exact ⟨P₁, g, u, ⟨.trans (.whiskerLeft _ (.trans (.whiskerLeft _ m.symm)
    (.trans (.symm (.assoc _ _ _))
      (.trans (.whiskerRight (.involution a b _) _) (.leftUnit _))))) (regauge g w)⟩⟩

namespace PairNormal

variable {φ' : zigzagFst e (c ≫ braiding (obj a) (obj b)) ≅ 𝟙 (obj a)}
  {φ : zigzagSnd e (c ≫ braiding (obj a) (obj b)) ≅ 𝟙 (obj b)}

/-- If the zigzag behind `a` is the zigzag behind an exchange up to robust moves, then the zigzag is
compatible at the exchanged pair at the front. -/
theorem compatibleAt_zigzagSnd_swap (H : GaugeCoherent obj c) (hφ : CancelNatural φ) (hab : a ≠ b)
    (n : ℕ) (P : List Unit)
    (A : ElbowMove a b
      ((Layers.cons (.of (.coev (b :: pairList a b P))) (.cons (.swap a b (b :: pairList a b P))
        (.single (.cons b (.of (.ev (pairList a b P))))))).lift a)
      (.cons (.swap a b (pairList a b P)) (.cons (.of (.coev (b :: a :: pairList a b P)))
        (.cons (.swap a b (b :: a :: pairList a b P))
          (.cons (.cons b (.of (.ev (a :: pairList a b P))))
            (.single (.swap b a (pairList a b P))))))))
    (hA : IsRobust φ (A.eval (ElbowIsos.ofCusps φ' φ)))
    (he : (ElbowMove.lift a (.zigzagSnd (a := a) (b := b) (pairList a b P))).eval
        (ElbowIsos.ofCusps φ' φ) =
      (ElbowMove.trans A (.trans
        (.prepend (.swap a b (pairList a b P))
          (.append (.zigzagSnd (a := a) (b := b) (a :: pairList a b P))
            (.single (.swap b a (pairList a b P)))))
        (.ofMove (.involution a b (pairList a b P))))).eval (ElbowIsos.ofCusps φ' φ)) :
    CompatibleAt φ (⟨n, () :: P, .swap a b _⟩ : PairNormal a b (b :: a :: pairList a b P))
      ((ElbowMove.zigzagSnd (a := a) (b := b) (a :: pairList a b P)).eval
        (ElbowIsos.ofCusps φ' φ)) := by
  let Z := pairList a b P
  let d : ElbowIsos obj a b e c := ElbowIsos.ofCusps φ' φ
  let N : PairNormal a b (a :: b :: Z) := ⟨n, () :: P, .id _⟩
  let ζ := ElbowMove.zigzagSnd (a := a) (b := b) (a :: Z)
  have hi : ∀ x y K, IsRobust φ
      ((ElbowMove.ofMove (.involution x y K) : ElbowMove a b _ _).eval d) :=
    fun x y K => isRobust_involution H hφ x y K
  have h₁ : CompatibleAt φ N
      ((ElbowMove.prepend (.swap a b Z) (.append ζ (.single (.swap b a Z)))).eval d) := by
    convert CompatibleAt.trans hab (CompatibleAt.symm H (Compatible.compatibleAt hA.compatible N))
      (CompatibleAt.trans hab
        (show CompatibleAt φ N ((ElbowMove.lift a (.zigzagSnd (a := a) (b := b) Z)).eval d) from
          compatibleAt_lift_zigzagSnd H hφ φ' n P)
        (CompatibleAt.symm H (Compatible.compatibleAt (hi a b Z).compatible N))) using 1
    rw [he]
    ext
    simp [ElbowMove.eval, d, ζ, Z]
  have h₂ := CompatibleAt.append H hφ hab
    (CompatibleAt.of_prepend ((IsExchangeLayer.swap a b Z).steps N) h₁) (.single (.swap a b Z))
  refine CompatibleAt.of_related H hφ hab
    (K := N.appendWord (.swap a b Z)) (Related.moveWord (.symm (.leftUnit _))) ?_
  rw [← eval_append_involution d ζ]
  exact CompatibleAt.trans hab
    (Compatible.compatibleAt
      ((((((hi b a Z).moveSymm H).movePrepend H hφ hab _).movePrepend H hφ hab _).movePrepend H
        hφ hab _).compatible) _)
    (CompatibleAt.trans hab h₂ (Compatible.compatibleAt (hi b a Z).compatible _))

/-- The zigzag on the second letter is compatible with reduction, given that it is at exchanged
pairs at the front. -/
theorem compatible_zigzagSnd (H : GaugeCoherent obj c) (hφ : CancelNatural φ) (hab : a ≠ b)
    (hslide : ∀ (x y : O) {L L' : List O} (f : Layer (ElbowLayer a b) L L'),
      IsRobust φ ((Move.slide x y f).eval obj (ElbowLayer.eval obj e c)))
    (h : ∀ (n : ℕ) (P : List Unit),
      CompatibleAt φ (⟨n, () :: P, .swap a b _⟩ : PairNormal a b (b :: a :: pairList a b P))
        ((ElbowMove.zigzagSnd (a := a) (b := b) (a :: pairList a b P)).eval
          (ElbowIsos.ofCusps φ' φ)))
    (L : List O) :
    Compatible φ ((ElbowMove.zigzagSnd (a := a) (b := b) L).eval (ElbowIsos.ofCusps φ' φ)) := by
  refine compatible_iff.2 ?_
  rintro ⟨n, P, w⟩
  obtain ⟨P', g, u, ⟨m⟩⟩ := w.exists_partner hab
  exact CompatibleAt.of_related H hφ hab (.mk (.refl n) g m)
    (CompatibleAt.zigzagSnd_word H hφ hab hslide u (h n P'))

end PairNormal

end Canon.SymmetricMonoidalBicategoryData
