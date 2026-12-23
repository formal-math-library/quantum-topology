import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.Heads.CircleCoev
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.Heads.NatCoevLift
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.Heads.OutsideFar

/-!
# A removal interchanges compatibly with an insertion

Where the removed letters belong to one pair this is the passage of a circle past an insertion.
Otherwise the second letter has its partner behind the pair. That partner is brought to the front,
where the interchange is a composite of the other moves.

## Main results

* `PairNormal.compatible_natEv_coev`: the interchange is compatible with reduction.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory SymmetricMonoidalBicategory

universe w v u o

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  {O : Type o} {obj : O → M} {a b : O} {e : tensorObj (obj a) (obj b) ⟶ unit}
  {c : unit ⟶ tensorObj (obj a) (obj b)}
  {φ' : zigzagFst e (c ≫ braiding (obj a) (obj b)) ≅ 𝟙 (obj a)}
  {φ : zigzagSnd e (c ≫ braiding (obj a) (obj b)) ≅ 𝟙 (obj b)}

namespace PairNormal

/-- The straightening next to a further second letter is compatible if the zigzag is. -/
theorem compatible_cancelSnd (H : GaugeCoherent obj c) (hφ : CancelNatural φ) (hab : a ≠ b)
    (hz : ∀ L : List O,
      Compatible φ ((ElbowMove.zigzagSnd (a := a) (b := b) L).eval (ElbowIsos.ofCusps φ' φ)))
    (L : List O) :
    Compatible φ ((ElbowMove.cancelSnd a b L).eval (ElbowIsos.ofCusps φ' φ)) := by
  have h := IsRobust.prepend H hφ hab (.of (.coev (b :: L))) (IsRobust.trans hab
    (IsRobust.append H hφ hab (IsRobust.symm H (isRobust_involution H hφ a b (b :: L)))
      (.cons (.cons a (.swap b b L)) (.single (.of (.ev (b :: L))))))
    (IsRobust.prepend H hφ hab (.swap a b (b :: L)) (isRobust_slideEv (φ' := φ') H hφ hab b L)))
  rw [compatible_iff]
  intro N
  exact CompatibleAt.trans hab (Compatible.compatibleAt h.compatible N)
    (Compatible.compatibleAt (hz L) N)

/-- The composite of other moves next to a second letter is compatible, for an insertion. -/
theorem compatible_outsideSnd_coev (H : GaugeCoherent obj c) (hφ : CancelNatural φ) (hab : a ≠ b)
    (hslide : ∀ (x y : O) {L L' : List O} (f : Layer (ElbowLayer a b) L L'),
      IsRobust φ ((Move.slide x y f).eval obj (ElbowLayer.eval obj e c)))
    (hz : ∀ L : List O,
      Compatible φ ((ElbowMove.zigzagSnd (a := a) (b := b) L).eval (ElbowIsos.ofCusps φ' φ)))
    (K : List O) :
    Compatible φ
      ((ElbowMove.outsideSnd (.of (.coev (a := a) (b := b) K))).eval
        (ElbowIsos.ofCusps φ' φ)) := by
  let g : Layer (ElbowLayer a b) K (a :: b :: K) := .of (.coev K)
  have h₁ := IsRobust.prepend H hφ hab (.of (.coev (b :: K)))
    (IsRobust.append H hφ hab ((hslide b b g).lift a)
      (.single (.of (.ev (b :: a :: b :: K)))))
  rw [compatible_iff]
  intro N
  refine CompatibleAt.trans hab (Compatible.compatibleAt h₁.compatible N)
    (CompatibleAt.trans hab ?_ (CompatibleAt.trans hab ?_ (CompatibleAt.symm H ?_)))
  · exact Compatible.compatibleAt (Compatible.append H hφ hab
      (Compatible.symm H (compatible_natCoev_cons_coev H hφ hab b K)) _) N
  · exact Compatible.compatibleAt (Compatible.prepend H hφ hab _
      (compatible_cancelSnd H hφ hab hz _)) N
  · exact Compatible.compatibleAt (Compatible.append H hφ hab
      (compatible_cancelSnd H hφ hab hz K) _) N

/-- A removal interchanges compatibly with an insertion at two crossed pairs. -/
theorem compatibleAt_natEv_coev_crossed (H : GaugeCoherent obj c) (hφ : CancelNatural φ)
    (hab : a ≠ b)
    (hslide : ∀ (x y : O) {L L' : List O} (f : Layer (ElbowLayer a b) L L'),
      IsRobust φ ((Move.slide x y f).eval obj (ElbowLayer.eval obj e c)))
    (hz : ∀ L : List O,
      Compatible φ ((ElbowMove.zigzagSnd (a := a) (b := b) L).eval (ElbowIsos.ofCusps φ' φ))) :
    ∀ (j : ℕ) (K : List O) (n : ℕ) (P : List Unit) (r : SwapWord (a :: b :: pairList a b P) K),
      r.position 1 = j → K[j]? = some b →
      CompatibleAt φ (crossed n P r)
        ((ElbowMove.natEv (.of (.coev (a := a) (b := b) K))).eval (ElbowIsos.ofCusps φ' φ))
  | 0, [], _, _, _, _, hK => by simp at hK
  | 0, y :: K, n, P, r, hr, hK => by
    obtain rfl : y = b := by simpa using hK
    rw [← evHeadPathIso_single]
    refine compatibleAt_evHeadPathIso_congr H hφ hab
      (isRobust_slideCoev (φ' := φ') H hφ hab y K) ?_
    obtain ⟨N₂, θ₂, hs⟩ := Steps.exists_of_ne (e := e) (c := c) (φ := φ) hab (crossed n P r)
      (Layer.cons a (Layer.cons y (Layer.cons y (Layer.of (ElbowLayer.coev K)))))
    refine compatibleAt_evHeadPathIso_cons H hφ hab hs
      (compatibleAt_natEv_outsideSnd_of_compatible H hφ hab _
        (compatible_outsideSnd_coev H hφ hab hslide hz K) n P r hr) ?_
    refine compatibleAt_evHeadPathIso_cons (d := ElbowIsos.ofCusps φ' φ) H hφ hab
      (.mk (.word _ _))
      (Compatible.compatibleAt
        (isRobust_natEv H hφ hab (IsExchangeLayer.swap y a (y :: K)) _).compatible _) ?_
    rw [evHeadPathIso_single (ElbowIsos.ofCusps φ' φ)]
    exact Compatible.compatibleAt
      (isRobust_natEv H hφ hab
        ((IsExchangeLayer.swap (obj := obj) (e := e) (c := c) y y K).cons a) _).compatible _
  | j + 1, K, n, P, r, hr, hK => by
    obtain ⟨K', f, v, ι, g, v', ι', m, hf, hg, hm, hK', hv⟩ :=
      exists_exchange H hφ (d := ElbowIsos.ofCusps φ' φ) j K hK
    have hη := (IsRobust.append H hφ hab (isRobust_natCoev H hφ hab hf (ElbowIsos.ofCusps φ' φ))
      (.single (.cons a (.cons b g)))).trans hab
      (IsRobust.prepend H hφ hab (.of (.coev K)) ((hm.lift b).lift a))
    rw [← evHeadPathIso_single]
    refine compatibleAt_evHeadPathIso_congr H hφ hab hη ?_
    refine compatibleAt_evHeadPathIso_cons (d := ElbowIsos.ofCusps φ' φ) H hφ hab
      (((hf.cons b).cons a).steps _)
      (Compatible.compatibleAt (isRobust_natEv H hφ hab hf _).compatible _) ?_
    obtain ⟨ρ, hρ⟩ := related_crossed_appendWord (e := e) (c := c) n P r v
    have ih := compatibleAt_natEv_coev_crossed H hφ hab hslide hz j K' n P (.comp r v)
      (by simp [SwapWord.position, hr, hv]) hK'
    obtain ⟨N₂, θ₂, hs⟩ := Steps.exists_of_ne (e := e) (c := c) (φ := φ) hab
      ((crossed n P r).appendWord (.lift a (.lift b v)))
      (Layer.cons a (Layer.cons b (Layer.of (ElbowLayer.coev K'))))
    refine compatibleAt_evHeadPathIso_cons H hφ hab hs (CompatibleAt.of_related H hφ hab hρ ih) ?_
    rw [evHeadPathIso_single (ElbowIsos.ofCusps φ' φ)]
    exact Compatible.compatibleAt
      (isRobust_natEv H hφ hab ((hg.cons b).cons a) _).compatible _

/-- A removal interchanges compatibly with the insertion of a pair. -/
theorem compatible_natEv_coev (H : GaugeCoherent obj c) (hφ : CancelNatural φ) (hab : a ≠ b)
    (hslide : ∀ (x y : O) {L L' : List O} (f : Layer (ElbowLayer a b) L L'),
      IsRobust φ ((Move.slide x y f).eval obj (ElbowLayer.eval obj e c)))
    (hz : ∀ L : List O,
      Compatible φ ((ElbowMove.zigzagSnd (a := a) (b := b) L).eval (ElbowIsos.ofCusps φ' φ)))
    (K : List O) :
    Compatible φ
      ((ElbowMove.natEv (.of (.coev (a := a) (b := b) K))).eval (ElbowIsos.ofCusps φ' φ)) := by
  rw [compatible_iff]
  rintro ⟨n, P, w⟩
  rcases w.exists_partners hab with ⟨P', g, r, ⟨m⟩⟩ | ⟨P', g, r, ⟨m⟩⟩
  · exact CompatibleAt.of_related H hφ hab (K := (⟨n, P', r⟩ : PairNormal a b K).addPair)
      (.mk (.refl n) g m) (compatibleAt_natEv_coev_addPair H hφ hab _ _)
  · exact CompatibleAt.of_related H hφ hab (K := crossed n P' r) (.mk (.refl n) g m)
      (compatibleAt_natEv_coev_crossed H hφ hab hslide hz _ K n P' r rfl
        (by simpa using r.getElem?_position 1))

end PairNormal

end Canon.SymmetricMonoidalBicategoryData
