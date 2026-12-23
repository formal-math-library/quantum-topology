import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.CompatibleAt
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.Heads.Outside
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.Heads.RobustMoves

/-!
# Interchange of a removal at pairs reaching outside

At a normal form where one letter of a removed pair at the head is paired with the first letter
behind it, the interchange of the removal with a layer further to the right is compatible with
reduction.

## Main results

* `PairNormal.compatibleAt_natEv_outsideSnd`, `PairNormal.compatibleAt_natEv_outsideFst`: the two
  cases.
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

/-- The straightening next to a further second letter is robust. -/
theorem isRobust_cancelSnd (H : GaugeCoherent obj c) (hφ : CancelNatural φ) (hab : a ≠ b)
    (hR : RobustMoves φ (ElbowIsos.ofCusps φ' φ)) (L : List O) :
    IsRobust φ ((ElbowMove.cancelSnd a b L).eval (ElbowIsos.ofCusps φ' φ)) :=
  (((hR.ofMove _).moveAppend H hφ hab _).moveTrans hab
    ((hR.slideEv b L).movePrepend H hφ hab _)).movePrepend H hφ hab _ |>.moveTrans hab
    (hR.zigzagSnd L)

/-- The composite interchange past a pair with its second letter outside is robust. -/
theorem isRobust_outsideSnd (H : GaugeCoherent obj c) (hφ : CancelNatural φ) (hab : a ≠ b)
    (hR : RobustMoves φ (ElbowIsos.ofCusps φ' φ)) {K K' : List O}
    (g : Layer (ElbowLayer a b) K K') :
    IsRobust φ ((ElbowMove.outsideSnd g).eval (ElbowIsos.ofCusps φ' φ)) :=
  ((((hR.ofMove _).moveLift a).moveAppend H hφ hab _).movePrepend H hφ hab _).moveTrans hab
    ((((hR.natCoev _).moveSymm H).moveAppend H hφ hab _).moveTrans hab
      (((isRobust_cancelSnd H hφ hab hR K').movePrepend H hφ hab _).moveTrans hab
        (((isRobust_cancelSnd H hφ hab hR K).moveAppend H hφ hab _).moveSymm H)))

/-- The composite interchange past a pair with its first letter outside is robust. -/
theorem isRobust_outsideFst (H : GaugeCoherent obj c) (hφ : CancelNatural φ) (hab : a ≠ b)
    (hR : RobustMoves φ (ElbowIsos.ofCusps φ' φ)) {K K' : List O}
    (g : Layer (ElbowLayer a b) K K') :
    IsRobust φ ((ElbowMove.outsideFst g).eval (ElbowIsos.ofCusps φ' φ)) :=
  ((((hR.ofMove _).moveLift a).moveAppend H hφ hab _).movePrepend H hφ hab _).moveTrans hab
    (((((hR.natCoev g).moveSymm H).moveLift a).moveAppend H hφ hab _).moveTrans hab
      (((hR.zigzagFst K').movePrepend H hφ hab _).moveTrans hab
        (((hR.zigzagFst K).moveAppend H hφ hab _).moveSymm H)))

/-- The interchange is compatible where the second letter of the head pair is just behind it,
if the composite of other moves is compatible. -/
theorem compatibleAt_natEv_outsideSnd_of_compatible (H : GaugeCoherent obj c)
    (hφ : CancelNatural φ) (hab : a ≠ b) {K K' : List O} (g : Layer (ElbowLayer a b) K K')
    (h : Compatible φ ((ElbowMove.outsideSnd g).eval (ElbowIsos.ofCusps φ' φ)))
    (n : ℕ) (P : List Unit)
    (r : SwapWord (a :: b :: pairList a b P) (b :: K)) (hr : r.position 1 = 0) :
    CompatibleAt φ (crossed n P r)
      ((ElbowMove.natEv (.cons b g)).eval (ElbowIsos.ofCusps φ' φ)) := by
  obtain ⟨m⟩ := SwapMove.nonempty_of_position_eq
    (p := SwapWord.comp ((SwapWord.id (() :: () :: P)).double a b)
      (.comp (.comp (.lift a (.lift b (.comp r (.id (b :: K))))) (.id _)) (.lift a (.swap b b K))))
    (q := SwapWord.comp (pairCross a b (pairList a b P)) (.lift a (.lift b r))) (by
      have hne : ∀ i, i ≠ 1 → r.position i ≠ 0 := fun i hi h =>
        hi (r.position_bijective.1 (h.trans hr.symm))
      funext i
      match i with
      | 0 => simp [SwapWord.position, Equiv.swap_apply_def]
      | 1 => simp [SwapWord.position, Equiv.swap_apply_def, hr]
      | 2 => simp [SwapWord.position, Equiv.swap_apply_def, hne 0]
      | 3 => simp [SwapWord.position, Equiv.swap_apply_def, hr]
      | i + 4 => simp [SwapWord.position, Equiv.swap_apply_def, hne (i + 2)])
  refine CompatibleAt.of_related H hφ hab (.mk (.refl n) (.id _) m) ?_
  refine CompatibleAt.of_prepend (N := ⟨n, () :: () :: P,
      .comp (.lift a (.lift b (.comp r (.id (b :: K))))) (.id _)⟩)
    (f := Layer.cons a (Layer.swap b b K)) (.mk (.word _ _)) ?_
  refine CompatibleAt.of_prepend (N := ⟨n, () :: P, r⟩) (f := Layer.of (.coev (b :: K)))
    (.mk (.coev _ _ _)) ?_
  have h' : CompatibleAt φ (⟨n, () :: P, r⟩ : PairNormal a b (b :: K)) _ :=
    Compatible.compatibleAt @h _
  rw [eval_outsideSnd] at h'
  exact @h'

/-- The interchange is compatible where the second letter of the head pair is just behind it. -/
theorem compatibleAt_natEv_outsideSnd (H : GaugeCoherent obj c) (hφ : CancelNatural φ)
    (hab : a ≠ b) (hR : RobustMoves φ (ElbowIsos.ofCusps φ' φ)) {K K' : List O}
    (g : Layer (ElbowLayer a b) K K') (n : ℕ) (P : List Unit)
    (r : SwapWord (a :: b :: pairList a b P) (b :: K)) (hr : r.position 1 = 0) :
    CompatibleAt φ (crossed n P r)
      ((ElbowMove.natEv (.cons b g)).eval (ElbowIsos.ofCusps φ' φ)) :=
  compatibleAt_natEv_outsideSnd_of_compatible H hφ hab g
    (isRobust_outsideSnd H hφ hab hR g).compatible n P r hr

/-- The interchange is compatible where the first letter of the head pair is just behind it. -/
theorem compatibleAt_natEv_outsideFst (H : GaugeCoherent obj c) (hφ : CancelNatural φ)
    (hab : a ≠ b) (hR : RobustMoves φ (ElbowIsos.ofCusps φ' φ)) {K K' : List O}
    (g : Layer (ElbowLayer a b) K K') (n : ℕ) (P : List Unit)
    (r : SwapWord (a :: b :: pairList a b P) (a :: K)) (hr : r.position 0 = 0) :
    CompatibleAt φ (crossed n P r)
      ((ElbowMove.natEv (.cons a g)).eval (ElbowIsos.ofCusps φ' φ)) := by
  obtain ⟨m⟩ := SwapMove.nonempty_of_position_eq
    (p := SwapWord.comp ((SwapWord.swap () () P).double a b)
      (.comp (.comp (.lift a (.lift b (.comp r (.lift a (.id K)))))
        (.comp (.comp (.lift a (.swap b a K)) (.swap a a (b :: K))) (.lift a (.id _))))
        (.lift a (.swap a b K))))
    (q := SwapWord.comp (pairCross a b (pairList a b P)) (.lift a (.lift b r))) (by
      have hne : ∀ i, i ≠ 0 → r.position i ≠ 0 := fun i hi h =>
        hi (r.position_bijective.1 (h.trans hr.symm))
      funext i
      match i with
      | 0 => simp [SwapWord.position, Equiv.swap_apply_def, hr]
      | 1 =>
        obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (hne 1 Nat.one_ne_zero)
        simp [SwapWord.position, Equiv.swap_apply_def, hj]
      | 2 => simp [SwapWord.position, Equiv.swap_apply_def, hr]
      | 3 => simp [SwapWord.position, Equiv.swap_apply_def]
      | i + 4 =>
        obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (hne (i + 2) (by omega))
        simp [SwapWord.position, Equiv.swap_apply_def, hj])
  refine CompatibleAt.of_related H hφ hab (.mk (.refl n) (.swap () () P) m) ?_
  refine CompatibleAt.of_prepend (N := ⟨n, () :: () :: P,
      .comp (.lift a (.lift b (.comp r (.lift a (.id K)))))
        (.comp (.comp (.lift a (.swap b a K)) (.swap a a (b :: K))) (.lift a (.id _)))⟩)
    (f := Layer.cons a (Layer.swap a b K)) (.mk (.word _ _)) ?_
  refine CompatibleAt.of_prepend (N := ⟨n, () :: P, r⟩) (f := Layer.cons a (Layer.of (.coev K)))
    (.mk (.coev _ _ _)) ?_
  have h : CompatibleAt φ (⟨n, () :: P, r⟩ : PairNormal a b (a :: K)) _ :=
    compatible_iff.1 (isRobust_outsideFst H hφ hab hR g).compatible _
  rw [eval_outsideFst] at h
  exact @h

end PairNormal

end Canon.SymmetricMonoidalBicategoryData
