import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.Exchanges

/-!
# Robustness of the moves other than the interchange of two removals

All cells of moves with elbows are robust once those of the generating moves are. The interchange
of two removals is treated last, from the robustness of the others.

## Main definitions

* `PairNormal.RobustMoves`: the generating moves other than that interchange are robust.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory SymmetricMonoidalBicategory

universe w v u o

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  {O : Type o} {obj : O → M} {a b : O} {e : tensorObj (obj a) (obj b) ⟶ unit}
  {c : unit ⟶ tensorObj (obj a) (obj b)}

namespace PairNormal

/-- The generating moves other than the interchange of two removals name robust cells. -/
structure RobustMoves (φ : zigzagSnd e (c ≫ braiding (obj a) (obj b)) ≅ 𝟙 (obj b))
    (d : ElbowIsos obj a b e c) : Prop where
  /-- Moves of exchanges. -/
  ofMove {L L' : List O} {p q : Layers (ElbowLayer a b) L L'} (m : Move p q) :
    IsRobust φ ((ElbowMove.ofMove m).eval d)
  /-- An insertion commutes with a layer. -/
  natCoev {L L' : List O} (f : Layer (ElbowLayer a b) L L') :
    IsRobust φ ((ElbowMove.natCoev f).eval d)
  /-- A removal commutes with an exchange. -/
  natEv {L L' : List O} {f : Layer (ElbowLayer a b) L L'} {v : SwapWord L L'}
    {ι : v.eval obj ≅ f.eval obj (ElbowLayer.eval obj e c)} (h : IsExchangeLayer obj e c f v ι) :
    IsRobust φ ((ElbowMove.natEv f).eval d)
  /-- A letter slides past a removed pair. -/
  slideEv (x : O) (L : List O) : IsRobust φ ((ElbowMove.slideEv (a := a) (b := b) x L).eval d)
  /-- The zigzag on the first letter. -/
  zigzagFst (L : List O) : IsRobust φ ((ElbowMove.zigzagFst (a := a) (b := b) L).eval d)
  /-- The zigzag on the second letter. -/
  zigzagSnd (L : List O) : IsRobust φ ((ElbowMove.zigzagSnd (a := a) (b := b) L).eval d)

variable {φ : zigzagSnd e (c ≫ braiding (obj a) (obj b)) ≅ 𝟙 (obj b)}
  {d : ElbowIsos obj a b e c}

/-- A robust move with a letter in front is robust. -/
theorem IsRobust.moveLift {L L' : List O} {p q : Layers (ElbowLayer a b) L L'}
    {m : ElbowMove a b p q} (h : IsRobust φ (m.eval d)) (x : O) :
    IsRobust φ ((ElbowMove.lift x m).eval d) :=
  h.lift x

/-- A robust move undone is robust. -/
theorem IsRobust.moveSymm (H : GaugeCoherent obj c) {L L' : List O}
    {p q : Layers (ElbowLayer a b) L L'} {m : ElbowMove a b p q} (h : IsRobust φ (m.eval d)) :
    IsRobust φ ((ElbowMove.symm m).eval d) :=
  IsRobust.symm H h

/-- Robust moves one after the other are robust. -/
theorem IsRobust.moveTrans (hab : a ≠ b) {L L' : List O} {p q r : Layers (ElbowLayer a b) L L'}
    {m : ElbowMove a b p q} {n : ElbowMove a b q r} (h : IsRobust φ (m.eval d))
    (h' : IsRobust φ (n.eval d)) : IsRobust φ ((ElbowMove.trans m n).eval d) :=
  IsRobust.trans hab h h'

/-- A robust move behind a layer is robust. -/
theorem IsRobust.movePrepend (H : GaugeCoherent obj c) (hφ : CancelNatural φ) (hab : a ≠ b)
    {L L' L'' : List O} {p q : Layers (ElbowLayer a b) L' L''} {m : ElbowMove a b p q}
    (h : IsRobust φ (m.eval d)) (f : Layer (ElbowLayer a b) L L') :
    IsRobust φ ((ElbowMove.prepend f m).eval d) :=
  IsRobust.prepend H hφ hab f h

/-- A robust move in front of a path is robust. -/
theorem IsRobust.moveAppend (H : GaugeCoherent obj c) (hφ : CancelNatural φ) (hab : a ≠ b)
    {L L' L'' : List O} {p q : Layers (ElbowLayer a b) L L'} {m : ElbowMove a b p q}
    (h : IsRobust φ (m.eval d)) (r : Layers (ElbowLayer a b) L' L'') :
    IsRobust φ ((ElbowMove.append m r).eval d) :=
  IsRobust.append H hφ hab h r

end PairNormal

end Canon.SymmetricMonoidalBicategoryData
