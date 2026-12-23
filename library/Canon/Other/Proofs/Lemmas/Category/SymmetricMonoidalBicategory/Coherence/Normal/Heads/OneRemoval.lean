import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.Heads.NatCoevEv
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.Heads.NatEvInsertion
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.MovesRobust
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.Congruence

/-!
# Cells robust while at most one pair is removed

The cells between paths with equally many removals which are robust when that number is at most
one form a congruence. It contains the interchange of two removals for free, and the other slides
of elbows and exchanges once the zigzag on the second letter is robust. So pastings of slides
between paths with one removal are robust before the zigzag on the first letter is known to be.

## Main definitions

* `Layers.removals`: the number of removed pairs in a path.
* `PairNormal.IsRobustOneRemoval`.

## Main results

* `PairNormal.isLayerCongruence_isRobustOneRemoval`, and the three kinds of slides in it.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory SymmetricMonoidalBicategory

universe w v u o

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  {O : Type o} {obj : O → M} {a b : O} {e : tensorObj (obj a) (obj b) ⟶ unit}
  {c : unit ⟶ tensorObj (obj a) (obj b)}
  {φ' : zigzagFst e (c ≫ braiding (obj a) (obj b)) ≅ 𝟙 (obj a)}
  {φ : zigzagSnd e (c ≫ braiding (obj a) (obj b)) ≅ 𝟙 (obj b)}

/-- The number of pairs that a layer removes. -/
def Layer.removals : ∀ {L L' : List O}, Layer (ElbowLayer a b) L L' → ℕ
  | _, _, .swap _ _ _ => 0
  | _, _, .of (.ev _) => 1
  | _, _, .of (.coev _) => 0
  | _, _, .cons _ f => Layer.removals f

/-- The number of pairs that a path removes. -/
def Layers.removals : ∀ {L L' : List O}, Layers (ElbowLayer a b) L L' → ℕ
  | _, _, .nil _ => 0
  | _, _, .cons f p => f.removals + Layers.removals p

/-- Removals add up along a concatenation. -/
theorem Layers.removals_append {L L' L'' : List O} (p : Layers (ElbowLayer a b) L L')
    (q : Layers (ElbowLayer a b) L' L'') : (p.append q).removals = p.removals + q.removals := by
  induction p with
  | nil => simp [Layers.removals]
  | cons f p ih => simp [Layers.removals, ih, Nat.add_assoc]

/-- A letter put in front removes nothing. -/
theorem Layers.removals_lift (x : O) {L L' : List O} (p : Layers (ElbowLayer a b) L L') :
    (p.lift x).removals = p.removals := by
  induction p with
  | nil => rfl
  | cons f p ih => simp [Layers.removals, Layer.removals, ih]

/-- A layer that removes no pair does not shorten the list. -/
theorem Layer.length_le_of_removals {L L' : List O} (f : Layer (ElbowLayer a b) L L')
    (h : f.removals = 0) : L.length ≤ L'.length := by
  induction f with
  | swap x y L => simp
  | of g => cases g <;> simp_all [Layer.removals]; omega
  | cons x f ih => simpa using ih h

namespace PairNormal

variable (φ) in
/-- The two paths remove equally many pairs, and the cell is robust if that is at most one. -/
def IsRobustOneRemoval {L L' : List O} {p q : Layers (ElbowLayer a b) L L'}
    (κ : p.eval obj (ElbowLayer.eval obj e c) ≅ q.eval obj (ElbowLayer.eval obj e c)) : Prop :=
  p.removals = q.removals ∧ (p.removals ≤ 1 → IsRobust φ κ)

/-- These cells form a congruence. -/
theorem isLayerCongruence_isRobustOneRemoval (H : GaugeCoherent obj c) (hφ : CancelNatural φ)
    (hab : a ≠ b) :
    IsLayerCongruence (obj := obj) (hom := ElbowLayer.eval obj e c)
      (fun m => IsRobustOneRemoval φ m) where
  refl p := ⟨rfl, fun _ => isRobust_refl H hφ p⟩
  symm := fun ⟨e₁, h⟩ => ⟨e₁.symm, fun le => IsRobust.symm H (h (e₁ ▸ le))⟩
  trans := fun ⟨e₁, h⟩ ⟨e₂, h'⟩ =>
    ⟨e₁.trans e₂, fun le => IsRobust.trans hab (h le) (h' (e₁ ▸ le))⟩
  prepend f _ _ _ := fun ⟨e₁, h⟩ =>
    ⟨by simp [Layers.removals, e₁], fun le =>
      IsRobust.prepend H hφ hab f (h (Nat.le_trans (Nat.le_add_left _ _) le))⟩
  append r := fun ⟨e₁, h⟩ =>
    ⟨by simp [Layers.removals_append, e₁], fun le => IsRobust.append H hφ hab
      (h (Nat.le_trans (Nat.le_add_right _ _) (Layers.removals_append _ r ▸ le))) r⟩
  lift x := fun ⟨e₁, h⟩ =>
    ⟨by simp [Layers.removals_lift, e₁], fun le =>
      (h (Layers.removals_lift x _ ▸ le)).lift x⟩

/-- An exchange slides past every layer. -/
theorem isRobustOneRemoval_slide (H : GaugeCoherent obj c) (hab : a ≠ b)
    (hev : SlideTwiceEv obj e) (hcoev : SlideTwiceCoev obj c) (x y : O) {L L' : List O}
    (f : Layer (ElbowLayer a b) L L') :
    IsRobustOneRemoval φ ((Move.slide x y f).eval obj (ElbowLayer.eval obj e c)) :=
  ⟨by simp [Layers.removals, Layer.removals],
    fun _ => isRobust_slide H (cancelNatural H φ) hab hev hcoev x y f⟩

/-- A removal slides past every layer. -/
theorem isRobustOneRemoval_natEv (H : GaugeCoherent obj c) (hab : a ≠ b)
    (hev : SlideTwiceEv obj e) (hcoev : SlideTwiceCoev obj c)
    (hs : ∀ L, IsRobust φ
      ((ElbowMove.zigzagSnd (a := a) (b := b) L).eval (ElbowIsos.ofCusps φ' φ)))
    {L L' : List O} (f : Layer (ElbowLayer a b) L L') :
    IsRobustOneRemoval φ ((ElbowMove.natEv f).eval (ElbowIsos.ofCusps φ' φ)) := by
  refine ⟨by simp [Layers.removals, Layer.removals, Nat.add_comm], fun le => ?_⟩
  simp only [Layers.removals, Layer.removals] at le
  exact isRobust_natEv_of_length_le H (cancelNatural H φ) hab
    (fun x y _ _ f => isRobust_slide H (cancelNatural H φ) hab hev hcoev x y f)
    (fun L => (hs L).compatible) f (f.length_le_of_removals (by omega))

/-- An insertion slides past every layer. -/
theorem isRobustOneRemoval_natCoev (H : GaugeCoherent obj c) (hab : a ≠ b)
    (hev : SlideTwiceEv obj e) (hcoev : SlideTwiceCoev obj c)
    (hU : ∀ x y z : M, UnitPassSplits x y z)
    (hs : ∀ L, IsRobust φ
      ((ElbowMove.zigzagSnd (a := a) (b := b) L).eval (ElbowIsos.ofCusps φ' φ)))
    {L L' : List O} (f : Layer (ElbowLayer a b) L L') :
    IsRobustOneRemoval φ ((ElbowMove.natCoev f).eval (ElbowIsos.ofCusps φ' φ)) :=
  ⟨by simp [Layers.removals, Layer.removals, Nat.add_comm],
    fun _ => isRobust_natCoev_of_ev H hab hev hcoev
      (compatible_natCoev_ev H (cancelNatural H φ) hab hU hs) f⟩

end PairNormal

end Canon.SymmetricMonoidalBicategoryData
