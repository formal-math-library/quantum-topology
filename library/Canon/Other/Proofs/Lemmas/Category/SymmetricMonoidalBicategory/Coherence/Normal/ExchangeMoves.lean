import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.Exchanges
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.Heads.Outside
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.SlideShifted

/-!
# Moves of exchanges are robust

The cancellation of two exchanges and the braid move are moves of words read on their paths, and
the slide past a layer is robust. Hence every move of exchanges names a robust cell.

## Main results

* `PairNormal.isRobust_ofMove`: every move of exchanges is robust.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory SymmetricMonoidalBicategory

universe w v u o

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  {O : Type o} {obj : O → M} {a b : O} {e : tensorObj (obj a) (obj b) ⟶ unit}
  {c : unit ⟶ tensorObj (obj a) (obj b)}
  {φ : zigzagSnd e (c ≫ braiding (obj a) (obj b)) ≅ 𝟙 (obj b)}

/-- A lifted exchange with the identity behind it. -/
theorem evalLift_single {G : List O → List O → Type*}
    {hom : ∀ {L L' : List O}, G L L' → (nest obj L ⟶ nest obj L')} (x : O) {L L' : List O}
    (f : Layer G L L') :
    (Layers.single f).evalLift obj hom x =
      ρ_ _ ≪≫ tensorIso (Iso.refl _) (ρ_ (f.eval obj hom)).symm := by
  ext
  change _ = _ ≫ tensorHom₂ (𝟙 (𝟙 (obj x))) (ρ_ (f.eval obj hom)).inv
  rw [← compTensorLeft_comp_id (obj x) (f.eval obj hom), Category.assoc, Category.assoc,
    ← HomFunctor.tensorHom₂_comp, Iso.hom_inv_id, Category.comp_id, HomFunctor.tensorHom₂_id,
    Category.comp_id]
  rfl

/-- A layer in front of a named path. -/
theorem single_comp_conj {B : Type u} [Bicategory.{w, v} B] {x y z : B} {F : x ⟶ y}
    {P P' : y ⟶ z} (k : P' ≅ P) :
    whiskerRightIso (ρ_ F).symm P' ≪≫ whiskerLeftIso (F ≫ 𝟙 y) k ≪≫
        (whiskerLeftIso F (λ_ P).symm ≪≫ (α_ F (𝟙 y) P).symm).symm = whiskerLeftIso F k := by
  ext
  dsimp [whiskerLeftIso, whiskerRightIso]
  bicategory

namespace PairNormal

/-- The cancellation of two exchanges is robust. -/
theorem isRobust_involution (H : GaugeCoherent obj c) (hφ : CancelNatural φ) (x y : O)
    (L : List O) :
    IsRobust φ ((Move.involution (G := ElbowLayer a b) x y L).eval obj
      (ElbowLayer.eval obj e c)) := by
  convert isRobust_move H hφ (SwapMove.involution x y L) using 1
  ext
  simp only [Move.eval, SwapWord.pathIso, SwapMove.eval, Layers.evalAppend]
  dsimp [whiskerLeftIso, whiskerRightIso]
  bicategory

/-- The braid move is robust. -/
theorem isRobust_braid (H : GaugeCoherent obj c) (hφ : CancelNatural φ) (x y z : O)
    (L : List O) :
    IsRobust φ ((Move.braid (G := ElbowLayer a b) x y z L).eval obj
      (ElbowLayer.eval obj e c)) := by
  have hl : ∀ (u p q : O) (K : List O),
      tensorIso (Iso.refl (𝟙 (obj u))) (ρ_ ((SwapWord.swap p q K).eval obj)).symm ≪≫
        ((SwapWord.swap p q K).path.evalLift obj (ElbowLayer.eval obj e c) u).symm =
      (ρ_ (tensorHom (𝟙 (obj u)) ((SwapWord.swap p q K).eval obj))).symm := by
    intro u p q K
    rw [evalLift_single, Iso.trans_symm, ← Iso.trans_assoc, Iso.self_symm_id, Iso.refl_trans]
  convert isRobust_move H hφ (SwapMove.braid x y z L) using 1
  simp only [SwapWord.pathIso, hl, Layers.evalAppend, single_comp_conj]
  ext
  simp only [Move.eval, SwapMove.eval, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerLeftIso_inv, Iso.symm_inv]

/-- Every move of exchanges is robust. -/
theorem isRobust_ofMove (H : GaugeCoherent obj c) (hφ : CancelNatural φ) (hab : a ≠ b)
    (hev : SlideTwiceEv obj e) (hcoev : SlideTwiceCoev obj c) {L L' : List O}
    {p q : Layers (ElbowLayer a b) L L'} (m : Move p q) :
    IsRobust φ (m.eval obj (ElbowLayer.eval obj e c)) := by
  induction m with
  | involution x y L => exact isRobust_involution H hφ x y L
  | slide x y f => exact isRobust_slide H hφ hab hev hcoev x y f
  | braid x y z L => exact isRobust_braid H hφ x y z L
  | refl p => exact isRobust_refl H hφ p
  | symm _ ih => exact ih.symm H
  | trans _ _ ih ih' => exact ih.trans hab ih'
  | prepend f _ ih => exact ih.prepend H hφ hab f
  | append _ r ih => exact ih.append H hφ hab r
  | lift x _ ih => exact ih.lift x

end PairNormal

end Canon.SymmetricMonoidalBicategoryData
