/-
A comparison of systems of pieces which commutes with a paragraph commutes with it in contexts.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Generators.ContextTransfer
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.Coherence

/-!
# Comparisons of pieces and contexts

The extension of a comparison of words to sentences that commutes with a paragraph commutes with
it inside every context: gluing and union are natural in the paragraphs.  So values of a
generating 2-cell between its own source and target give its values between all sentences that
contain it.

## Main results

* `ShortProofs.TuraevViroExtended.Pieces.WordIso.commutes_paragraph`: commutation in a context.
-/

universe v v' u

open CategoryTheory Bicategory TensorProduct

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces.WordIso

variable {G₀ : Type u} {G₁ : FreeMonoidalCategory G₀ → FreeMonoidalCategory G₀ → Type u}
  {I : Type u} {k : Type*} [CommRing k]
  {G₂ : ∀ {a b : FreeMonoidalCategory G₀}, BinarySentence G₁ a b → BinarySentence G₁ a b → Type u}
  {S : PieceSystem.{v} I k G₂} {T : PieceSystem.{v'} I k G₂} (φ : WordIso S T)
  (hS : S.IsCoherent) (hT : T.IsCoherent)

include hS hT

/-- Commutation with two paragraphs one after the other gives that with their composite. -/
theorem commutes_hcomp {a b c : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ b c}
    {f' g' : BinarySentence G₁ a b} {p : Paragraph G₂ f g} {p' : Paragraph G₂ f' g'}
    (hp : φ.Commutes p) (hp' : φ.Commutes p') : φ.Commutes (p.hcomp p') := fun X Y v => by
  refine LinearMap.congr_fun (S.ext_glue
    (L := (φ.equiv _ X Y).toLinearMap ∘ₗ S.act (p.hcomp p') X Y)
    (L' := T.act (p.hcomp p') X Y ∘ₗ (φ.equiv _ X Y).toLinearMap) fun z v w => ?_) v
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [hS.act_hcomp, φ.equiv_glue, hp' X z, hp z Y, φ.equiv_glue, hT.act_hcomp]

/-- Commutation with two paragraphs gives that with their tensor product. -/
theorem commutes_tensor {a b a' b' : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}
    {f' g' : BinarySentence G₁ a' b'} {p : Paragraph G₂ f g} {p' : Paragraph G₂ f' g'}
    (hp : φ.Commutes p) (hp' : φ.Commutes p') : φ.Commutes (p.tensor p') := fun X Y v => by
  refine LinearMap.congr_fun (S.ext_union (X := X.1) (X' := X.2) (Y := Y.1) (Y' := Y.2)
    (L := (φ.equiv _ X Y).toLinearMap ∘ₗ S.act (p.tensor p') X Y)
    (L' := T.act (p.tensor p') X Y ∘ₗ (φ.equiv _ X Y).toLinearMap) fun v w => ?_) v
  refine (congrArg (φ.equiv _ X Y) (hS.act_tensor p p' _ _ _ _ v w)).trans ?_
  refine ((φ.equiv_union _ _ _ _ _ _ _ _).trans (congrArg₂ (fun a b => T.union _ _ _ _ _ _ a b)
    (hp _ _ v) (hp' _ _ w))).trans ?_
  exact (hT.act_tensor p p' _ _ _ _ _ _).symm.trans
    (congrArg (T.act _ _ _) (φ.equiv_union _ _ _ _ _ _ _ _).symm)

/-- **Commutation in a context.** -/
theorem commutes_paragraph {x y : FreeMonoidalCategory G₀} :
    ∀ {a b : FreeMonoidalCategory G₀} (K : Context G₁ x y a b) {f g : BinarySentence G₁ a b}
      {p : Paragraph G₂ f g}, φ.Commutes p → φ.Commutes (K.paragraph p)
  | _, _, .hole, _, _, _, hp => hp
  | _, _, .after h K, _, _, _, hp =>
    commutes_paragraph K (φ.commutes_hcomp hS hT hp fun X Y v => by rw [hS.act_id, hT.act_id])
  | _, _, .before h K, _, _, _, hp =>
    commutes_paragraph K (φ.commutes_hcomp hS hT (fun X Y v => by rw [hS.act_id, hT.act_id]) hp)
  | _, _, .rightOf h K, _, _, _, hp =>
    commutes_paragraph K (φ.commutes_tensor hS hT (fun X Y v => by rw [hS.act_id, hT.act_id]) hp)
  | _, _, .leftOf h K, _, _, _, hp =>
    commutes_paragraph K (φ.commutes_tensor hS hT hp fun X Y v => by rw [hS.act_id, hT.act_id])

end ShortProofs.TuraevViroExtended.Pieces.WordIso
