import Canon.Lemmas.Bicategory.HomomorphismScalar
import Canon.Lemmas.StatementNotions.Supercohomology.EvenCells

/-!
# Multiples of even cells

The associators of even cells can be multiplied by scalars.

## Main definitions

* `StatementNotions.EvenCells.scale`: even cells with multiplied associators.
-/

universe w u v₁ u₁

open CategoryTheory Bicategory HigherFusion

namespace CategoryTheory.Iso

variable {C : Type*} [Category* C] [Preadditive C] {k : Type*} [CommRing k] [Linear k C] {X Y Z : C}

theorem unitSMul_trans (a : kˣ) (e : X ≅ Y) (e' : Y ≅ Z) :
    e.unitSMul a ≪≫ e' = (e ≪≫ e').unitSMul a :=
  Iso.ext (Linear.smul_comp _ _ _ _ _ _)

theorem trans_unitSMul (a : kˣ) (e : X ≅ Y) (e' : Y ≅ Z) :
    e ≪≫ e'.unitSMul a = (e ≪≫ e').unitSMul a :=
  Iso.ext (Linear.comp_smul _ _ _ _ _ _)

end CategoryTheory.Iso

namespace StatementNotions.EvenCells

open FurtherProofs GrayWords
open UniversalMonoid (word)

variable {k : Type w} [Field k] {ι κ : Type} {E : Type u₁} [Category.{v₁} E] [Preadditive E]
  [Linear k E] [MonoidalCategory E] [BraidedCategory E] {X Y : CentralCat.{w, u} k ι E}
  {ℓ : ZMod 2 → E}

/-- Even cells with associators multiplied by scalars. -/
def scale (r : ι → ι → ι → ι → kˣ) (c : EvenCells X ℓ) : EvenCells X ℓ where
  __ := c
  assoc a b d e := (c.assoc a b d e).unitSMul (r a b d e)

theorem scale_one (c : EvenCells X ℓ) : c.scale 1 = c :=
  congrArg (fun s => ({ c with assoc := s } : EvenCells X ℓ)) (funext fun a => funext fun b =>
    funext fun d => funext fun e => Iso.ext (one_smul k (c.assoc a b d e).hom))

theorem scale_scale (r s : ι → ι → ι → ι → kˣ) (c : EvenCells X ℓ) :
    (c.scale r).scale s = c.scale (s * r) :=
  congrArg (fun s => ({ c with assoc := s } : EvenCells X ℓ)) (funext fun a => funext fun b =>
    funext fun d => funext fun e => Iso.ext
      (smul_smul (s a b d e : k) (r a b d e : k) (c.assoc a b d e).hom))

theorem unitSMul_renameIso {B : LinearTwoCat.{w, u} k} {a a' b b' : B} (ha : a = a') (hb : b = b')
    {f g : a ⟶ b} {f' g' : a' ⟶ b'} (e : f ≅ g) (hf : word f = word f')
    (hg : word g = word g') (r : kˣ) :
    renameIso ha hb (e.unitSMul r) hf hg = (renameIso ha hb e hf hg).unitSMul r := by
  subst ha hb
  exact (congrArg (_ ≪≫ ·) (Iso.unitSMul_trans r e _)).trans (Iso.trans_unitSMul r _ _)

theorem scale_map (r : ι → ι → ι → ι → kˣ) (Φ : X ⟶ Y) (c : EvenCells X ℓ) :
    (c.scale r).map Φ = (c.map Φ).scale r := by
  refine congrArg (fun s => ({ c.map Φ with assoc := s } : EvenCells Y ℓ)) (funext fun a =>
    funext fun b => funext fun d => funext fun e => ?_)
  have h : (c.scale r).mapAssoc Φ a b d e = (c.mapAssoc Φ a b d e).unitSMul (r a b d e) := by
    refine Eq.trans ?_ (unitSMul_renameIso _ _ _ _ _ _)
    exact congrArg (renameIso _ _ · _ _)
      (Iso.ext (((Φ.functor.fn a e).linear _ _).2.map_smul (c.assoc a b d e).hom (r a b d e : k)))
  exact (congrArg (replaceLast · _) h).trans
    (Iso.unitSMul_trans (r a b d e) (c.mapAssoc Φ a b d e) _)

end StatementNotions.EvenCells
