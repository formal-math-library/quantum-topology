/-
Colours of words in a Deligne symmetric monoidal structure on linear categories.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.FreeSymmetric.Eval
import Canon.Lemmas.DelignePseudomonoid.Calculus
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.SimpleFamily
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.System

/-!
# Coloured words in linear categories

A family of objects for every letter gives every coloured word its pure tensor.  The values of
the structure symbols and of their formal inverses carry these pure tensors to those of the
changed colours.  For a formal inverse the identification is the one transported through the unit
of the adjoint equivalence, and the triangle identity makes it agree with the counit.

## Main definitions

* `ShortProofs.TuraevViroExtended.Pieces.colourPure`: the pure tensor of a coloured word.
* `ShortProofs.TuraevViroExtended.Pieces.symPure`, `symInvPure`: the identifications along the
  structure symbols.

## Main results

* `ShortProofs.TuraevViroExtended.Pieces.isSimpleFamily_colourPure`: simple families of colours
  give simple families at every word.
* `ShortProofs.TuraevViroExtended.Pieces.app_unit_triangle`: the triangle identity at an object.
-/

open CategoryTheory Bicategory
open CategoryTheory.FinSemisimpleLinCat
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

universe w v u' u t

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces

variable {k : Type w} [Field k]

section Inverse

variable {A B : FinSemisimpleLinCat.{w, v, u'} k}

/-- From `f z ≅ w` to `g w ≅ z`, through an invertible 2-cell `𝟙 ≅ f ≫ g`. -/
def invPure {f : A ⟶ B} {g : B ⟶ A} (η : 𝟙 A ≅ f ≫ g) {z : A} {w : B}
    (e : f.functor.obj z ≅ w) : g.functor.obj w ≅ z :=
  g.functor.mapIso e.symm ≪≫ (appIso η z).symm

/-- The identification of the inverse undoes the unit. -/
theorem appIso_unit_invPure {f : A ⟶ B} {g : B ⟶ A} (η : 𝟙 A ≅ f ≫ g) {z : A} {w : B}
    (e : f.functor.obj z ≅ w) :
    appIso η z ≪≫ g.functor.mapIso e ≪≫ invPure η e = Iso.refl z := by
  ext
  simp [invPure]

/-- With the triangle identity it is the counit. -/
theorem appIso_counit_invPure {f : A ⟶ B} {g : B ⟶ A} (η : 𝟙 A ≅ f ≫ g) (ε : g ≫ f ≅ 𝟙 B)
    (h : ∀ z, f.functor.map (NatTrans.app η.hom z) ≫ NatTrans.app ε.hom (f.functor.obj z) =
      𝟙 (f.functor.obj z))
    {z : A} {w : B} (e : f.functor.obj z ≅ w) :
    appIso ε w = f.functor.mapIso (invPure η e) ≪≫ e := by
  have hε : NatTrans.app ε.hom (f.functor.obj z) = f.functor.map (NatTrans.app η.inv z) := by
    have h' := congrArg (f.functor.map (NatTrans.app η.inv z) ≫ ·) (h z)
    have h'' : f.functor.map (NatTrans.app η.inv z) ≫ f.functor.map (NatTrans.app η.hom z) =
        f.functor.map (𝟙 (g.functor.obj (f.functor.obj z))) :=
      (f.functor.map_comp _ _).symm.trans (congrArg f.functor.map (appIso η z).inv_hom_id)
    exact (((Category.assoc _ _ _).trans h').trans (Category.comp_id _)).symm.trans
      ((congrArg (· ≫ NatTrans.app ε.hom (f.functor.obj z))
        (h''.trans (f.functor.map_id _))).trans (Category.id_comp _)) |>.symm
  have hn := NatTrans.naturality ε.hom e.inv
  refine Iso.ext ?_
  change NatTrans.app ε.hom w =
    f.functor.map (g.functor.map e.inv ≫ NatTrans.app η.inv z) ≫ e.hom
  rw [Functor.map_comp, ← hε]
  refine ((congrArg (· ≫ e.hom) hn).trans ?_).symm
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) e.inv_hom_id).trans (Category.comp_id _))

/-- The triangle identity of an adjoint equivalence, at an object. -/
theorem app_unit_triangle {X : Type t} [Bicategory X] {F G : X ⥤ᵖ FinSemisimpleLinCat.{w, v, u'} k}
    (e : F ≌ G) (x : X) (z : F.obj x) :
    (e.hom.app x).functor.map (NatTrans.app (e.unitAppIso x).hom z) ≫
        NatTrans.app (e.counitAppIso x).hom ((e.hom.app x).functor.obj z) =
      𝟙 ((e.hom.app x).functor.obj z) := by
  have h := congrArg (fun m => NatTrans.app m z) (e.appAdjunction x).left_triangle
  simp [leftZigzag, bicategoricalComp, FinSemisimpleLinCat.app_comp,
    FinSemisimpleLinCat.app_whiskerLeft, FinSemisimpleLinCat.app_whiskerRight,
    FinSemisimpleLinCat.app_associator_hom, FinSemisimpleLinCat.app_leftUnitor_hom,
    FinSemisimpleLinCat.app_rightUnitor_inv] at h
  exact h

end Inverse

variable (V : DeligneSymMonBicat.{w, v, u'} k) {G₀ : Type u}
  (o : G₀ → FinSemisimpleLinCat.{w, v, u'} k)

/-- The category of a word. -/
abbrev wordCat (a : FreeMonoidalCategory G₀) : FinSemisimpleLinCat.{w, v, u'} k :=
  V.toSymMonBicat.evalWord o a

variable {I : Type u} (c : ∀ g, I → o g)

/-- The pure tensor of a coloured word. -/
def colourPure : ∀ a : FreeMonoidalCategory G₀, WordColour I a → wordCat V o a
  | .of g, i => c g i
  | .unit, _ => V.unitObj
  | .tensor a b, X => V.box.pure (colourPure a X.1) (colourPure b X.2)

variable {c}

/-- Simple families of colours give simple families at every word. -/
theorem isSimpleFamily_colourPure (hc : ∀ g, IsSimpleFamily k (c g)) :
    ∀ a : FreeMonoidalCategory G₀, IsSimpleFamily k (colourPure V o c a)
  | .of g => hc g
  | .unit => isSimpleFamily_unitObj V
  | .tensor a b => (isSimpleFamily_colourPure hc a).pure (isSimpleFamily_colourPure hc b)

variable (c)

/-- The 1-cell of a structure symbol. -/
abbrev symHom {a b : FreeMonoidalCategory G₀} (x : BinaryWord₁.Symbol G₀ a b) :
    wordCat V o a ⟶ wordCat V o b :=
  V.toSymMonBicat.evalSymbolHom o x

/-- The 1-cell of the formal inverse of a structure symbol. -/
abbrev symInvHom {a b : FreeMonoidalCategory G₀} (x : BinaryWord₁.Symbol G₀ a b) :
    wordCat V o b ⟶ wordCat V o a :=
  V.toSymMonBicat.evalSymbolInv o (fun _ => 𝟙 _) x

/-- The value of a structure symbol carries the pure tensor of colours to that of the changed
colours. -/
def symPure : ∀ {a b : FreeMonoidalCategory G₀} (x : BinaryWord₁.Symbol G₀ a b)
    (X : WordColour I a),
    (symHom V o x).functor.obj (colourPure V o c a X) ≅ colourPure V o c b (symbolPerm x X)
  | _, _, .id _, _ => Iso.refl _
  | _, _, .assoc _ _ _, _ => V.assocPure _ _ _
  | _, _, .leftUnitor _, _ => V.leftPure _
  | _, _, .rightUnitor a, X =>
    invPure (V.monoidal.tensorUnit.rightUnitor.unitAppIso (wordCat V o a))
      (V.rightPure (colourPure V o c a X))
  | _, _, .braid _ _, _ => V.braidPure _ _

/-- The same for the formal inverse of a structure symbol. -/
def symInvPure : ∀ {a b : FreeMonoidalCategory G₀} (x : BinaryWord₁.Symbol G₀ a b)
    (Y : WordColour I b),
    (symInvHom V o x).functor.obj (colourPure V o c b Y) ≅
      colourPure V o c a ((symbolPerm x).symm Y)
  | _, _, .id _, _ => Iso.refl _
  | _, _, .assoc a b d, _ =>
    invPure (V.monoidal.associator.unitAppIso ((wordCat V o a, wordCat V o b), wordCat V o d))
      (V.assocPure _ _ _)
  | _, _, .leftUnitor a, _ =>
    invPure (V.monoidal.tensorUnit.leftUnitor.unitAppIso (wordCat V o a)) (V.leftPure _)
  | _, _, .rightUnitor _, _ => V.rightPure _
  | _, _, .braid a b, _ =>
    invPure (V.symmetric.braiding.unitAppIso (wordCat V o a, wordCat V o b)) (V.braidPure _ _)

end ShortProofs.TuraevViroExtended.Pieces

end
