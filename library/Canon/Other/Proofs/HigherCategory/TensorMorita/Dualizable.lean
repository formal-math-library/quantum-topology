import Canon.Other.Proofs.Category.DeligneProduct
import Canon.Other.Proofs.HigherCategory.TensorMorita.Adjunction
import Canon.Other.Proofs.HigherCategory.TensorMorita.Vect
import Mathlib.CategoryTheory.Monoidal.Opposite
import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# Dualisable finite tensor categories

Finite tensor categories, finite bimodule categories, bimodule functors and bimodule
transformations are the objects and the morphisms of the Morita 3-category of finite tensor
categories. We define when an object of it is 2- and 3-dualisable, using nothing beyond the
bicategories that these data form.

A dual of `C` is written as the monoidal opposite `D.carrierᴹᵒᵖ` of a finite tensor category `D`.
The evaluation is then a bimodule category between the Deligne product of `C` and
`D.carrierᴹᵒᵖ` and vector spaces; equivalently, by moving one action to the other side, a
`C`-`D`-bimodule category. The coevaluation is in the same way a `D`-`C`-bimodule category, and
the zigzag identities say that these two bimodule categories are inverse to each other.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction

namespace Canon

universe w

variable {k : Type w} [Field k]

variable {C D P : FiniteTensorCat.{w, w, w + 1} k}
  (box : C.carrier × D.carrierᴹᵒᵖ ⥤ P.carrier) [box.Monoidal]

/-- Along the equivalence `e`, the isomorphisms `iso` carry `c ▷ m ◁ d` to the action of
`box (c, d)` from the left, naturally and compatibly with tensor products and units. -/
def IsLeftFlipComparison {E : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier}
    {E' : FiniteBimoduleCat.{w, w, w + 1} k P.carrier (FiniteTensorCat.vect k).carrier}
    (e : E.carrier ≌ E'.carrier)
    (iso : ∀ (c : C.carrier) (d : D.carrier) (m : E.carrier),
      e.functor.obj ((c ⊙ₗ m) ⊙ᵣ d) ≅
        box.obj (c, MonoidalOpposite.mop d) ⊙ₗ e.functor.obj m) : Prop :=
  (∀ {c c' : C.carrier} (f : c ⟶ c') (d : D.carrier) (m : E.carrier),
    e.functor.map ((f ⊵ₗ m) ⊵ᵣ d) ≫ (iso c' d m).hom =
      (iso c d m).hom ≫
        box.map ((f, 𝟙 (MonoidalOpposite.mop d)) :
          (c, MonoidalOpposite.mop d) ⟶ (c', MonoidalOpposite.mop d)) ⊵ₗ e.functor.obj m) ∧
  (∀ (c : C.carrier) {d d' : D.carrier} (g : d ⟶ d') (m : E.carrier),
    e.functor.map ((c ⊙ₗ m) ⊴ᵣ g) ≫ (iso c d' m).hom =
      (iso c d m).hom ≫
        box.map ((𝟙 c, g.mop) :
          (c, MonoidalOpposite.mop d) ⟶ (c, MonoidalOpposite.mop d')) ⊵ₗ e.functor.obj m) ∧
  (∀ (c : C.carrier) (d : D.carrier) {m m' : E.carrier} (h : m ⟶ m'),
    e.functor.map ((c ⊴ₗ h) ⊵ᵣ d) ≫ (iso c d m').hom =
      (iso c d m).hom ≫ box.obj (c, MonoidalOpposite.mop d) ⊴ₗ e.functor.map h) ∧
  (∀ (c c' : C.carrier) (d d' : D.carrier) (m : E.carrier),
    (iso (c ⊗ c') (d' ⊗ d) m).hom ≫
        (Functor.Monoidal.μIso box (c, MonoidalOpposite.mop d)
          (c', MonoidalOpposite.mop d')).inv ⊵ₗ e.functor.obj m ≫
        (MonoidalLeftAction.actionAssocIso _ _ (e.functor.obj m)).hom =
      e.functor.map ((MonoidalRightAction.actionAssocIso ((c ⊗ c') ⊙ₗ m) d' d).hom ≫
          ((MonoidalLeftAction.actionAssocIso c c' m).hom ⊵ᵣ d' ≫
            (BimoduleCategory.middle k c (c' ⊙ₗ m) d').hom) ⊵ᵣ d) ≫
        (iso c d ((c' ⊙ₗ m) ⊙ᵣ d')).hom ≫
          box.obj (c, MonoidalOpposite.mop d) ⊴ₗ (iso c' d' m).hom) ∧
  ∀ m : E.carrier,
    (iso (𝟙_ C.carrier) (𝟙_ D.carrier) m).hom ≫
        (Functor.Monoidal.εIso box).inv ⊵ₗ e.functor.obj m ≫
        (MonoidalLeftAction.actionUnitIso (e.functor.obj m)).hom =
      e.functor.map ((MonoidalRightAction.actionUnitIso _).hom ≫
        (MonoidalLeftAction.actionUnitIso m).hom)

/-- The module category `E'` over `P` is the `C`-`D`-bimodule category `E` with the right action
moved to the left through `box`, up to an equivalence and coherent comparisons. -/
def IsFlipToLeft (E : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier)
    (E' : FiniteBimoduleCat.{w, w, w + 1} k P.carrier (FiniteTensorCat.vect k).carrier) : Prop :=
  ∃ (e : E.carrier ≌ E'.carrier)
    (iso : ∀ (c : C.carrier) (d : D.carrier) (m : E.carrier),
      e.functor.obj ((c ⊙ₗ m) ⊙ᵣ d) ≅
        box.obj (c, MonoidalOpposite.mop d) ⊙ₗ e.functor.obj m),
    IsLeftFlipComparison box e iso

/-- Along the equivalence `e`, the isomorphisms `iso` carry `d ▷ m ◁ c` to the action of
`box (c, d)` from the right, naturally and compatibly with tensor products and units. -/
def IsRightFlipComparison {G : FiniteBimoduleCat.{w, w, w + 1} k D.carrier C.carrier}
    {G' : FiniteBimoduleCat.{w, w, w + 1} k (FiniteTensorCat.vect k).carrier P.carrier}
    (e : G.carrier ≌ G'.carrier)
    (iso : ∀ (c : C.carrier) (d : D.carrier) (m : G.carrier),
      e.functor.obj ((d ⊙ₗ m) ⊙ᵣ c) ≅
        e.functor.obj m ⊙ᵣ box.obj (c, MonoidalOpposite.mop d)) : Prop :=
  (∀ {c c' : C.carrier} (f : c ⟶ c') (d : D.carrier) (m : G.carrier),
    e.functor.map ((d ⊙ₗ m) ⊴ᵣ f) ≫ (iso c' d m).hom =
      (iso c d m).hom ≫ e.functor.obj m ⊴ᵣ
        box.map ((f, 𝟙 (MonoidalOpposite.mop d)) :
          (c, MonoidalOpposite.mop d) ⟶ (c', MonoidalOpposite.mop d))) ∧
  (∀ (c : C.carrier) {d d' : D.carrier} (g : d ⟶ d') (m : G.carrier),
    e.functor.map ((g ⊵ₗ m) ⊵ᵣ c) ≫ (iso c d' m).hom =
      (iso c d m).hom ≫ e.functor.obj m ⊴ᵣ
        box.map ((𝟙 c, g.mop) :
          (c, MonoidalOpposite.mop d) ⟶ (c, MonoidalOpposite.mop d'))) ∧
  (∀ (c : C.carrier) (d : D.carrier) {m m' : G.carrier} (h : m ⟶ m'),
    e.functor.map ((d ⊴ₗ h) ⊵ᵣ c) ≫ (iso c d m').hom =
      (iso c d m).hom ≫ e.functor.map h ⊵ᵣ box.obj (c, MonoidalOpposite.mop d)) ∧
  (∀ (c c' : C.carrier) (d d' : D.carrier) (m : G.carrier),
    (iso (c ⊗ c') (d' ⊗ d) m).hom ≫
        e.functor.obj m ⊴ᵣ
          (Functor.Monoidal.μIso box (c, MonoidalOpposite.mop d)
            (c', MonoidalOpposite.mop d')).inv ≫
        (MonoidalRightAction.actionAssocIso (e.functor.obj m) _ _).hom =
      e.functor.map ((MonoidalRightAction.actionAssocIso ((d' ⊗ d) ⊙ₗ m) c c').hom ≫
          ((MonoidalLeftAction.actionAssocIso d' d m).hom ⊵ᵣ c ≫
            (BimoduleCategory.middle k d' (d ⊙ₗ m) c).hom) ⊵ᵣ c') ≫
        (iso c' d' ((d ⊙ₗ m) ⊙ᵣ c)).hom ≫
          (iso c d m).hom ⊵ᵣ box.obj (c', MonoidalOpposite.mop d')) ∧
  ∀ m : G.carrier,
    (iso (𝟙_ C.carrier) (𝟙_ D.carrier) m).hom ≫
        e.functor.obj m ⊴ᵣ (Functor.Monoidal.εIso box).inv ≫
        (MonoidalRightAction.actionUnitIso (e.functor.obj m)).hom =
      e.functor.map ((MonoidalRightAction.actionUnitIso _).hom ≫
        (MonoidalLeftAction.actionUnitIso m).hom)

/-- The module category `G'` over `P` is the `D`-`C`-bimodule category `G` with the left action
moved to the right through `box`, up to an equivalence and coherent comparisons. -/
def IsFlipToRight (G : FiniteBimoduleCat.{w, w, w + 1} k D.carrier C.carrier)
    (G' : FiniteBimoduleCat.{w, w, w + 1} k (FiniteTensorCat.vect k).carrier P.carrier) : Prop :=
  ∃ (e : G.carrier ≌ G'.carrier)
    (iso : ∀ (c : C.carrier) (d : D.carrier) (m : G.carrier),
      e.functor.obj ((d ⊙ₗ m) ⊙ᵣ c) ≅
        e.functor.obj m ⊙ᵣ box.obj (c, MonoidalOpposite.mop d)),
    IsRightFlipComparison box e iso

attribute [local instance] BimoduleCategory.regular

/-- The zigzag identity at `A` of bimodule categories `E` from `A` to `B` and `G` back: their
composite over `B` is equivalent to the identity of `A`, the regular bimodule category. -/
abbrev SatisfiesZigzag {A B : FiniteTensorCat.{w, w, w + 1} k}
    (E : FiniteBimoduleCat.{w, w, w + 1} k A.carrier B.carrier)
    (G : FiniteBimoduleCat.{w, w, w + 1} k B.carrier A.carrier) : Prop :=
  IsBimoduleComposite k A.carrier B.carrier A.carrier E.carrier G.carrier A.carrier

variable (C) in
/-- A duality for the finite tensor category `C` in the Morita 3-category: a finite tensor
category `D`, whose monoidal opposite is the dual, evaluation and coevaluation satisfying the two
zigzags up to equivalence, and their forms as morphisms out of, and into, a Deligne product of
`C` and the dual.


-/
structure TensorDuality where
  /-- The monoidal opposite of the dual. -/
  D : FiniteTensorCat.{w, w, w + 1} k
  /-- The Deligne product of `C` and the dual. -/
  P : FiniteTensorCat.{w, w, w + 1} k
  /-- The monoidal functor to the product. -/
  box : C.carrier × D.carrierᴹᵒᵖ ⥤ P.carrier
  /-- It is monoidal. -/
  boxMonoidal : box.Monoidal
  /-- It is a Deligne product. -/
  isDeligneProduct :
    IsDeligneProduct k (Functor.curry.obj ((𝟭 C.carrier).prod (mopFunctor D.carrier) ⋙ box))
  /-- The evaluation, as a bimodule category over the factors. -/
  evFactors : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier
  /-- The coevaluation, as a bimodule category over the factors. -/
  coevFactors : FiniteBimoduleCat.{w, w, w + 1} k D.carrier C.carrier
  /-- The zigzag at `C`. -/
  zigzag : SatisfiesZigzag evFactors coevFactors
  /-- The zigzag at the dual. -/
  zigzag_dual : SatisfiesZigzag coevFactors evFactors
  /-- The evaluation. -/
  ev : FiniteBimoduleCat.{w, w, w + 1} k P.carrier (FiniteTensorCat.vect k).carrier
  /-- The evaluation is a flip of its form over the factors. -/
  evFlip : @IsFlipToLeft k _ C D P box boxMonoidal evFactors ev
  /-- The coevaluation. -/
  coev : FiniteBimoduleCat.{w, w, w + 1} k (FiniteTensorCat.vect k).carrier P.carrier
  /-- The coevaluation is a flip of its form over the factors. -/
  coevFlip : @IsFlipToRight k _ C D P box boxMonoidal coevFactors coev

variable {A B : FiniteTensorCat.{w, w, w + 1} k}

/-- A bimodule category `M` is part of a sequence of adjunctions that is infinite in both
directions, alternating between the two directions of morphisms: it has both adjoints, these
have further adjoints, and so on.


-/
def FiniteBimoduleCat.HasAdjointChain
    (M : FiniteBimoduleCat.{w, w, w + 1} k A.carrier B.carrier) : Prop :=
  ∃ (R : ℤ → FiniteBimoduleCat.{w, w, w + 1} k A.carrier B.carrier)
    (L : ℤ → FiniteBimoduleCat.{w, w, w + 1} k B.carrier A.carrier),
    R 0 = M ∧ ∀ i, Nonempty (BimoduleAdjunction (R i) (L i)) ∧
      Nonempty (BimoduleAdjunction (L i) (R (i + 1)))

/-- A bimodule category `M` has a two-sided infinite sequence of adjunctions in which every unit
and every counit is itself part of such a sequence of adjunctions between bimodule functors.


-/
def FiniteBimoduleCat.HasFullAdjointChain
    (M : FiniteBimoduleCat.{w, w, w + 1} k A.carrier B.carrier) : Prop :=
  ∃ (R : ℤ → FiniteBimoduleCat.{w, w, w + 1} k A.carrier B.carrier)
    (L : ℤ → FiniteBimoduleCat.{w, w, w + 1} k B.carrier A.carrier)
    (a : ∀ i, BimoduleAdjunction (R i) (L i)) (b : ∀ i, BimoduleAdjunction (L i) (R (i + 1))),
    R 0 = M ∧ ∀ i, (a i).unit.HasAdjointChain ∧ (a i).counit.HasAdjointChain ∧
      (b i).unit.HasAdjointChain ∧ (b i).counit.HasAdjointChain

variable (C)

/-- A finite tensor category is a 2-dualizable object of the Morita 3-category if it has a
duality whose evaluation and coevaluation are both in infinite sequences of adjunctions.


-/
def IsTwoDualizable : Prop :=
  ∃ X : TensorDuality C, X.ev.HasAdjointChain ∧ X.coev.HasAdjointChain

/-- A finite tensor category is a fully dualizable, that is 3-dualizable, object of the Morita
3-category if it has a duality whose evaluation and coevaluation are in infinite sequences of
adjunctions, every unit and counit of which is again in an infinite sequence of adjunctions.
As for every finite tensor category in this sense, the unit object of `C` need not be simple, so
multifusion categories, not only fusion categories, are candidates.


-/
def IsFullyDualizable : Prop :=
  ∃ X : TensorDuality C, X.ev.HasFullAdjointChain ∧ X.coev.HasFullAdjointChain

end Canon
