import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.ClosedSentences
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Gauge

/-!
# Normal forms of paths from the unit with elbows

A normal form of a 1-morphism from the unit to a nested product is a power of the circle, followed
by pairs inserted at the head and a word of exchanges. Further exchanges, insertions and removals
of a pair whose letters are partners lead to normal forms again.

## Main definitions

* `PairNormal a b L`, `PairNormal.eval`: the normal forms and their 1-morphisms.
* `headCircle`: an inserted and removed pair is a circle.
* `PairNormal.evalAppendWord`, `PairNormal.evalAddPair`, `PairNormal.evalClosePair`: the three
  steps, as invertible 2-cells.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory SymmetricMonoidalComputad

universe w v u o

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategoryData M]

/-- A pair inserted next to the unit and removed is the composite of the two elbows. -/
def headCircleUnit {a b : M} (e : tensorObj a b ⟶ unit) (c : unit ⟶ tensorObj a b) :
    coevHead c unit ≫ evHead e unit ≅ c ≫ e :=
  α_ _ _ _ ≪⊗≫
    whiskerLeftIso ((leftUnitor unit).inv ≫ tensorHom c (𝟙 unit))
      (whiskerRightIso (associator a b unit).unit.symm
        (tensorHom e (𝟙 unit) ≫ (leftUnitor unit).hom)) ≪⊗≫
    whiskerLeftIso (leftUnitor unit).inv
      (whiskerRightIso (compTensorRight c e unit) (leftUnitor unit).hom) ≪⊗≫
    whiskerRightIso
      (whiskerRightIso rightUnitorUnitIso.symm (tensorHom (c ≫ e) (𝟙 unit)) ≪≫
        (rightUnitorNat (c ≫ e)).symm ≪≫ whiskerLeftIso (c ≫ e) rightUnitorUnitIso)
      (leftUnitor unit).hom ≪⊗≫
    whiskerLeftIso (c ≫ e) (leftUnitor unit).counit ≪⊗≫ Iso.refl _

/-- A pair inserted at the head and removed at once is a circle in front. -/
def headCircle {a b : M} (e : tensorObj a b ⟶ unit) (c : unit ⟶ tensorObj a b) {z : M}
    (u : unit ⟶ z) : u ≫ coevHead c z ≫ evHead e z ≅ (c ≫ e) ≫ u :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso (coevHeadNat c u) _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ (evHeadNat e u) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (headCircleUnit e c) u

variable {O : Type o}

/-- A number of circles, a number of inserted pairs and a word of exchanges on their letters. -/
structure PairNormal (a b : O) (L : List O) where
  /-- The number of circles. -/
  loops : ℕ
  /-- One entry for each pair. -/
  pairs : List Unit
  /-- The exchanges of the letters of the pairs. -/
  word : SwapWord (pairList a b pairs) L

namespace PairNormal

variable {a b : O} {L L' : List O}

/-- Exchanges behind a normal form. -/
@[reducible]
def appendWord (N : PairNormal a b L) (w : SwapWord L L') : PairNormal a b L' :=
  ⟨N.loops, N.pairs, .comp N.word w⟩

/-- A pair inserted at the head. -/
@[reducible]
def addPair (N : PairNormal a b L) : PairNormal a b (a :: b :: L) :=
  ⟨N.loops, () :: N.pairs, .lift a (.lift b N.word)⟩

/-- The circle left by removing the pair at the head of `addPair`. -/
@[reducible]
def addLoop (N : PairNormal a b L) : PairNormal a b L :=
  ⟨N.loops + 1, N.pairs, N.word⟩

variable (obj : O → M) (e : tensorObj (obj a) (obj b) ⟶ unit)
  (c : unit ⟶ tensorObj (obj a) (obj b))

/-- The 1-morphism of a normal form. -/
@[reducible]
def eval (N : PairNormal a b L) : unit ⟶ nest obj L :=
  endoPow (c ≫ e) N.loops ≫ pairsHom obj c N.pairs ≫ N.word.eval obj

/-- Exchanges behind a normal form are absorbed. -/
def evalAppendWord (N : PairNormal a b L) (w : SwapWord L L') :
    N.eval obj e c ≫ w.eval obj ≅ (N.appendWord w).eval obj e c :=
  α_ _ _ _ ≪≫ whiskerLeftIso _ (α_ _ _ _)

/-- An inserted pair is absorbed. -/
def evalAddPair (N : PairNormal a b L) :
    N.eval obj e c ≫ coevHead c (nest obj L) ≅ N.addPair.eval obj e c :=
  α_ _ _ _ ≪≫ whiskerLeftIso _
    (α_ _ _ _ ≪≫ whiskerLeftIso _ (coevHeadNat c (N.word.eval obj)) ≪≫ (α_ _ _ _).symm)

/-- An inserted pair that is removed at once leaves a circle. -/
def evalClosePair (N : PairNormal a b L) :
    N.addPair.eval obj e c ≫ evHead e (nest obj L) ≅ N.addLoop.eval obj e c :=
  whiskerRightIso (N.evalAddPair obj e c).symm _ ≪≫ α_ _ _ _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso (endoPow (c ≫ e) N.loops)
      (headCircle e c (pairsHom obj c N.pairs ≫ N.word.eval obj)) ≪≫
    (α_ _ _ _).symm

end PairNormal

end Canon.SymmetricMonoidalBicategoryData
