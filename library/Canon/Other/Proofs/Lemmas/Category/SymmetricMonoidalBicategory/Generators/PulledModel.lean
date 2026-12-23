import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Generators.TransportModel

/-!
# The model of a homomorphism out of a presented symmetric monoidal bicategory

A homomorphism `H` out of `P.Free` takes each word to an object equivalent to the tensor product of
the values at its letters. Conjugating the values at the generating 1-morphisms by these
comparisons and transporting those at the 2-morphisms gives a model of `P` to whose evaluation `H`
is equivalent.

## Main results

* `SymmetricMonoidalPresentation.Free.exists_model_areEquivalentObjects`: every homomorphism is
  equivalent to evaluation in a model.
-/

universe w v u u'

namespace Canon.SymmetricMonoidalPresentation.Free

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategoryData
  SymmetricMonoidalHomomorphism
  SymmetricMonoidalComputad

variable {P : SymmetricMonoidalPresentation.{u}} {C : Type u'} [Bicategory.{w, v} C]
  [SymmetricMonoidalBicategory C] (H : SymmetricMonoidalHomomorphism P.Free C)

/-- The values of the pulled model at the generating objects. -/
abbrev pulledObj (x : P.Obj) : C := H.obj (Free.mk (.of x))

/-- The comparison of the value at a word with the tensor product of the values at its letters. -/
@[reducible]
def wordComparison : ∀ w : Word P.Obj, H.obj (Free.mk w) ⟶ w.eval (pulledObj H)
  | .unit => H.unitComparison.inv ≫ 𝟙 _
  | .of _ => 𝟙 _
  | .tensor a b => (H.tensorComparison (Free.mk a) (Free.mk b)).inv ≫
      tensorHom (wordComparison a) (wordComparison b) ≫ 𝟙 _

/-- The comparisons have weak inverses. -/
def wordComparisonInverse :
    ∀ w : Word P.Obj, Σ g : w.eval (pulledObj H) ⟶ H.obj (Free.mk w),
      WeakInverse (wordComparison H w) g
  | .unit => ⟨_, (WeakInverse.ofEquivalence H.unitComparison).symm.comp (WeakInverse.id _)⟩
  | .of _ => ⟨_, WeakInverse.id _⟩
  | .tensor a b => ⟨_, (WeakInverse.ofEquivalence (H.tensorComparison _ _)).symm.comp
      (((wordComparisonInverse a).2.tensor (wordComparisonInverse b).2).comp
        (WeakInverse.id _))⟩

/-- The values of the pulled model at the generating 1-morphisms. -/
abbrev pulledHom {x y : Word P.Obj} (f : P.Hom x y) :
    x.eval (pulledObj H) ⟶ y.eval (pulledObj H) :=
  (wordComparisonInverse H x).1 ≫ H.map (ofHom f) ≫ wordComparison H y

/-- The values at the generating objects and 1-morphisms, as a model without 2-morphisms. -/
abbrev baseModel : (coherencePresentation P).Model C where
  obj := pulledObj (P := P) H
  hom f := pulledHom (P := P) H f
  hom₂ η := η.2.elim
  rel h := h.elim

/-- The comparisons as components between `H` on the coherence cells and evaluation. -/
abbrev pulledComponents :
    Components (includeHomomorphism H).toSymmetricMonoidalHomomorphismData
      (evalHomomorphism (baseModel H)).toSymmetricMonoidalHomomorphismData where
  app a := wordComparison H a.word
  tensorCell a b := (λ_ _).symm ≪≫
    whiskerRightIso (H.tensorComparison (includeObj a) (includeObj b)).unit
      (tensorHom (wordComparison H a.word) (wordComparison H b.word) ≫ 𝟙 _) ≪≫
    α_ _ _ _
  unitCell := (α_ _ _ _).symm ≪≫ whiskerRightIso H.unitComparison.unit.symm _ ≪≫ λ_ _

/-- The square of the comparisons at a generating 1-morphism. -/
abbrev generatorSquare {x y : Word P.Obj} (f : P.Hom x y) :
    (pulledComponents H).SquareAt (ofHom (P := coherencePresentation P) f) :=
  (α_ _ _ _).symm ≪≫
    whiskerRightIso (wordComparisonInverse H x).2.unit.symm (H.map (ofHom f) ≫ wordComparison H y)
      ≪≫ λ_ _

/-- Every homomorphism out of `P.Free` is equivalent to evaluation in a model: transport its
values along the comparisons. -/
theorem exists_model_areEquivalentObjects :
    ∃ I : P.Model C, AreEquivalentObjects H (evalHomomorphism I) :=
  ⟨transportModel (pulledComponents H) (fun f ↦ generatorSquare H f) (wordComparisonInverse H),
    areEquivalentObjects_transportModel _ _ _⟩

end Canon.SymmetricMonoidalPresentation.Free
