import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Generators.TransportModel

/-!
# Models with isomorphic values at the generating 1-morphisms

The values of a model at the generating 1-morphisms may be replaced by isomorphic ones: the values
at the generating 2-morphisms follow, and the evaluations in the two models are equivalent.

## Main results

* `SymmetricMonoidalPresentation.Free.changeHomModel`: the model with the new values.
* `SymmetricMonoidalPresentation.Free.areEquivalentObjects_changeHomModel`: its evaluation is
  equivalent to the given one.
-/

universe w v u u'

namespace Canon.SymmetricMonoidalPresentation.Free

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategoryData
  SymmetricMonoidalHomomorphism
  SymmetricMonoidalComputad

variable {P : SymmetricMonoidalPresentation.{u}} {C : Type u'} [Bicategory.{w, v} C]
  [SymmetricMonoidalBicategory C] (I : P.Model C)
  (h : ∀ {x y : Word P.Obj}, P.Hom x y → (x.eval I.obj ⟶ y.eval I.obj))
  (ι : ∀ {x y : Word P.Obj} (f : P.Hom x y), I.hom f ≅ h f)

/-- The new values at the generating objects and 1-morphisms, as a model without 2-morphisms. -/
abbrev changeHomBase : (coherencePresentation P).Model C where
  obj := I.obj
  hom f := h (x := _) (y := _) f
  hom₂ η := η.2.elim
  rel h := h.elim

/-- The identities as components between evaluation and evaluation in the new values. -/
abbrev changeHomComponents :
    Components (includeHomomorphism (evalHomomorphism I)).toSymmetricMonoidalHomomorphismData
      (evalHomomorphism (changeHomBase I @h)).toSymmetricMonoidalHomomorphismData where
  app a := 𝟙 (a.word.eval I.obj)
  tensorCell _ _ := ρ_ _ ≪≫ tensorId _ _ ≪≫ (λ_ _).symm
  unitCell := λ_ _

/-- The given isomorphisms as squares on the identities. -/
abbrev changeHomSquare {x y : Word P.Obj} (f : P.Hom x y) :
    (changeHomComponents I @h).SquareAt (ofHom (P := coherencePresentation P) f) :=
  λ_ _ ≪≫ (ι f).symm ≪≫ (ρ_ _).symm

/-- The model with the new values at the generating 1-morphisms. -/
noncomputable abbrev changeHomModel : P.Model C :=
  transportModel (changeHomComponents I @h) (changeHomSquare I @h @ι)
    fun _ ↦ ⟨𝟙 _, WeakInverse.id _⟩

/-- Evaluation in the new model is equivalent to evaluation in the given one. -/
theorem areEquivalentObjects_changeHomModel :
    AreEquivalentObjects (evalHomomorphism I) (evalHomomorphism (changeHomModel I @h @ι)) :=
  areEquivalentObjects_transportModel _ _ _

end Canon.SymmetricMonoidalPresentation.Free
