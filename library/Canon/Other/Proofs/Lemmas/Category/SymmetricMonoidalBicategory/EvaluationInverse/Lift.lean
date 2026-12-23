import Canon.Other.Proofs.Category.Biequivalence
import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square.Inverts
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.EvaluationInverse.LiesOver
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.TensorFunctor

/-!
# Lifting along evaluation in a model

When evaluation in a model `I : P.Model M` is a biequivalence, every object of `M` is equivalent to
the value of a word, every 1-morphism of `M` has a sentence over it along given 1-morphisms at its
ends, the last of which has an inverse, and every 2-morphism has exactly one 2-morphism lying over
it.
-/

namespace Canon

open CategoryTheory Bicategory CategoryTheory.Prod

universe u t v w

namespace SymmetricMonoidalPresentation.Free

open SymmetricMonoidalComputad SymmetricMonoidalBicategoryData

variable {P : SymmetricMonoidalPresentation.{u}} {M : Type t} [Bicategory.{w, v} M]
  [SymmetricMonoidalBicategory M] {I : P.Model M}
  (hI : IsBiequivalence (evalPseudofunctor I)) {x y : P.Free} {x' y' : M}

include hI

/-- A word whose value is equivalent to a given object. -/
noncomputable def liftObj (a : M) : P.Free :=
  (hI.essSurj a).choose

/-- The equivalence between the value of the chosen word and the object. -/
noncomputable def liftEquivalence (a : M) : I.evalObj (liftObj hI a).word ≌ a :=
  let h := (hI.essSurj a).choose_spec.choose_spec
  Bicategory.Equivalence.mkOfAdjointifyCounit h.choose_spec.1.some h.choose_spec.2.some

/-- Evaluation is injective on 2-morphisms. -/
theorem evalCell_injective {f g : x ⟶ y} {p p₁ : f ⟶ g} (h : evalCell I p = evalCell I p₁) :
    p = p₁ :=
  haveI := hI.isEquivalence_mapFunctor x y
  ((evalPseudofunctor I).mapFunctor x y).map_injective h

/-- A sentence over a 1-morphism of `M`, along given 1-morphisms at its ends. -/
noncomputable def liftHom {E' : I.evalObj y.word ⟶ y'} {E₀ : y' ⟶ I.evalObj y.word}
    (_ : WeakInverse E' E₀) (E : I.evalObj x.word ⟶ x') (f' : x' ⟶ y') : x ⟶ y :=
  haveI := hI.isEquivalence_mapFunctor x y
  ((evalPseudofunctor I).mapFunctor x y).objPreimage (E ≫ f' ≫ E₀)

variable {E' : I.evalObj y.word ⟶ y'} {E₀ : y' ⟶ I.evalObj y.word} (j : WeakInverse E' E₀)

/-- The square of a lifted sentence. -/
noncomputable def liftSquare (E : I.evalObj x.word ⟶ x') (f' : x' ⟶ y') :
    BicatSquare (I.evalHom (liftHom hI j E f')) f' E E' :=
  haveI := hI.isEquivalence_mapFunctor x y
  whiskerLeftIso E ((ρ_ f').symm ≪≫ whiskerLeftIso f' j.counit.symm ≪≫ (α_ f' E₀ E').symm) ≪≫
    (α_ E (f' ≫ E₀) E').symm ≪≫
    whiskerRightIso (((evalPseudofunctor I).mapFunctor x y).objObjPreimageIso (E ≫ f' ≫ E₀)).symm E'

variable {E : I.evalObj x.word ⟶ x'} {f g : x ⟶ y} {f' g' : x' ⟶ y'}
  (s : BicatSquare (I.evalHom f) f' E E') (t : BicatSquare (I.evalHom g) g' E E')

include j in
/-- Every 2-morphism of `M` has a 2-morphism lying over it. -/
theorem exists_liesOver (q : f' ⟶ g') : ∃ p : f ⟶ g, LiesOver s t p q := by
  have := hI.isEquivalence_mapFunctor x y
  have := HomFunctor.isEquivalence_postcomp (I.evalObj x.word) j
  obtain ⟨z, hz⟩ := (postcomp (I.evalObj x.word) E').map_surjective
    (X := I.evalHom f) (Y := I.evalHom g) (s.inv ≫ E ◁ q ≫ t.hom)
  obtain ⟨p, hp⟩ := ((evalPseudofunctor I).mapFunctor x y).map_surjective z
  refine ⟨p, ?_⟩
  change E ◁ q ≫ t.hom = s.hom ≫ evalCell I p ▷ E'
  rw [show evalCell I p = z from hp, show z ▷ E' = _ from hz]
  exact (Iso.hom_inv_id_assoc s _).symm

/-- The 2-morphism lying over a given one. -/
noncomputable def liftCell (q : f' ⟶ g') : f ⟶ g :=
  (exists_liesOver hI j s t q).choose

/-- The lifted 2-morphism lies over the given one. -/
theorem liesOver_liftCell (q : f' ⟶ g') : LiesOver s t (liftCell hI j s t q) q :=
  (exists_liesOver hI j s t q).choose_spec

variable {s t}

include j in
/-- Two 2-morphisms lying over equal ones along the same squares are equal. -/
theorem LiesOver.eq_of {p p₁ : f ⟶ g} {q q₁ : f' ⟶ g'} (h₀ : LiesOver s t p q)
    (h₁ : LiesOver s t p₁ q₁) (hq : q = q₁) : p = p₁ :=
  h₀.eq j.unit.symm (fun h ↦ evalCell_injective hI h) h₁ hq

variable (s t)

/-- The invertible 2-morphism lying over a given one. -/
noncomputable def liftIso (q : f' ≅ g') : f ≅ g where
  hom := liftCell hI j s t q.hom
  inv := liftCell hI j t s q.inv
  hom_inv_id := LiesOver.eq_of hI j
    ((liesOver_liftCell hI j s t q.hom).comp (liesOver_liftCell hI j t s q.inv))
    (LiesOver.id s) q.hom_inv_id
  inv_hom_id := LiesOver.eq_of hI j
    ((liesOver_liftCell hI j t s q.inv).comp (liesOver_liftCell hI j s t q.hom))
    (LiesOver.id t) q.inv_hom_id

/-- The lifted invertible 2-morphism lies over the given one. -/
theorem liesOver_liftIso_hom (q : f' ≅ g') : LiesOver s t (liftIso hI j s t q).hom q.hom :=
  liesOver_liftCell hI j s t q.hom

/-- The inverse of the lifted invertible 2-morphism lies over the inverse. -/
theorem liesOver_liftIso_inv (q : f' ≅ g') : LiesOver t s (liftIso hI j s t q).inv q.inv :=
  liesOver_liftCell hI j t s q.inv

end SymmetricMonoidalPresentation.Free

end Canon
