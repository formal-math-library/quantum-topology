import Canon.HigherFusion.FusionTwo.Classification.Witt
import Canon.Lemmas.HigherFusion.FusionTwo.NondegenerateDelooping
import Canon.Lemmas.ShortProofs.HigherFusion.WittInvertible
import Canon.Lemmas.ShortProofs.WittVertices.StrictExtension
import Canon.Lemmas.ShortProofs.WittVertices.UnitActions

/-!
# Contexts on one object are deloopings of the endomorphisms of their units

A compatible braided equivalence from a nondegenerate category `A` over `sVect` to the
endomorphisms of the unit of a context on one object extends to a weak equivalence from the
delooping of `A`.  In particular every context on one object receives one from the delooping of
the endomorphisms of its unit, so that it is a model of the 2-category of modules over them.

## Main definitions

* `ShortProofs.HigherFusion.WittVertices.extendHom f`: the weak equivalence from the delooping.
-/

universe u

open CategoryTheory Bicategory MonoidalCategory DouglasReutter HigherFusion
  HigherFusion.Delooping

namespace ShortProofs.HigherFusion.WittVertices

variable {k : Type u} [Field k] {A : SVectNondegenerate k} {X : WittContext.{u, u} k 0}
  (f : A ⟶ WittContext.endUnit X)

/-- A compatible braided equivalence to the endomorphisms of the unit of a context, as a functor to
those endomorphisms. -/
def intoUnit : A.carrier ⥤ X.1.toGrayCat.EndUnit 0 := f.functor

instance intoUnit_braided : (intoUnit f).Braided := f.braided

instance intoUnit_additive : (intoUnit f).Additive := f.equivalence.1

instance intoUnit_linear : (intoUnit f).Linear k := f.equivalence.2.1

instance intoUnit_isEquivalence : (intoUnit f).IsEquivalence := f.equivalence.2.2

/-- The compatibility of the equivalence with the maps from `sVect`. -/
def intoUnitIso : A.embedding ⋙ intoUnit f ≅ X.1.central.fn 0 := f.iso

instance intoUnitIso_isMonoidal : NatTrans.IsMonoidal (intoUnitIso f).hom := f.isMonoidal

/-- Forgetting the word of an object gives back the object. -/
noncomputable def wordForgetIso : word A ⋙ SignedWord.forget A.carrier ≅ 𝟭 A.carrier :=
  (SignedWord.forget A.carrier).asEquivalence.counitIso

/-- Forgetting the word of an object is monoidal. -/
theorem wordForgetIso_isMonoidal : NatTrans.IsMonoidal (wordForgetIso (A := A)).hom :=
  @counit_isMonoidal _ _ _ _ _ _ (SignedWord.forget A.carrier).asEquivalence
    (inferInstance : (SignedWord.forget A.carrier).Braided).toMonoidal

/-- The evaluation of the word of an object is the value of the functor at it. -/
noncomputable def wordEvalIso :
    word A ⋙ toEndUnit k A.carrier 0 ⋙ (extend (intoUnit f)).endMap 0 ≅ intoUnit f :=
  Functor.isoWhiskerLeft (word A)
      (extendEndIso (intoUnit f) ≪≫ (evalIso (intoUnit f)).symm) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (wordForgetIso (A := A)) (intoUnit f) ≪≫
    (intoUnit f).leftUnitor

instance wordEvalIso_isMonoidal : NatTrans.IsMonoidal (wordEvalIso f).hom := by
  have := wordForgetIso_isMonoidal (A := A)
  unfold wordEvalIso
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerRight_hom]
  infer_instance

/-- The compatibility of the extension with the maps from `sVect`. -/
noncomputable def extendCompatIso :
    (embeddingWord A ⋙ toEndUnit k A.carrier 0) ⋙ (extend (intoUnit f)).endMap 0 ≅
      X.1.central.fn 0 :=
  Functor.associator _ _ _ ≪≫ Functor.associator A.embedding (word A) _ ≪≫
    Functor.isoWhiskerLeft A.embedding (wordEvalIso f) ≪≫ intoUnitIso f

/-- The compatibility of the extension is monoidal. -/
theorem extendCompatIso_isMonoidal : NatTrans.IsMonoidal (extendCompatIso f).hom := by
  change NatTrans.IsMonoidal ((Functor.associator _ _ _).hom ≫
    (Functor.associator A.embedding (word A) _).hom ≫
    Functor.whiskerLeft A.embedding (wordEvalIso f).hom ≫ (intoUnitIso f).hom)
  infer_instance

/-- The extension of a compatible braided equivalence, as a morphism of linear Gray monoids with
central functors from `sVect`. -/
noncomputable def extendCentralHom : (context A).1 ⟶ X.1 where
  functor := extend (intoUnit f)
  compat :=
    { iso := fun i => match i with
        | 0 => extendCompatIso f
      isMonoidal := fun i => match i with
        | 0 => extendCompatIso_isMonoidal f
      halfBraiding := fun e {i j} _ => match i, j with
        | 0, 0 => (congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _)).trans
            (halfBraiding_unit_square X.1.central e 0 _ _ _) }

/-- A compatible braided equivalence from `A` to the endomorphisms of the unit of a context on one
object extends to a weak equivalence from the delooping of `A`. -/
noncomputable def extendHom : context A ⟶ X :=
  ⟨extendCentralHom f, fun i => match i with
    | 0 => inferInstanceAs (eval (intoUnit f) ⋙ 𝟭 _).IsEquivalence⟩

end ShortProofs.HigherFusion.WittVertices
