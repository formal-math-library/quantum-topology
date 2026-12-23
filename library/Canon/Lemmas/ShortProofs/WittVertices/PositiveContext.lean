import Canon.HigherFusion.FusionTwo.Classification.Witt
import Canon.Lemmas.ShortProofs.WittVertices.Extension
import Canon.Lemmas.ShortProofs.WittVertices.PositiveExtension

/-!
# Deloopings on positive words as contexts

The delooping on positive words of a nondegenerate category over `sVect` is a Morita context on
one object, and `A` maps to the endomorphisms of its unit by words of one letter.  A compatible
braided equivalence from `A` to the endomorphisms of the unit of a context extends to a weak
equivalence out of it.

## Main definitions

* `ShortProofs.HigherFusion.WittVertices.positiveContext A`: the context.
* `ShortProofs.HigherFusion.WittVertices.toPositiveUnit A`: the map of `A` to its endomorphisms.
* `ShortProofs.HigherFusion.WittVertices.positiveExtendHom f`: the extension of `f`.
-/

universe w u

open CategoryTheory Bicategory MonoidalCategory DouglasReutter HigherFusion TensorCat
  HigherFusion.Delooping

namespace ShortProofs.HigherFusion.WittVertices

section Gray

variable {k : Type w} [Field k] {C : Type u} [Category.{u} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [IsMultifusion k C] [BraidedCategory C]
  {E : Type*} [Category E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [BraidedCategory E] (j : E ⥤ PositiveWord C) [j.Braided] [j.Additive] [j.Linear k]
  (hj : ∀ e, mugerCenter (PositiveWord C) (j.obj e))

/-- A braided linear functor to transparent positive words, as a central functor. -/
noncomputable def positiveCentralFunctor : (positiveGray C k).CentralFunctor E where
  fn i := j ⋙ positiveToEndUnit k C i
  linear i := ⟨inferInstanceAs (j ⋙ 𝟭 _).Additive, inferInstanceAs ((j ⋙ 𝟭 _).Linear k)⟩
  halfBraiding e {_ _} _ := Iso.refl (j.obj e)
  natural e {a b x y} f := by
    obtain rfl : a = 0 := Subsingleton.elim _ _
    obtain rfl : b = 0 := Subsingleton.elim _ _
    let z : PositiveWord C := j.obj e
    let g : PositiveWord C := f
    change MonoidalCategoryStruct.whiskerRight (𝟙 z) g ≫ (β_ z g).hom =
      (β_ g z).inv ≫ MonoidalCategoryStruct.whiskerLeft g (𝟙 z)
    rw [MonoidalCategory.id_whiskerRight, Category.id_comp, MonoidalCategory.whiskerLeft_id,
      Category.comp_id]
    exact (Iso.comp_hom_eq_id _).1 (hj e g trivial)
  tensor e {_ _ _} x y := by
    change 𝟙 (j.obj e) = 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _
    simp only [Category.comp_id]
  natural_hom := @fun _ _ a _ _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
  monoidal e e' {_ _} _ := by
    change (𝟙 _ ≫ Functor.LaxMonoidal.μ j e e') ≫ 𝟙 _ =
      𝟙 _ ≫ @MonoidalCategoryStruct.whiskerRight (PositiveWord C) _ _ _ _ (𝟙 (j.obj e))
          (j.obj e') ≫
        @MonoidalCategoryStruct.whiskerLeft (PositiveWord C) _ _ (j.obj e) _ _ (𝟙 (j.obj e')) ≫
          𝟙 _ ≫ (𝟙 _ ≫ Functor.LaxMonoidal.μ j e e')
    simp

end Gray

variable {k : Type u} [Field k] (A : SVectNondegenerate k)

/-- The identification of the Müger centre of `A`, as positive words. -/
noncomputable abbrev positiveEmbedding : (SuperVec k).1 ⥤ PositiveWord A.carrier :=
  A.embedding ⋙ single A.carrier

instance single_isEquivalence : (single A.carrier).IsEquivalence :=
  inferInstanceAs (positiveEquiv A.carrier).inverse.IsEquivalence

theorem mugerCenter_positiveEmbedding (e : (SuperVec k).1) :
    mugerCenter (PositiveWord A.carrier) ((positiveEmbedding A).obj e) :=
  mugerCenter_map_of_essSurj (single A.carrier)
    ((congrFun A.essImage_embedding _).mp ⟨e, ⟨Iso.refl _⟩⟩)

/-- The delooping of `A` on positive words, as a Morita context on one object. -/
noncomputable def positiveContext : WittContext.{u, u} k 0 :=
  haveI := A.embedding_linear.1
  haveI := A.embedding_linear.2.1
  haveI := A.embedding_linear.2.2.1
  haveI := A.embedding_linear.2.2.2
  haveI := isFusion_positiveWord A.carrier k
  have h0 : ¬ Limits.IsZero (𝟙_ (PositiveWord A.carrier)) := by
    have := simple_unit_of_isSemisimple k (C := PositiveWord A.carrier)
    exact Simple.not_isZero _
  InvertibleContext.toWittContext
    (X :=
      { toGrayCat := positiveGray A.carrier k
        central :=
          positiveCentralFunctor (positiveEmbedding A) (mugerCenter_positiveEmbedding A) })
    { isFiniteSemisimple := fun _ _ _ _ => isFiniteSemisimple_positiveWord A.carrier k
      hasAdjoints := fun f => hasAdjoints_positive A.carrier k f
      hasDuals := hasDuals_positive A.carrier k
      isFusion := fun i => by
        have : (positiveToEndUnit k A.carrier i).IsEquivalence :=
          inferInstanceAs (𝟭 (PositiveWord A.carrier)).IsEquivalence
        have : (positiveToEndUnit k A.carrier i).asEquivalence.functor.Monoidal :=
          (inferInstance : (positiveToEndUnit k A.carrier i).Monoidal)
        have : (positiveToEndUnit k A.carrier i).asEquivalence.functor.Additive :=
          inferInstanceAs (𝟭 (PositiveWord A.carrier)).Additive
        have : (positiveToEndUnit k A.carrier i).asEquivalence.functor.Linear k :=
          inferInstanceAs ((𝟭 (PositiveWord A.carrier)).Linear k)
        exact IsFusion.of_equivalence k (positiveToEndUnit k A.carrier i).asEquivalence
      mugerCenter_eq := fun i => by
        refine ⟨inferInstanceAs (positiveEmbedding A ⋙ 𝟭 _).Full,
          inferInstanceAs (positiveEmbedding A ⋙ 𝟭 _).Faithful, ?_⟩
        ext z
        constructor
        · rintro ⟨e, ⟨j⟩⟩
          refine ObjectProperty.prop_of_iso _ j (fun f _ => ?_)
          exact mugerCenter_positiveEmbedding A e f trivial
        · intro hz
          have hz' : mugerCenter (PositiveWord A.carrier) z := fun f _ => hz f trivial
          obtain ⟨e, ⟨j⟩⟩ := (congrFun A.essImage_embedding _).mpr
            (mugerCenter_map_of_essSurj (positiveEquiv A.carrier).functor hz')
          exact ⟨e, ⟨(single A.carrier).mapIso j ≪≫
            (positiveEquiv A.carrier).unitIso.symm.app z⟩⟩
      detectedByUnit := fun i y' y h H => by
        exact (H PUnit.unit (𝟙 y)).of_iso (eqToIso (Strict.comp_id h).symm)
      exists_not_isZero := fun _ _ => ⟨⟨⟩, h0⟩ } fun _ => h0

/-- `A` maps to the endomorphisms of the unit of its delooping on positive words by words of one
letter. -/
noncomputable def toPositiveUnit : A ⟶ WittContext.endUnit (positiveContext A) where
  functor := single A.carrier ⋙ positiveToEndUnit k A.carrier 0
  braided := (inferInstance : (single A.carrier ⋙ positiveToEndUnit k A.carrier 0).Braided)
  equivalence := ⟨inferInstanceAs (single A.carrier ⋙ 𝟭 _).Additive,
    inferInstanceAs ((single A.carrier ⋙ 𝟭 _).Linear k),
    inferInstanceAs (single A.carrier ⋙ 𝟭 _).IsEquivalence⟩
  iso := (Functor.associator _ _ _).symm
  isMonoidal := by
    change NatTrans.IsMonoidal (Functor.associator A.embedding (single A.carrier)
      (positiveToEndUnit k A.carrier 0)).inv
    infer_instance

section Extend

variable {A} {X : WittContext.{u, u} k 0} (f : A ⟶ WittContext.endUnit X)

/-- The compatibility of the extension with the maps from `sVect`. -/
noncomputable def positiveCompatIso :
    (positiveEmbedding A ⋙ positiveToEndUnit k A.carrier 0) ⋙
        (extendPositive (intoUnit f)).endMap 0 ≅ X.1.central.fn 0 :=
  Functor.associator _ _ _ ≪≫ Functor.associator A.embedding (single A.carrier) _ ≪≫
    Functor.isoWhiskerLeft A.embedding
      ((Functor.associator _ _ _).symm ≪≫ singleExtendIso (intoUnit f)) ≪≫
    intoUnitIso f

/-- The compatibility of the extension is monoidal. -/
theorem positiveCompatIso_isMonoidal : NatTrans.IsMonoidal (positiveCompatIso f).hom := by
  change NatTrans.IsMonoidal ((Functor.associator _ _ _).hom ≫
    (Functor.associator A.embedding (single A.carrier) _).hom ≫
    Functor.whiskerLeft A.embedding
        ((Functor.associator _ _ _).inv ≫ (singleExtendIso (intoUnit f)).hom) ≫
      (intoUnitIso f).hom)
  infer_instance

/-- The extension of a compatible braided equivalence, as a morphism with central functors. -/
noncomputable def positiveExtendCentralHom :
    (positiveContext A).1 ⟶ X.1 where
  functor := extendPositive (intoUnit f)
  compat :=
    { iso := fun i => match i with
        | 0 => positiveCompatIso f
      isMonoidal := fun i => match i with
        | 0 => positiveCompatIso_isMonoidal f
      halfBraiding := fun e {i j} _ => match i, j with
        | 0, 0 => (congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _)).trans
            (halfBraiding_unit_square X.1.central e 0 _ _ _) }

/-- A compatible braided equivalence to the endomorphisms of the unit of a context extends to a
weak equivalence from the delooping on positive words. -/
noncomputable def positiveExtendHom : positiveContext A ⟶ X :=
  ⟨positiveExtendCentralHom f, fun i => match i with
    | 0 => inferInstanceAs ((positive A.carrier).ι ⋙ eval (intoUnit f)).IsEquivalence⟩

end Extend

end ShortProofs.HigherFusion.WittVertices
