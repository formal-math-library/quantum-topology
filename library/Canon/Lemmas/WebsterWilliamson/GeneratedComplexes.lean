import Canon.Lemmas.StatementNotions.WebsterWilliamson.GeneratedEquivalence
import Canon.Lemmas.WebsterWilliamson.GaloisDescent.DerivedFullyFaithful

/-!
# Generated complexes and a third category

Let `G` and `L` be functors to a third category that are fully faithful, such as the inverse images
for two maps from a space, and let `R` be a left inverse of `L`. If `G` and `L` have the same values
on two classes of objects, then these classes are equivalent by `G ⋙ R`. For exact functors of
abelian categories, the triangulated subcategories that they generate are equivalent, too.

## Main results

* `CategoryTheory.ObjectProperty.isEquivalence_lift_of_map_eq_map`
* `CategoryTheory.Adjunction.map_generatedComplex`: the complexes that images of objects generate.
* `WebsterWilliamson.isEquivalence_generatedComplex_lift`
-/

open CategoryTheory Limits DerivedCategory

noncomputable section

namespace CategoryTheory.ObjectProperty

variable {A B E : Type*} [Category* A] [Category* B] [Category* E] {G : A ⥤ B} {L : E ⥤ B}
  {R : B ⥤ E} {T : A ⥤ E} (e : L ⋙ R ≅ 𝟭 E) (i : G ⋙ R ≅ T) {P : ObjectProperty A}
  {Q : ObjectProperty E} (h : P.map G = Q.map L)

include e i h

/-- Let `G` and `L` be fully faithful functors and `R` a left inverse of `L`. If `G` and `L` have
the same values on two classes of objects, then `G ⋙ R` is an equivalence of these classes. -/
theorem isEquivalence_lift_of_map_eq_map [G.Full] [G.Faithful] [L.Full] [L.Faithful]
    (h' : ∀ X : P.FullSubcategory, Q ((P.ι ⋙ T).obj X)) :
    (Q.lift (P.ι ⋙ T) h').IsEquivalence := by
  let U := L.essImage.ι ⋙ R
  have : (L.toEssImage ⋙ U).IsEquivalence := Functor.isEquivalence_of_iso (F := 𝟭 E) e.symm
  have : U.IsEquivalence := Functor.isEquivalence_of_comp_left L.toEssImage U
  let V : P.FullSubcategory ⥤ L.EssImageSubcategory := L.essImage.lift (P.ι ⋙ G) fun X ↦
    let ⟨Y, _, hY⟩ := h.le _ (P.prop_map_obj G X.property)
    ⟨Y, hY⟩
  have j : V ⋙ U ≅ P.ι ⋙ T := Functor.isoWhiskerLeft P.ι i
  have : (Q.lift (P.ι ⋙ T) h' ⋙ Q.ι).Full := .of_iso j
  have : (Q.lift (P.ι ⋙ T) h' ⋙ Q.ι).Faithful := .of_iso j
  have : (Q.lift (P.ι ⋙ T) h').Full := .of_comp_faithful _ Q.ι
  have : (Q.lift (P.ι ⋙ T) h').Faithful := .of_comp _ Q.ι
  refine { essSurj := ⟨fun Y ↦ ?_⟩ }
  obtain ⟨X, hX, ⟨j⟩⟩ := h.ge _ (Q.prop_map_obj L Y.property)
  exact ⟨⟨X, hX⟩, ⟨Q.isoMk ((i.app X).symm ≪≫ R.mapIso j ≪≫ e.app Y.obj)⟩⟩

end CategoryTheory.ObjectProperty

namespace CategoryTheory.Adjunction

open WebsterWilliamson

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B] [HasDerivedCategory A]
  [HasDerivedCategory B] [EnoughInjectives B] {G : A ⥤ B} {F : B ⥤ A} [G.Additive]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G] [F.Additive] (adj : G ⊣ F)

include adj in
/-- Let an exact functor with a right adjoint be fully faithful on derived categories. The complexes
that the images of objects generate are the images of the complexes that the objects generate. -/
theorem map_generatedComplex [G.mapDerivedPlus.Full] [G.mapDerivedPlus.Faithful]
    (P : ObjectProperty A) [P.Nonempty] :
    (generatedComplex P).map G.mapDerivedPlus = generatedComplex (P.map G) := by
  let j := ComparisonTheorems.GeometricCanonicalBasis.mapDerivedPlusSingleIso G 0
  refine (adj.derivedPlus.triangEnvelope_map _).symm.trans
    (congrArg ObjectProperty.triangEnvelope (funext fun K ↦ propext ⟨?_, ?_⟩))
  · rintro ⟨_, ⟨X, hX, ⟨e⟩⟩, ⟨e'⟩⟩
    exact ⟨_, P.prop_map_obj G hX, ⟨(j.app X).symm ≪≫ G.mapDerivedPlus.mapIso e ≪≫ e'⟩⟩
  · rintro ⟨_, ⟨X, hX, ⟨i⟩⟩, ⟨e⟩⟩
    exact ⟨_, P.prop_map_obj _ hX, ⟨j.app X ≪≫ (Plus.singleFunctor B 0).mapIso i ≪≫ e⟩⟩

end CategoryTheory.Adjunction

namespace WebsterWilliamson

variable {A B E : Type*} [Category* A] [Category* B] [Category* E] [Abelian A] [Abelian B]
  [Abelian E] [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory E]
  [EnoughInjectives B] {G : A ⥤ B} {F : B ⥤ A} {L : E ⥤ B} {R : B ⥤ E} {T : A ⥤ E} [G.Additive]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G] [F.Additive] [L.Additive]
  [PreservesFiniteLimits L] [PreservesFiniteColimits L] [R.Additive] [PreservesFiniteLimits R]
  [PreservesFiniteColimits R] [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T]
  [G.mapDerivedPlus.Full] [G.mapDerivedPlus.Faithful] [L.Full] [L.Faithful] (adj : G ⊣ F)
  (adj' : L ⊣ R) (i : G ⋙ R ≅ T) {P : ObjectProperty A} {Q : ObjectProperty E} [P.Nonempty]
  [Q.Nonempty] (h : P.map G = Q.map L)

include adj adj' i h

/-- Let `G` and `L` be exact functors with right adjoints that are fully faithful on derived
categories, where the right adjoint `R` of `L` is exact. If `G` and `L` have the same values on two
classes of objects, then `G ⋙ R` is an equivalence of the triangulated subcategories that these
classes generate. -/
theorem isEquivalence_generatedComplex_lift
    (h' : ∀ X : (generatedComplex P).FullSubcategory,
      generatedComplex Q (((generatedComplex P).ι ⋙ T.mapDerivedPlus).obj X)) :
    ((generatedComplex Q).lift ((generatedComplex P).ι ⋙ T.mapDerivedPlus) h').IsEquivalence := by
  have h₁ : L.mapDerivedPlus.Full ∧ L.mapDerivedPlus.Faithful :=
    adj'.full_and_faithful_mapDerivedPlus ⊤ (fun _ _ ↦ trivial) (fun _ ↦ trivial) fun S hS _ ↦ by
      have := hS.epi_g
      infer_instance
  obtain ⟨_, _⟩ := h₁
  have : PreservesFiniteLimits (L ⋙ R) := comp_preservesFiniteLimits L R
  have : PreservesFiniteColimits (L ⋙ R) := comp_preservesFiniteColimits L R
  have : PreservesFiniteLimits (G ⋙ R) := comp_preservesFiniteLimits G R
  have : PreservesFiniteColimits (G ⋙ R) := comp_preservesFiniteColimits G R
  exact ObjectProperty.isEquivalence_lift_of_map_eq_map ((L.mapDerivedPlusComp R).symm ≪≫
    NatIso.mapDerivedPlus (asIso adj'.unit).symm ≪≫ Functor.mapDerivedPlusId E)
    ((G.mapDerivedPlusComp R).symm ≪≫ NatIso.mapDerivedPlus i)
    ((adj.map_generatedComplex P).trans
      (congr(generatedComplex $h).trans (adj'.map_generatedComplex Q).symm)) h'

end WebsterWilliamson
