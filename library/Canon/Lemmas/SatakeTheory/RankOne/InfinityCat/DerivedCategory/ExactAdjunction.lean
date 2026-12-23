import Canon.Lemmas.InfinityCat.LocalizationAdjunctionOfAdjoint
import Canon.Lemmas.InfinityCat.LocalizationDescent
import Canon.Lemmas.InfinityCat.LocalizationExactAdjoint
import Canon.Lemmas.SatakeTheory.RankOne.Algebra.Homology.LocalizationZero
import Canon.Lemmas.SatakeTheory.RankOne.IntegerShape

/-!
# Exact adjunctions on localisations of complexes

An adjunction of exact functors of abelian categories with invertible counit, for example
restriction to an affine open and extension from it, induces on the localisations of cochain
complexes at quasi-isomorphisms an adjunction whose right adjoint is fully faithful and whose left
adjoint preserves colimits. Exact functors that jointly detect acyclic complexes induce functors
of localisations that jointly detect zero objects.

## Main results

* `InfinityCat.exists_derived_exactAdjunction`;
* `InfinityCat.isZero_of_derived_exactFunctors`.
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

universe u

noncomputable section

open CategoryTheory Limits SSet Simplicial

namespace SatakeTheory.RankOne.InfinityCat

open _root_.InfinityCat

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {A : Type (u + 1)} [Category.{u} A] [Abelian A] {LA : SSet.QCat.{u + 1}}
  {i : nerveQCat (CochainComplex A ℤ) ⟶ LA}

section Adjunction

variable {B : Type (u + 1)} [Category.{u} B] [Abelian B] {l : A ⥤ B} {r : B ⥤ A} [l.Additive]
  [l.PreservesHomology] [r.Additive] [r.PreservesHomology] {LB : SSet.QCat.{u + 1}}
  {j : nerveQCat (CochainComplex B ℤ) ⟶ LB}

/-- An exact adjunction with invertible counit induces on derived categories a left adjoint
preserving colimits and a fully faithful right adjoint. -/
theorem exists_derived_exactAdjunction (adj : l ⊣ r) [IsIso adj.counit]
    (hA : IsLocalizationAt (nerveEdges (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))) i.hom)
    (hB : IsLocalizationAt (nerveEdges (HomologicalComplex.quasiIso B (ComplexShape.up ℤ))) j.hom) :
    ∃ (L : LA ⟶ LB) (R : LB ⟶ LA),
      AreNaturallyEquivalent (i.hom ≫ L.hom) (nerveMap (l.mapHomologicalComplex _) ≫ j.hom) ∧
        AreNaturallyEquivalent (j.hom ≫ R.hom) (nerveMap (r.mapHomologicalComplex _) ≫ i.hom) ∧
        (∀ K : SSet.{u + 1}, InfinityCat.PreservesColimitsOfShape K L.hom) ∧
        ∃ a : InfinityCat.Adjunction L R, IsIso a.homotopyCategoryAdjunction.counit := by
  let l' := l.mapHomologicalComplex (ComplexShape.up ℤ)
  let r' := r.mapHomologicalComplex (ComplexShape.up ℤ)
  let adj' : l' ⊣ r' :=
    { unit := (Functor.mapHomologicalComplexIdIso A (ComplexShape.up ℤ)).inv ≫
        NatTrans.mapHomologicalComplex adj.unit _
      counit := NatTrans.mapHomologicalComplex adj.counit _ ≫
        (Functor.mapHomologicalComplexIdIso B (ComplexShape.up ℤ)).hom
      left_triangle_components := fun K => HomologicalComplex.hom_ext _ _ fun n => by
        change l.map (𝟙 _ ≫ adj.unit.app (K.X n)) ≫ adj.counit.app _ ≫ 𝟙 _ = 𝟙 _
        rw [Category.id_comp, Category.comp_id]
        exact adj.left_triangle_components _
      right_triangle_components := fun K => HomologicalComplex.hom_ext _ _ fun n => by
        change (𝟙 _ ≫ adj.unit.app _) ≫ r.map (adj.counit.app (K.X n) ≫ 𝟙 _) = 𝟙 _
        rw [Category.id_comp, Category.comp_id]
        exact adj.right_triangle_components _ }
  have hl : ∀ ⦃K L : CochainComplex A ℤ⦄ (f : K ⟶ L), QuasiIso f → QuasiIso (l'.map f) :=
    fun K L f _ => inferInstance
  have hr : ∀ ⦃K L : CochainComplex B ℤ⦄ (f : K ⟶ L), QuasiIso f → QuasiIso (r'.map f) :=
    fun K L f _ => inferInstance
  have hc : ∀ K, QuasiIso (adj'.counit.app K) := fun K => by
    have : ∀ n, IsIso ((adj'.counit.app K).f n) := fun n => by
      change IsIso (adj.counit.app (K.X n) ≫ 𝟙 _)
      infer_instance
    have := HomologicalComplex.Hom.isIso_of_components (adj'.counit.app K)
    infer_instance
  obtain ⟨L, R, hL, hR, a, ha⟩ := exists_adjunction_fullyFaithful_of_adjoint hA hB adj'
    (fun K M f hf => hB.1 _ (hl f hf)) (fun K M f hf => hA.1 _ (hr f hf)) hc
  exact ⟨L, R, hL, hR, preservesColimitsOfShape_of_localization hA hB adj' hl hr hL, a, ha⟩

end Adjunction

/-- Exact functors that detect acyclic complexes induce functors of derived categories that detect
zero objects. -/
theorem isZero_of_derived_exactFunctors {ι : Type*} {B : ι → Type (u + 1)}
    [∀ m, Category.{u} (B m)] [∀ m, Abelian (B m)] (l : ∀ m, A ⥤ B m) [∀ m, (l m).Additive]
    (hl : ∀ K : CochainComplex A ℤ,
      (∀ m, (((l m).mapHomologicalComplex _).obj K).Acyclic) → K.Acyclic)
    {LB : ι → SSet.QCat.{u + 1}} {j : ∀ m, nerveQCat (CochainComplex (B m) ℤ) ⟶ LB m}
    (hA : IsLocalizationAt (nerveEdges (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))) i.hom)
    (hB : ∀ m, IsLocalizationAt
      (nerveEdges (HomologicalComplex.quasiIso (B m) (ComplexShape.up ℤ))) (j m).hom)
    (L : ∀ m, LA ⟶ LB m)
    (hL : ∀ m, AreNaturallyEquivalent (i.hom ≫ (L m).hom)
      (nerveMap ((l m).mapHomologicalComplex _) ≫ (j m).hom))
    {X : hoFunctor.obj LA.obj}
    (hX : ∀ m, IsZero (((hoFunctor.map (L m).hom).toFunctor).obj X)) : IsZero X := by
  have := LA.property
  have := fun m => (LB m).property
  let G : CochainComplex A ℤ ⥤ hoFunctor.obj LA.obj :=
    nerveToHo ⋙ Truncated.mapHomotopyCategory ((truncation 2).map i.hom)
  let G' : ∀ m, CochainComplex (B m) ℤ ⥤ hoFunctor.obj (LB m).obj := fun m =>
    nerveToHo ⋙ Truncated.mapHomotopyCategory ((truncation 2).map (j m).hom)
  have : G.IsLocalization (HomologicalComplex.quasiIso A (ComplexShape.up ℤ)) :=
    isLocalization_nerveToHo_comp hA
  have : ∀ m, (G' m).IsLocalization (HomologicalComplex.quasiIso (B m) (ComplexShape.up ℤ)) :=
    fun m => isLocalization_nerveToHo_comp (hB m)
  refine HomologicalComplex.isZero_of_isZero_localized G G'
    (fun m => (l m).mapHomologicalComplex _) (fun m => (hoFunctor.map (L m).hom).toFunctor)
    (fun m => ?_) hl hX
  have : Quasicategory (nerveQCat (CochainComplex A ℤ)).obj :=
    (nerveQCat (CochainComplex A ℤ)).property
  have hθ := (hL m).nonempty_iso_hoFunctor
  rw [hoFunctor.map_comp, hoFunctor.map_comp] at hθ
  exact Functor.isoWhiskerLeft nerveToHo hθ.some ≪≫
    Functor.isoWhiskerRight (eqToIso (nerveToHo_comp_nerveMap
      ((l m).mapHomologicalComplex (ComplexShape.up ℤ))))
      (Truncated.mapHomotopyCategory ((truncation 2).map (j m).hom))

end SatakeTheory.RankOne.InfinityCat

end
