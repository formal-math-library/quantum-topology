import Canon.Lemmas.Algebra.Homology.DerivedCategory.ComplexDual
import Canon.Lemmas.StatementNotions.WebsterWilliamson.DerivedHom.SheafHomology
import Canon.Lemmas.WeightDuality.Evaluation
import Canon.Lemmas.WeightDuality.InjectiveTargets

/-!
# The dual for a complex of injective objects

Let `I` be a bounded below complex of injective sheaves. The complex `Hom(K, I)` of the maps from a
complex `K` of sheaves to `I` defines an exact contravariant functor on the unbounded derived
category that is adjoint to itself.

## Main results

* `WeightDuality.exists_dual`: complexes whose sections are complexes of maps.
* `WeightDuality.exists_dual_homFunctor`: the sheaves of modules on a site.
-/

open CategoryTheory Limits Opposite DerivedCategory WebsterWilliamson
open CochainComplex.HomComplex

noncomputable section

namespace WeightDuality

section

variable {C : Type 1} [Category.{0} C] {A : Type*} [Category* A] [Abelian A] (O : Type) [CommRing O]
  [Linear O A] [LocallySmall.{0} A] (E : C ⥤ A ⥤ A) [∀ X, (E.obj X).Additive]

theorem mapsComplexMap_add {K K' I : CochainComplex A ℤ} (f g : K ⟶ K') :
    mapsComplexMap O E (f + g) (𝟙 I) = mapsComplexMap O E f (𝟙 I) + mapsComplexMap O E g (𝟙 I) :=
  HomologicalComplex.hom_ext _ _ fun n ↦ NatTrans.ext (funext fun X ↦ ModuleCat.hom_ext
    (LinearMap.ext fun x ↦ (mapsCochain X).injective (Eq.symm (by
      refine (map_add (mapsCochain X) (((mapsComplexMap O E f (𝟙 I)).f n).app X x)
        (((mapsComplexMap O E g (𝟙 I)).f n).app X x)).trans ?_
      rw [mapsCochain_mapsComplexMap, mapsCochain_mapsComplexMap, mapsCochain_mapsComplexMap,
        Functor.map_add, cochainMap_id_right, cochainMap_id_right, cochainMap_id_right,
        Cochain.ofHom_add, Cochain.add_comp]))))

instance additive_mapsFunctor (I : CochainComplex A ℤ) :
    ((Functor.curry.obj (mapsFunctor O E)).flip.obj I).Additive where
  map_add {_ _ f g} := mapsComplexMap_add O E f.unop g.unop

end

section

variable {C : Type 1} [Category.{0} C] {A V : Type*} [Category* A] [Category* V] [Abelian A]
  [Abelian V] [HasDerivedCategory A] {O : Type} [CommRing O] [Linear O A] [LocallySmall.{0} A]
  {E : C ⥤ A ⥤ A} [∀ X, (E.obj X).Additive] [∀ X, PreservesFiniteLimits (E.obj X)]
  [∀ X, PreservesFiniteColimits (E.obj X)] {ι : A ⥤ V} [ι.Faithful] [ι.Additive]
  [PreservesFiniteLimits ι] [PreservesFiniteColimits ι] {R : V ⥤ Cᵒᵖ ⥤ ModuleCat.{0} O}
  [R.Additive] [R.Full] [R.Faithful] {L : (Cᵒᵖ ⥤ ModuleCat.{0} O) ⥤ V} [L.Additive]
  [PreservesFiniteLimits L] (adj : L ⊣ R)
  {H : (CochainComplex A ℤ)ᵒᵖ × CochainComplex A ℤ ⥤ CochainComplex A ℤ}
  (e : (H ⋙ ι.mapHomologicalComplex _) ⋙ R.mapHomologicalComplex _ ≅ mapsFunctor O E)

include adj e

/-- Let the sections of the complexes `H K I` be the maps from `K` to `I`, and let `K ↦ H K I` be
adjoint to itself. For injective `I`, it defines a duality on the derived category. -/
theorem exists_dual {I : CochainComplex A ℤ} (n : ℤ) [I.IsStrictlyGE n]
    (hI : ∀ i, Injective (I.X i)) (a : ((Functor.curry.obj H).flip.obj I).rightOp ⊣
      (Functor.curry.obj H).flip.obj I) :
    ∃ D : (DerivedCategory A)ᵒᵖ ⥤ DerivedCategory A, D.IsOpExact ∧ Nonempty (D.rightOp ⊣ D) ∧
      Nonempty (Q.op ⋙ D ≅ (Functor.curry.obj H).flip.obj I ⋙ Q) := by
  let G := (Functor.curry.obj H).flip.obj I
  let T : CochainComplex A ℤ ⥤ _ := ι.mapHomologicalComplex _ ⋙ R.mapHomologicalComplex _
  have : (G ⋙ T).Additive :=
    Functor.additive_of_iso (F := (Functor.curry.obj (mapsFunctor O E)).flip.obj I)
      (Functor.isoWhiskerLeft (Prod.sectL _ I) e.symm)
  have : G.Additive := G.additive_of_comp_faithful T
  have hG : (HomologicalComplex.quasiIso A (ComplexShape.up ℤ)).op.IsInvertedBy (G ⋙ Q) :=
    fun K K' f hf ↦ by
      have : QuasiIso f.unop := hf
      exact (isIso_Q_map_iff_quasiIso _ _).2 (quasiIso_map_of_injective f.unop n hI adj e)
  refine ⟨complexDual hG, isOpExact_complexDual hG fun S hS ↦ ?_, ⟨complexDualAdj hG a⟩,
    ⟨complexDualIso hG⟩⟩
  have hS' : S.ShortExact :=
    HomologicalComplex.shortExact_of_degreewise_shortExact _ fun p ↦ (hS p).shortExact
  exact (shortExact_of_mapsFunctor adj e hS' hI).choose_spec

end

/-- The complex of the maps to a bounded below complex of injective sheaves defines a duality on the
derived category. -/
theorem exists_dual_homFunctor {C : Type 1} [Category.{0} C] [EssentiallySmall.{0} C]
    {J : GrothendieckTopology C} {R : Type} [CommRing R]
    [HasDerivedCategory (Sheaf J (ModuleCat.{0} R))]
    {I : CochainComplex (Sheaf J (ModuleCat.{0} R)) ℤ} (n : ℤ) [I.IsStrictlyGE n]
    (hI : ∀ i, Injective (I.X i)) :
    ∃ D : (DerivedCategory (Sheaf J (ModuleCat.{0} R)))ᵒᵖ ⥤ DerivedCategory _, D.IsOpExact ∧
      Nonempty (D.rightOp ⊣ D) ∧
        Nonempty (Q.op ⋙ D ≅ (Functor.curry.obj (homFunctor J R)).flip.obj I ⋙ Q) :=
  exists_dual (ι := 𝟭 _) (sheafificationAdjunction J _)
    (Functor.isoWhiskerRight (Functor.isoWhiskerLeft (homFunctor J R)
      (Functor.mapHomologicalComplexIdIso _ _)) _ ≪≫ homFunctorIso J R) n hI (homAdjunction I)

end WeightDuality
