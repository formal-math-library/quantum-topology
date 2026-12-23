import Canon.Lemmas.MicrolocalSheaf.Derived.ExactPlus

/-!
# Units of exact adjunctions on derived categories

An adjunction of exact functors of abelian categories induces one of derived categories. Its unit at
a complex is invertible if the unit of the given adjunction is at the cohomology of the complex.

## Main results

* `CategoryTheory.Adjunction.isIso_unit_mapDerived_app`
-/

universe w w' v v' u u'

noncomputable section

open CategoryTheory Limits

namespace CategoryTheory.Adjunction

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A] {B : Type u'}
  [Category.{v'} B] [Abelian B] [HasDerivedCategory.{w'} B] {F : A ⥤ B} {G : B ⥤ A} [F.Additive]
  [G.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] [PreservesFiniteLimits G]
  [PreservesFiniteColimits G] (adj : F ⊣ G)

/-- **The unit at a complex** is invertible if it is at the cohomology. -/
theorem isIso_unit_mapDerived_app {Z : DerivedCategory A}
    (h : ∀ n, IsIso (adj.unit.app ((DerivedCategory.homologyFunctor A n).obj Z))) :
    IsIso (adj.mapDerived.unit.app Z) := by
  let K := DerivedCategory.Q.objPreimage Z
  let e : DerivedCategory.Q.obj K ≅ Z := DerivedCategory.Q.objObjPreimageIso Z
  refine (NatTrans.isIso_app_iff_of_iso _ e).1 ?_
  have hK : QuasiIso (adj.mapComplexes.unit.app K) := ⟨fun n => by
    have h₀ : IsIso (adj.unit.app (K.sc n).homology) :=
      (NatTrans.isIso_app_iff_of_iso adj.unit
        ((DerivedCategory.homologyFunctorFactors A n).symm.app K ≪≫
          (DerivedCategory.homologyFunctor A n).mapIso e)).2 (h n)
    rw [NatTrans.app_homology] at h₀
    rw [quasiIsoAt_iff_isIso_homologyMap]
    have h₁ := IsIso.of_isIso_comp_left ((K.sc n).mapHomologyIso (𝟭 A)).inv
      (ShortComplex.homologyMap ((K.sc n).mapNatTrans adj.unit) ≫
        ((K.sc n).mapHomologyIso (F ⋙ G)).hom)
    exact IsIso.of_isIso_comp_right (ShortComplex.homologyMap ((K.sc n).mapNatTrans adj.unit))
      ((K.sc n).mapHomologyIso (F ⋙ G)).hom⟩
  have : IsIso (DerivedCategory.Q.map (adj.mapComplexes.unit.app K)) := inferInstance
  rw [mapDerived, localization_unit_app]
  infer_instance

end CategoryTheory.Adjunction

end
