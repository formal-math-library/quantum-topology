import Canon.Lemmas.StatementNotions.WebsterWilliamson.DerivedShift

/-!
# Compositions of transformations of exact functors

The functors between bounded below derived categories that come from exact functors depend
functorially on these.
-/

open CategoryTheory Limits DerivedCategory

noncomputable section

namespace WebsterWilliamson

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B] [HasDerivedCategory A]
  [HasDerivedCategory B] {F G H : A ⥤ B} [F.Additive] [G.Additive] [H.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F] [PreservesFiniteLimits G]
  [PreservesFiniteColimits G] [PreservesFiniteLimits H] [PreservesFiniteColimits H]

theorem mapDerivedPlus_comp (σ : F ⟶ G) (τ : G ⟶ H) :
    NatTrans.mapDerivedPlus (σ ≫ τ) = NatTrans.mapDerivedPlus σ ≫ NatTrans.mapDerivedPlus τ := by
  have h : NatTrans.mapDerived (σ ≫ τ) = NatTrans.mapDerived σ ≫ NatTrans.mapDerived τ :=
    Localization.natTrans_ext Q (HomologicalComplex.quasiIso A (ComplexShape.up ℤ)) fun K ↦ by
      rw [NatTrans.comp_app, NatTrans.mapDerived_app, NatTrans.mapDerived_app,
        NatTrans.mapDerived_app, NatTrans.mapHomologicalComplex_comp]
      simp
  refine NatTrans.ext (funext fun X ↦ Plus.ι.map_injective ?_)
  rw [NatTrans.comp_app, Functor.map_comp, NatTrans.ι_map_mapDerivedPlus_app,
    NatTrans.ι_map_mapDerivedPlus_app, NatTrans.ι_map_mapDerivedPlus_app, h]
  rfl

theorem mapDerivedPlus_id : NatTrans.mapDerivedPlus (𝟙 F) = 𝟙 _ :=
  congrArg Iso.hom (StatementNotions.WebsterWilliamson.mapDerivedPlus_refl F)

end WebsterWilliamson
