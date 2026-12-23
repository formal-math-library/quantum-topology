import Canon.Lemmas.MicrolocalSheaf.Derived.Plus

/-!
# Right derived functors and adjunctions on complexes of injectives

On a bounded below complex of injectives the unit of a right derived functor is invertible. If the
functor is right adjoint to an exact one, the derived adjunction is there the adjunction of
complexes: a chain map into the functor applied to the complex is transposed to its adjunct.

## Main results

* `CategoryTheory.Functor.isIso_rightDerivedUnit_of_injective`.
* `CategoryTheory.Adjunction.derivedPlus_homEquiv_symm`.
* `CategoryTheory.Adjunction.exists_eq_homEquiv_symm`.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Limits

noncomputable section

namespace HomotopyCategory.Plus

variable {A : Type u₁} [Category.{v₁} A] [Abelian A]

/-- A bounded below complex of injectives comes from the category of injective objects. -/
theorem exists_injectiveObject_model {K : HomotopyCategory.Plus A}
    (h : ∀ n, Injective (K.obj.as.X n)) :
    ∃ L : HomotopyCategory.Plus (InjectiveObject A),
      (InjectiveObject.ι A).mapHomotopyCategoryPlus.obj L = K := by
  let L₀ : CochainComplex (InjectiveObject A) ℤ :=
    { X := fun n ↦ ⟨K.obj.as.X n, h n⟩
      d := fun i j ↦ ObjectProperty.homMk (K.obj.as.d i j)
      shape := fun i j hij ↦ ObjectProperty.hom_ext _ (K.obj.as.shape i j hij)
      d_comp_d' := fun i j k _ _ ↦ ObjectProperty.hom_ext _ (K.obj.as.d_comp_d i j k) }
  obtain ⟨n, hn⟩ := (HomotopyCategory.plus_quotient_obj_iff _).1 K.property
  refine ⟨⟨(HomotopyCategory.quotient _ _).obj L₀, (HomotopyCategory.plus_quotient_obj_iff _).2
    ⟨n, (CochainComplex.isStrictlyGE_iff _ _).2 fun i hi ↦ ?_⟩⟩, rfl⟩
  rw [IsZero.iff_id_eq_zero]
  exact ObjectProperty.hom_ext _ ((CochainComplex.isZero_of_isStrictlyGE K.obj.as n i hi).eq_of_src _ _)

end HomotopyCategory.Plus

namespace DerivedCategory.Plus

variable {A : Type u₁} [Category.{v₁} A] [Abelian A] [HasDerivedCategory.{w₁} A] [EnoughInjectives A]

/-- A natural isomorphism given on complexes of injectives has the given components there. -/
theorem natIsoOfModel_hom_app {H : Type*} [Category* H] {F G : DerivedCategory.Plus A ⥤ H}
    (α : modelFunctor A ⋙ F ≅ modelFunctor A ⋙ G)
    (L : HomotopyCategory.Plus (InjectiveObject A)) :
    (natIsoOfModel α).hom.app ((modelFunctor A).obj L) = α.hom.app L :=
  congrArg (fun β ↦ β.app L) (((Functor.whiskeringLeft _ _ H).obj (modelFunctor A)).map_preimage α.hom)

end DerivedCategory.Plus

namespace CategoryTheory

open DerivedCategory

variable {A : Type u₁} [Category.{v₁} A] [Abelian A] [HasDerivedCategory.{w₁} A]
  {B : Type u₂} [Category.{v₂} B] [Abelian B] [HasDerivedCategory.{w₂} B] [EnoughInjectives B]

/-- The unit of a right derived functor is invertible on a bounded below complex of injectives. -/
theorem Functor.isIso_rightDerivedUnit_of_injective (F : B ⥤ A) [F.Additive]
    {K : HomotopyCategory.Plus B} (h : ∀ n, Injective (K.obj.as.X n)) :
    IsIso (F.rightDerivedFunctorPlusUnit.app K) := by
  obtain ⟨L, rfl⟩ := HomotopyCategory.Plus.exists_injectiveObject_model h
  exact (HomotopyCategory.Plus.localizerMorphism_derives _).isIso_of_isRightDerivedFunctor _ _

namespace Adjunction

variable {G : A ⥤ B} {F : B ⥤ A} [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [F.Additive] (adj : G ⊣ F)

/-- On a complex of injectives the counit of the derived adjunction is that of complexes. -/
theorem map_rightDerivedUnit_comp_derivedPlusCounit {K : HomotopyCategory.Plus B}
    (h : ∀ n, Injective (K.obj.as.X n)) :
    G.mapDerivedPlus.map (F.rightDerivedFunctorPlusUnit.app K) ≫
        adj.derivedPlusCounit.app (Plus.Qh.obj K) =
      G.mapDerivedPlusFactors.hom.app _ ≫ Plus.Qh.map (adj.mapHomotopyPlus.counit.app K) := by
  obtain ⟨L, rfl⟩ := HomotopyCategory.Plus.exists_injectiveObject_model h
  have e : adj.derivedPlusCounit.app ((Plus.modelFunctor B).obj L) = _ :=
    Plus.natTransOfModel_app _ L
  refine (congrArg (G.mapDerivedPlus.map _ ≫ ·) e).trans ?_
  refine (Category.assoc _ _ _).symm.trans (Eq.trans (congrArg (· ≫ _)
    ((G.mapDerivedPlus.map_comp _ _).symm.trans (congrArg G.mapDerivedPlus.map
      (F.rightDerivedModelIso.inv_hom_id_app L)))) ?_)
  exact (congrArg (· ≫ _) (G.mapDerivedPlus.map_id _)).trans (Category.id_comp _)

/-- The derived adjunction transposes a chain map into the image of a complex of injectives to
its adjunct. -/
theorem derivedPlus_homEquiv_symm {K₀ : HomotopyCategory.Plus A} {K : HomotopyCategory.Plus B}
    (h : ∀ n, Injective (K.obj.as.X n)) (f : K₀ ⟶ F.mapHomotopyCategoryPlus.obj K) :
    (adj.derivedPlus.homEquiv (Plus.Qh.obj K₀) (Plus.Qh.obj K)).symm
        (Plus.Qh.map f ≫ F.rightDerivedFunctorPlusUnit.app K) =
      G.mapDerivedPlusFactors.hom.app K₀ ≫
        Plus.Qh.map ((adj.mapHomotopyPlus.homEquiv K₀ K).symm f) := by
  rw [derivedPlus, Adjunction.mkOfHomEquiv_homEquiv]
  change G.mapDerivedPlus.map (Plus.Qh.map f ≫ F.rightDerivedFunctorPlusUnit.app K) ≫
    adj.derivedPlusCounit.app (Plus.Qh.obj K) = _
  rw [Functor.map_comp, Category.assoc, adj.map_rightDerivedUnit_comp_derivedPlusCounit h,
    Adjunction.homEquiv_counit, Functor.map_comp]
  exact G.mapDerivedPlusFactors.hom.naturality_assoc f _

omit [EnoughInjectives B] in
/-- Every morphism out of the image of a bounded below complex into a complex of injectives is
the adjunct of a chain map. -/
theorem exists_eq_homEquiv_symm {K₀ : HomotopyCategory.Plus A} {K : HomotopyCategory.Plus B}
    (h : ∀ n, Injective (K.obj.as.X n))
    (φ : G.mapDerivedPlus.obj (Plus.Qh.obj K₀) ⟶ Plus.Qh.obj K) :
    ∃ f : K₀ ⟶ F.mapHomotopyCategoryPlus.obj K,
      φ = G.mapDerivedPlusFactors.hom.app K₀ ≫
        Plus.Qh.map ((adj.mapHomotopyPlus.homEquiv K₀ K).symm f) := by
  obtain ⟨n, hn⟩ := (HomotopyCategory.plus_quotient_obj_iff _).1 K.property
  have hK := CochainComplex.isKInjective_of_injective K.obj.as n
  obtain ⟨g, hg⟩ := (Plus.Qh_map_bijective_of_isKInjective _ K hK).2
    (G.mapDerivedPlusFactors.inv.app K₀ ≫ φ)
  refine ⟨adj.mapHomotopyPlus.homEquiv K₀ K g, ?_⟩
  rw [Equiv.symm_apply_apply, hg, Iso.hom_inv_id_app_assoc]

end Adjunction

end CategoryTheory
