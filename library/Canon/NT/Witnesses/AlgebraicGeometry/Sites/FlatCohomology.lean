import Canon.AlgebraicGeometry.Sites.FlatCohomology
import Canon.AlgebraicGeometry.Sites.FlatCohomology.Sanity
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Homology.HomotopyCategory.ShortExact

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry

attribute [local instance] Sheaf.monoidalCategory

namespace NT.Witnesses.AlgebraicGeometry.Sites.FlatCohomology

universe w v u

section General

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Type w} [CommRing R]
  [HasSheafify J (ModuleCat.{w} R)] [(J.W (A := ModuleCat.{w} R)).IsMonoidal]

/-- The sheaf tensor `X ⊗ Z` with a zero sheaf `Z` is zero: it is the sheafification of the
presheaf `U ↦ X(U) ⊗ Z(U)`, whose values are zero. -/
theorem isZero_tensorObj_of_isZero (X : Sheaf J (ModuleCat.{w} R))
    {Z : Sheaf J (ModuleCat.{w} R)} (hZ : IsZero Z) : IsZero (X ⊗ Z) := by
  let L := presheafToSheaf J (ModuleCat.{w} R)
  let ι := sheafToPresheaf J (ModuleCat.{w} R)
  have hιZ : IsZero (ι.obj Z) := Functor.map_isZero ι hZ
  have hP : IsZero (ι.obj X ⊗ ι.obj Z) :=
    Functor.isZero _ fun U => Functor.map_isZero (tensorLeft ((ι.obj X).obj U))
      (hιZ.obj U)
  exact (Functor.map_isZero L hP).of_iso
    ((sheafificationIso X ⊗ᵢ sheafificationIso Z) ≪≫ Functor.Monoidal.μIso L _ _)

/-- The unit complex `R[0]` is its own flat resolution (identity map), with no hypothesis on the
sheaf tensor beyond its existence. -/
noncomputable def flatResolutionUnit :
    Sheaf.FlatResolution (HomologicalComplex.tensorUnit (Sheaf J (ModuleCat.{w} R))
      (ComplexShape.up ℤ)) where
  P := HomologicalComplex.tensorUnit _ _
  π := 𝟙 _
  quasiIso := inferInstance
  flat n := by
    by_cases hn : n = 0
    · subst hn
      have e := tensoringRight (Sheaf J (ModuleCat.{w} R)) |>.mapIso
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ _))
      exact ⟨@preservesFiniteLimits_of_natIso _ _ _ _ _ _ e Sheaf.isFlat_unit.1,
        @preservesFiniteColimits_of_natIso _ _ _ _ _ _ e Sheaf.isFlat_unit.2⟩
    · have hZ : IsZero (tensorRight ((HomologicalComplex.tensorUnit
          (Sheaf J (ModuleCat.{w} R)) (ComplexShape.up ℤ)).X n)) :=
        Functor.isZero _ fun X => isZero_tensorObj_of_isZero X
          (HomologicalComplex.isZero_single_obj_X _ _ _ _ hn)
      exact ⟨⟨fun _ _ _ => Functor.preservesLimitsOfShape_of_isZero _ hZ _⟩,
        ⟨fun _ _ _ => Functor.preservesColimitsOfShape_of_isZero _ hZ _⟩⟩
  boundedAbove := ⟨0, inferInstance⟩

end General

/-- The base scheme `Spec ℤ`. -/
noncomputable abbrev specZ : Scheme.{0} := Spec (.of ℤ)

/-- The big flat site `(Spec ℤ)_fl`: schemes over `Spec ℤ` with the fppf topology. -/
noncomputable abbrev flatSiteZ : GrothendieckTopology (Over specZ) :=
  Scheme.fppfTopology.over specZ

/-- The forgetful functor of abelian groups (`ULift ℤ`-modules) preserves the filtered colimits
over the covers of `(Spec ℤ)_fl`, whose morphisms live in a smaller universe. -/
instance preservesColimitsOfShape_cover_forget (X : Over specZ) :
    PreservesColimitsOfShape (flatSiteZ.Cover X)ᵒᵖ (forget (ModuleCat.{1} (ULift.{1} ℤ))) :=
  have : IsFiltered (ULiftHom.{1} (flatSiteZ.Cover X)ᵒᵖ) :=
    IsFiltered.of_equivalence ULiftHom.equiv
  have := PreservesFilteredColimitsOfSize.preserves_filtered_colimits
    (F := forget (ModuleCat.{1} (ULift.{1} ℤ))) (ULiftHom.{1} (flatSiteZ.Cover X)ᵒᵖ)
  preservesColimitsOfShape_of_equiv ULiftHom.equiv.symm _

/-- Sheaves of abelian groups on `(Spec ℤ)_fl` sheafify. -/
instance hasSheafify_flatSiteZ : HasSheafify flatSiteZ (ModuleCat.{1} (ULift.{1} ℤ)) :=
  inferInstance

/-- `(Spec ℤ)_fl`-local isomorphisms of presheaves of abelian groups are stable under `⊗`. -/
instance isMonoidal_flatSiteZ : (flatSiteZ.W (A := ModuleCat.{1} (ULift.{1} ℤ))).IsMonoidal :=
  inferInstance

/-- The identity flat resolution of the complex `ℤ[0]` (the constant sheaf `ℤ`, the unit
of `⊗`, in degree `0`) of sheaves of abelian groups on the big flat site `(Spec ℤ)_fl`.
See more: Milne, Arithmetic duality theorems, pp. 230–231, prose. -/
noncomputable def resZ :
    Sheaf.FlatResolution (HomologicalComplex.tensorUnit
      (Sheaf flatSiteZ (ModuleCat.{1} (ULift.{1} ℤ))) (ComplexShape.up ℤ)) :=
  flatResolutionUnit

/-- Sheaves of abelian groups on the big flat site `(Spec ℤ)_fl`. -/
abbrev FlatSheafZ := Sheaf flatSiteZ (ModuleCat.{1} (ULift.{1} ℤ))

/-- A sheaf isomorphic to a flat sheaf is flat. -/
theorem isFlat_of_iso {X Y : FlatSheafZ} (e : X ≅ Y) (hY : Y.IsFlat) : X.IsFlat :=
  have e' := (tensoringRight FlatSheafZ).mapIso e.symm
  ⟨@preservesFiniteLimits_of_natIso _ _ _ _ _ _ e' hY.1,
    @preservesFiniteColimits_of_natIso _ _ _ _ _ _ e' hY.2⟩

/-- A zero sheaf is flat: tensoring with it is the zero functor. -/
theorem isFlat_of_isZero {X : FlatSheafZ} (hX : IsZero X) : X.IsFlat :=
  have hZ : IsZero (tensorRight X) :=
    Functor.isZero _ fun Y => isZero_tensorObj_of_isZero Y hX
  ⟨⟨fun _ _ _ => Functor.preservesLimitsOfShape_of_isZero _ hZ _⟩,
    ⟨fun _ _ _ => Functor.preservesColimitsOfShape_of_isZero _ hZ _⟩⟩

/-- Multiplication by `2` on the constant presheaf `ℤ` (the unit presheaf) is injective. -/
theorem mono_two_smul_presheafUnit :
    Mono ((2 : ℤ) • 𝟙 (𝟙_ ((Over specZ)ᵒᵖ ⥤ ModuleCat.{1} (ULift.{1} ℤ)))) := by
  have (U : (Over specZ)ᵒᵖ) : Mono (((2 : ℤ) • 𝟙 (𝟙_ ((Over specZ)ᵒᵖ ⥤
      ModuleCat.{1} (ULift.{1} ℤ)))).app U) := by
    rw [NatTrans.app_zsmul, NatTrans.id_app, ModuleCat.mono_iff_injective]
    intro (x : ULift.{1} ℤ) (y : ULift.{1} ℤ) h
    have h2 : (2 : ULift.{1} ℤ) * x = 2 * y := by simpa using h
    have h3 := congrArg ULift.down h2
    change 2 * x.down = 2 * y.down at h3
    exact ULift.ext _ _ (by omega)
  exact NatTrans.mono_of_mono_app _

/-- The constant sheaf `ℤ` on `(Spec ℤ)_fl`, the unit of the sheaf tensor. -/
noncomputable abbrev constZ : FlatSheafZ := 𝟙_ FlatSheafZ

/-- Multiplication by `2` on the constant sheaf `ℤ`. -/
noncomputable def two : constZ ⟶ constZ := (2 : ℤ) • 𝟙 _

/-- Multiplication by `2` on the constant sheaf `ℤ` is a monomorphism: it is the
sheafification of the injective multiplication by `2` on the constant presheaf. -/
instance mono_two : Mono two := by
  let L := presheafToSheaf flatSiteZ (ModuleCat.{1} (ULift.{1} ℤ))
  have h : two = Functor.LaxMonoidal.ε L ≫ L.map ((2 : ℤ) • 𝟙 _) ≫
      (Functor.Monoidal.εIso L).inv := by
    rw [L.map_zsmul, L.map_id]
    simp [two]
  have := mono_two_smul_presheafUnit
  rw [h]
  infer_instance

/-- The short exact sequence `0 → ℤ → ℤ → ℤ/2 → 0` of sheaves on `(Spec ℤ)_fl`, with
`ℤ/2` realised as the cokernel of multiplication by `2`. -/
noncomputable def twoSeq : ShortComplex FlatSheafZ :=
  ShortComplex.mk two (cokernel.π two) (cokernel.condition two)

theorem twoSeq_shortExact : twoSeq.ShortExact where
  exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel two)
  mono_f := mono_two
  epi_g := inferInstanceAs (Epi (cokernel.π two))

/-- The sequence `0 → ℤ → ℤ → ℤ/2 → 0` as complexes concentrated in degree `0`. -/
noncomputable def twoSeqComplex : ShortComplex (CochainComplex FlatSheafZ ℤ) :=
  twoSeq.map (HomologicalComplex.single FlatSheafZ (ComplexShape.up ℤ) 0)

theorem twoSeqComplex_shortExact : twoSeqComplex.ShortExact :=
  twoSeq_shortExact.map_of_exact _

/-- The flat resolution `ℤ --2--> ℤ` (in degrees `-1` and `0`) of the sheaf `ℤ/2` placed in
degree `0`, on the big flat site `(Spec ℤ)_fl`: the mapping cone of multiplication by `2`,
mapped to its cokernel. Both terms are the constant sheaf `ℤ`, which is flat.
See more: Milne, Arithmetic duality theorems, pp. 230–231, prose. -/
noncomputable def res2 :
    Sheaf.FlatResolution ((HomologicalComplex.single FlatSheafZ (ComplexShape.up ℤ) 0).obj
      (cokernel two)) where
  P := CochainComplex.mappingCone twoSeqComplex.f
  π := CochainComplex.mappingCone.descShortComplex twoSeqComplex
  quasiIso := CochainComplex.mappingCone.quasiIso_descShortComplex twoSeqComplex_shortExact
  flat n := by
    have hZ : constZ.IsFlat := Sheaf.isFlat_unit
    have e := HomologicalComplex.homotopyCofiber.XIsoBiprod twoSeqComplex.f n (n + 1) rfl
    by_cases h₁ : n = -1
    · subst h₁
      exact isFlat_of_iso (e ≪≫ (isoBiprodZero (HomologicalComplex.isZero_single_obj_X _ _ _ _
        (by omega))).symm ≪≫ HomologicalComplex.singleObjXIsoOfEq _ _ _ _ (by omega)) hZ
    by_cases h₀ : n = 0
    · subst h₀
      exact isFlat_of_iso (e ≪≫ (isoZeroBiprod (HomologicalComplex.isZero_single_obj_X _ _ _ _
        (by omega))).symm ≪≫ HomologicalComplex.singleObjXIsoOfEq _ _ _ _ (by omega)) hZ
    refine isFlat_of_isZero ((CochainComplex.mappingCone.isZero_X_iff _ _).2
      ⟨HomologicalComplex.isZero_single_obj_X _ _ _ _ (by omega),
        HomologicalComplex.isZero_single_obj_X _ _ _ _ (by omega)⟩)
  boundedAbove := ⟨0, by
    rw [CochainComplex.isStrictlyLE_iff]
    intro i hi
    rw [CochainComplex.mappingCone.isZero_X_iff]
    exact ⟨HomologicalComplex.isZero_single_obj_X _ _ _ _ (by omega),
      HomologicalComplex.isZero_single_obj_X _ _ _ _ (by omega)⟩⟩

end NT.Witnesses.AlgebraicGeometry.Sites.FlatCohomology
