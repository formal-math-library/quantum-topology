import Canon.Lemmas.ClassicalLanglands.DModule.SupportedHom
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.SupportedProducts

/-!
# Classes supported over an open part

Let a module `K` receive no class from complexes vanishing on an open `D`, as a quasi-coherent
module on which the equation of the complement is invertible. Then a class of `K` supported
outside `Ω ⊓ D` restricts to zero on the closed subsets of `Ω`: a complex vanishing on `Ω ⊓ D`,
cut down to `Ω`, vanishes on `D`, and on a closed subset of `Ω` cutting down changes nothing.
Classes from the open part are so seen to vanish on the boundary.

## Main results

* `LanglandsSatake.comp_restrictToClosed_eq_zero_of_inf`
-/

noncomputable section

universe w w' u

open CategoryTheory Limits Abelian TopologicalSpace Opposite ClassicalLanglands LanglandsStatement
  DerivedCategory

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

section General

variable {C D : Type*} [Category C] [Category D] (F : C ⥤ D)

/-- A functor that inverts a map inverts each map equal to it. -/
theorem isIso_map_of_heq {A A' B B' : C} {f : A ⟶ B} {g : A' ⟶ B'} (h : IsIso (F.map g))
    (hA : A = A') (hB : B = B') (hf : HEq f g) : IsIso (F.map f) := by
  subst hA hB
  rwa [eq_of_heq hf]

/-- An exact functor inverts a map of complexes on derived categories if it inverts its components. -/
theorem isIso_mapDerivedCategory_map_Q [Abelian C] [Abelian D] [HasDerivedCategory C]
    [HasDerivedCategory D] [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {K L : CochainComplex C ℤ} (f : K ⟶ L) (h : ∀ n, IsIso (F.map (f.f n))) :
    IsIso (F.mapDerivedCategory.map (DerivedCategory.Q.map f)) := by
  have : ∀ n, IsIso (((F.mapHomologicalComplex _).map f).f n) := h
  have := HomologicalComplex.Hom.isIso_of_components ((F.mapHomologicalComplex _).map f)
  exact IsIso.of_isIso_fac_right (F.mapDerivedCategoryFactors_hom_naturality f)

end General

attribute [local instance] SheafOfModules.hasExt

variable {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  [HasDerivedCategory.{w} (SheafOfModules.{u} R)] {D : Opens X}
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (restrictSheafRing D R))]

variable {Ω U : Opens X} [HasDerivedCategory.{w'} (SheafOfModules.{u} (restrictSheafRing U R))]

omit [HasDerivedCategory.{w} (SheafOfModules.{u} R)]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (restrictSheafRing D R))]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (restrictSheafRing U R))] in
/-- Sections supported in an open give an exact functor. -/
theorem preservesFiniteColimits_sectionsSupportedInFunctor :
    PreservesFiniteColimits (sectionsSupportedInFunctor (R := R) Ω) := by
  have := (preservesFiniteLimits_and_colimits_extendByZero (R := R) Ω.isOpen.isLocallyClosed).2
  let e : sectionsSupportedInFunctor (R := R) Ω ≅ extendByZero Ω.isOpen.isLocallyClosed :=
    NatIso.ofComponents (fun M => (extendByZeroIsoSectionsSupportedIn Ω M).symm) fun {M N} f => by
      change sectionsSupportedInMap f Ω ≫
          sectionsSupportedInOfLE N (le_coborderOpens Ω) ≫ extendByZeroπ _ N =
        (sectionsSupportedInOfLE M (le_coborderOpens Ω) ≫ extendByZeroπ _ M) ≫ _
      rw [Category.assoc, extendByZeroπ_map, ← Category.assoc, ← Category.assoc]
      exact congrArg (· ≫ extendByZeroπ _ N)
        ((sectionsSupportedInTrans (le_coborderOpens Ω)).naturality f)
  exact preservesFiniteColimits_of_natIso e.symm

omit [HasDerivedCategory.{w'} (SheafOfModules.{u} (restrictSheafRing D R))]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (restrictSheafRing U R))] in
/-- On a closed subset of `Ω` cutting down to `Ω` changes nothing. -/
theorem isIso_map_derivedSupportedι {Z : Set X} (hZ : IsClosed Z) (hZΩ : Z ⊆ Ω)
    [PreservesFiniteLimits (extendByZero (R := R) hZ.isLocallyClosed)]
    [PreservesFiniteColimits (extendByZero (R := R) hZ.isLocallyClosed)]
    [PreservesFiniteColimits (sectionsSupportedInFunctor (R := R) Ω)]
    (N : DerivedCategory (SheafOfModules.{u} R)) :
    IsIso ((extendByZero hZ.isLocallyClosed).mapDerivedCategory.map
      ((derivedSupportedι Ω).app N)) := by
  let F := extendByZero (R := R) hZ.isLocallyClosed
  suffices h : ∀ K, IsIso (F.mapDerivedCategory.map
      ((derivedSupportedι Ω).app (DerivedCategory.Q.obj K))) from
    (NatTrans.isIso_app_iff_of_iso (Functor.whiskerRight (derivedSupportedι Ω) F.mapDerivedCategory)
      (DerivedCategory.Q.objObjPreimageIso N)).1 (h _)
  intro K
  have hn : ∀ M, IsIso (F.map (sectionsSupportedInι M Ω)) := fun M => by
    refine SheafOfModules.isIso_of_stalkAb _ fun x => ?_
    by_cases hx : x ∈ Z
    · have := isIso_stalkAb_sectionsSupportedInι M (hZΩ hx)
      have : IsIso ((SheafOfModules.stalkAb R x).map (F.map (sectionsSupportedInι M Ω)) ≫
          (stalkExtendByZeroIso hZ.isLocallyClosed M hx).hom) := by
        rw [stalkExtendByZeroIso_naturality]
        infer_instance
      exact IsIso.of_isIso_comp_right _ (stalkExtendByZeroIso hZ.isLocallyClosed M hx).hom
    · exact (isZero_stalkAb_extendByZero hZ.isLocallyClosed _ hx).isIso
        (isZero_stalkAb_extendByZero hZ.isLocallyClosed _ hx) _
  have : IsIso (F.mapDerivedCategory.map (DerivedCategory.Q.map (complexSupportedι Ω K))) :=
    isIso_mapDerivedCategory_map_Q F _ fun n =>
      isIso_map_of_heq F (hn (K.X n)) rfl rfl HEq.rfl
  rw [derivedSupportedι_app_Q, Functor.map_comp]
  infer_instance

/-- **A class supported outside `Ω ⊓ D` vanishes on closed subsets of `Ω`** if its module receives
nothing from complexes vanishing on `D`. -/
theorem comp_restrictToClosed_eq_zero_of_inf (hU : Ω ⊓ D ≤ U) {Z : Set X} (hZ : IsClosed Z)
    (hZΩ : Z ⊆ Ω) {O K : SheafOfModules.{u} R} {m : ℕ} (a : Ext O K m)
    (hK : ∀ C, supportOutside D R C → ∀ f : C ⟶ ((singleFunctor _ 0).obj K)⟦(m : ℤ)⟧, f = 0)
    (ha : FactorsOutside U a.hom) :
    a.comp (Ext.mk₀ (restrictToClosed K hZ)) (add_zero m) = 0 := by
  let F := extendByZero (R := R) hZ.isLocallyClosed
  obtain ⟨_, _⟩ := preservesFiniteLimits_and_colimits_extendByZero (R := R) hZ.isLocallyClosed
  let Γ := sectionsSupportedInFunctor (R := R) Ω
  have : PreservesFiniteColimits Γ := preservesFiniteColimits_sectionsSupportedInFunctor
  have := SheafOfModules.isGrothendieckAbelian R
  let η : 𝟭 (SheafOfModules.{u} R) ⟶ F :=
    { app := fun M => restrictToClosed M hZ
      naturality := fun _ _ f => restrictToClosed_naturality f hZ }
  have h := ExtExternal.mapExactFunctor_naturality η a
  rw [mapExactFunctor_id_of_enoughInjectives] at h
  refine h.trans ?_
  suffices h0 : a.mapExactFunctor F = 0 by rw [h0, Ext.comp_zero]
  obtain ⟨N, u, v, hN, huv⟩ := ha
  have hv : (derivedSupportedι Ω).app N ≫ v = 0 := hK _
    (supportOutside_of_isZero_stalkAb_homology fun i x hx => by
      refine IsZero.of_iso ?_
        ((SheafOfModules.stalkAb R x).mapIso ((Γ.mapDerivedHomologyIso i).app N))
      by_cases hxΩ : x ∈ Ω
      · exact IsZero.of_iso (isZero_stalkAb_homology_of_mem hN i (hU ⟨hxΩ, hx⟩))
          (@asIso _ _ _ _ ((SheafOfModules.stalkAb R x).map
            (sectionsSupportedInι ((homologyFunctor _ i).obj N) Ω))
            (isIso_stalkAb_sectionsSupportedInι _ hxΩ))
      · exact isZero_stalkAb_sectionsSupportedIn _ hxΩ) _
  have hc := isIso_map_derivedSupportedι hZ hZΩ N
  have hv' : F.mapDerivedCategory.map v = 0 := by
    rw [← cancel_epi (F.mapDerivedCategory.map ((derivedSupportedι Ω).app N)), comp_zero]
    refine (F.mapDerivedCategory.map_comp _ _).symm.trans ?_
    exact (congrArg F.mapDerivedCategory.map hv).trans (Functor.map_zero _ _ _)
  ext
  rw [Ext.mapExactFunctor_hom, Ext.zero_hom, ← huv, ShiftedHom.map, Functor.map_comp, hv']
  simp

end SatakePackage.LanglandsSatake

end
