import Canon.Lemmas.ClassicalLanglands.SixOperations.AffineDirectImage
import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedSupport
import Canon.Lemmas.ClassicalLanglands.SixOperations.ComponentSplit
import Canon.Lemmas.ClassicalLanglands.SixOperations.OpenDirectImage
import Mathlib.Tactic.Clean

/-!
# Modules determined on an open with affine inclusion

Let an open `D` of a scheme meet every affine open in an affine open and let `K` be a module over
a sheaf of rings under the functions, quasi-coherent over them, with the sections over every open
`W` those over `D ⊓ W`.  Then `K` is the derived direct image of its restriction to `D`, so it
receives no map, in any degree, from the complexes vanishing on `D`.

## Main results

* `LanglandsSatake.isAcyclicClass_extendFromOpen`
* `LanglandsSatake.eq_zero_of_supportOutside_of_isIso_unit`
-/

noncomputable section

universe w w' u

open CategoryTheory Limits TopologicalSpace Opposite AlgebraicGeometry ClassicalLanglands

namespace SatakePackage.LanglandsSatake

variable {X : Scheme.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  (ι : X.ringCatSheaf ⟶ R) (D : X.Opens)

set_option maxHeartbeats 300000 in
-- instance search for extensions of restricted modules
/-- **The modules without higher cohomology on the traces of affine opens** are adapted to
extension from `D`. -/
theorem isAcyclicClass_extendFromOpen :
    (extendFromOpen D R).IsAcyclicClass fun M => ∀ V : X.Opens, IsAffineOpen V →
      Scheme.Modules.IsAcyclicOn ((toModules ι).obj M) (D ⊓ V) where
  of_isZero {M} hM V _ := Scheme.Modules.IsFlasque.isAcyclicOn (M := (toModules ι).obj M)
    (fun _ V' h s => ⟨0, (map_zero _).trans (congrArg
      (fun φ : M ⟶ M => φ.val.app (op V') s) (hM.eq_of_src (0 : M ⟶ M) (𝟙 M)))⟩) (D ⊓ V)
  of_injective I _ V _ := Scheme.Modules.IsFlasque.isAcyclicOn (M := (toModules ι).obj I)
    (fun _ _ h => Scheme.Modules.surjective_map_of_injective I (homOfLE h)) (D ⊓ V)
  of_iso {M N} e h V hV n α := by
    let e' := (toModules ι).mapIso e
    rw [← Abelian.Ext.comp_mk₀_id α, ← e'.inv_hom_id, ← Abelian.Ext.mk₀_comp_mk₀,
      ← Abelian.Ext.comp_assoc_of_second_deg_zero, h V hV n (α.comp _ _), Abelian.Ext.zero_comp]
  biprod {M N} hM hN V hV n α := by
    let G := toModules ι
    rw [← Abelian.Ext.comp_mk₀_id α]
    have h : 𝟙 (G.obj (M ⊞ N)) =
        G.map biprod.fst ≫ G.map biprod.inl + G.map biprod.snd ≫ G.map biprod.inr := by
      rw [← G.map_comp, ← G.map_comp, ← G.map_add, biprod.total, G.map_id]
    erw [h]
    rw [Abelian.Ext.mk₀_add, Abelian.Ext.comp_add, ← Abelian.Ext.mk₀_comp_mk₀,
      ← Abelian.Ext.mk₀_comp_mk₀, ← Abelian.Ext.comp_assoc_of_second_deg_zero,
      ← Abelian.Ext.comp_assoc_of_second_deg_zero, hM V hV n (α.comp _ _),
      hN V hV n (α.comp _ _), Abelian.Ext.zero_comp, Abelian.Ext.zero_comp, add_zero]
  epi_map {S} hS h := by
    refine (SheafOfModules.toSheaf R).epi_of_epi_map ?_
    let g := (SheafOfModules.toSheaf R).map ((extendFromOpen D R).map S.g)
    have hloc : TopCat.Presheaf.IsLocallySurjective g.hom := by
      refine (TopCat.Presheaf.isLocallySurjective_iff _).2 fun V s x hx => ?_
      obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hWV⟩ :=
        X.isBasis_affineOpens.exists_subset_of_mem_open hx V.isOpen
      obtain ⟨t, ht⟩ := Scheme.Modules.app_surjective_of_openCohomology_eq_zero
        (shortExact_map_restrictScalars ι hS) (h W hW 0)
        (((SheafOfModules.toSheaf R).obj _).obj.map (homOfLE hWV).op s)
      exact ⟨W, hWV, ⟨t, ht⟩, hxW⟩
    exact (Sheaf.isLocallySurjective_iff_epi' AddCommGrpCat.{u} g).1 hloc
  of_shortExact {S} hS h₁ h₂ V hV :=
    Scheme.Modules.isAcyclicOn_of_shortExact (shortExact_map_restrictScalars ι hS) (h₁ V hV)
      (h₂ V hV)

variable [HasDerivedCategory.{w} (SheafOfModules.{u} R)]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (restrictSheafRing D R))]

include ι in
/-- **A module determined on `D` receives nothing from the complexes vanishing there.** -/
theorem eq_zero_of_supportOutside_of_isIso_unit (hD : ∀ V, IsAffineOpen V → IsAffineOpen (D ⊓ V))
    {K : SheafOfModules.{u} R} (hK : ((toModules ι).obj K).IsQuasicoherent)
    [IsIso ((extendFromOpenUnit D R).app K)] {C : DerivedCategory (SheafOfModules.{u} R)}
    (hC : supportOutside D R C) (n : ℤ)
    (f : C ⟶ ((DerivedCategory.singleFunctor _ 0).obj K)⟦n⟧) : f = 0 := zeta% clean% by
  have := SheafOfModules.isGrothendieckAbelian R
  obtain ⟨J, adj, -, -⟩ := exists_derived_restrictModules_adjunction D R
  let K₀ : CochainComplex (SheafOfModules.{u} R) ℤ := (CochainComplex.singleFunctor _ 0).obj K
  have hK₀ : K₀.IsStrictlyGE 0 := inferInstance
  obtain ⟨L, hL, i, hi⟩ := CochainComplex.Plus.exists_quasiIso_injective ⟨K₀, 0, hK₀⟩ 0
  let I := ((InjectiveObject.ι _).mapCochainComplexPlus.obj L).obj
  have : I.IsStrictlyGE 0 :=
    have := hL
    (CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff _ _ _).2 this
  have hinj : ∀ p, Injective (I.X p) := fun p => (L.obj.X p).property
  have : QuasiIso i.hom := hi
  have : PreservesFiniteLimits (extendFromOpen D R) :=
    preservesFiniteLimits_of_natIso (restrictDirectImageIso D R)
  have hP := isAcyclicClass_extendFromOpen ι D
  let E := (extendFromOpen D R).mapHomologicalComplex (ComplexShape.up ℤ)
  have : QuasiIso (E.map i.hom) := hP.quasiIso_map i.hom 0 0
    (fun p => by
      by_cases hp : p = 0
      · subst hp
        exact hP.of_iso (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 K).symm
          fun V hV => hasAcyclicSections_of_isQuasicoherent ι hK _ (hD V hV)
      · exact hP.of_isZero (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 K p hp))
    fun p => have := hinj p; hP.of_injective _
  let η : K₀ ⟶ E.obj K₀ := (NatTrans.mapHomologicalComplex (extendFromOpenUnit D R) _).app K₀
  have : ∀ p, IsIso (η.f p) := fun p => by
    by_cases hp : p = 0
    · subst hp
      exact (NatTrans.isIso_app_iff_of_iso (extendFromOpenUnit D R)
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 K)).2 inferInstance
    · have h := HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 K p hp
      exact h.isIso ((extendFromOpen D R).map_isZero h) _
  have := HomologicalComplex.Hom.isIso_of_components η
  obtain ⟨e⟩ := nonempty_obj_restrict_iso_extendFromOpen D adj I 0
    fun p => have := hinj p; fun _ _ h => Scheme.Modules.surjective_map_of_injective _ (homOfLE h)
  let e₁ : (DerivedCategory.singleFunctor _ 0).obj K ≅
      J.obj ((restrictModules D R).mapDerivedCategory.obj (DerivedCategory.Q.obj I)) :=
    (DerivedCategory.singleFunctorIsoCompQ _ 0).app K ≪≫
      DerivedCategory.Q.mapIso (asIso η) ≪≫ asIso (DerivedCategory.Q.map (E.map i.hom)) ≪≫ e.symm
  have := isTriangulated_supportOutside D R
  have h : ∀ g : C⟦-n⟧ ⟶ (DerivedCategory.singleFunctor _ 0).obj K, g = 0 := fun g =>
    (cancel_mono e₁.hom).1 ((adj.subsingleton_hom_of_isZero_obj
      ((supportOutside D R).le_shift (-n) _ hC) _).elim _ _)
  exact ((shiftEquiv (DerivedCategory (SheafOfModules.{u} R)) n).symm.toAdjunction.homEquiv C _
    ).symm.injective ((h _).trans (h _).symm)

end SatakePackage.LanglandsSatake

end
