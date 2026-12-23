import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.Descent.OpenSections

/-!
# Extending modules over the operators from an affine open

On a smooth separated scheme over a field of characteristic zero sections over an affine open `W`
of quasi-coherent D-modules have a right adjoint: a module goes to the D-module, supported in `W`,
with those sections. It is exact and the counit is invertible.

## Main definitions and results

* `DerivedGeometry.SmoothCrystals.extendSections`, `openSectionsAdjunction`;
* `DerivedGeometry.SmoothCrystals.isIso_openSectionsAdjunction_counit`;
* `DerivedGeometry.SmoothCrystals.isSupported_extendSections`;
-/

universe u

open AlgebraicGeometry SatakeTheory.RankOne.AlgebraicGeometry CategoryTheory Limits Opposite
  TopologicalSpace ClassicalLanglands SatakeTheory.RankOne.ClassicalLanglands

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals

open _root_.DerivedGeometry

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {W : X.left.Opens}

variable (W) in
/-- The sections of a D-module extend uniquely from the intersections with `W`. -/
def HasSectionsOn (B : SheafOfModules.{u} (differentialOperatorSheaf X)) : Prop :=
  ∀ V : X.left.Opens, Function.Bijective (B.val.map (homOfLE (inf_le_left : V ⊓ W ≤ V)).op)

/-- An extension from `W` has its sections on `W`. -/
theorem hasSectionsOn_extendFromOpen (M : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    HasSectionsOn W ((extendFromOpen W (differentialOperatorSheaf X)).obj M) := fun V =>
  Function.bijective_iff_has_inverse.2
    ⟨fun x ↦ resHom M (le_inf inf_le_left (le_inf inf_le_right inf_le_left) :
        W ⊓ V ≤ W ⊓ (V ⊓ W)) x,
      fun x ↦ (resHom_resHom M (le_inf inf_le_left (le_inf inf_le_right inf_le_left) :
        W ⊓ V ≤ W ⊓ (V ⊓ W)) (inf_le_inf_left W inf_le_left) x).trans
          (resHom_self M (le_rfl : W ⊓ V ≤ W ⊓ V) x),
      fun y ↦ (resHom_resHom M (inf_le_inf_left W inf_le_left)
        (le_inf inf_le_left (le_inf inf_le_right inf_le_left) : W ⊓ V ≤ W ⊓ (V ⊓ W)) y).trans
          (resHom_self M (le_rfl : W ⊓ (V ⊓ W) ≤ W ⊓ (V ⊓ W)) y)⟩

/-- A D-module with sections on `W` is supported in it. -/
theorem HasSectionsOn.isSupported {B : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (hB : HasSectionsOn W B) : IsAffineOpen.IsSupported W ((forgetAction X).obj B) :=
  fun V _ => by
    suffices key : ∀ (A : X.left.Opens) (_ : A = V ⊓ W) (h : A ≤ V),
        Function.Bijective (B.val.map (homOfLE h).op) from key _ (inf_comm W V) inf_le_right
    rintro A rfl h
    exact hB V

variable [CharZero k] [Smooth X.hom] (hW : IsAffineOpen W)

include hW in
/-- Maps into a D-module with sections on `W` are the linear maps of the sections over `W`. -/
theorem bijective_operatorSections_map {M B : DModule X} (hB : HasSectionsOn W B.obj) :
    Function.Bijective ((operatorSections W).map : (M ⟶ B) → _) := by
  refine ⟨fun f g h => ?_, fun φ => ?_⟩
  · refine InducedCategory.hom_ext ((SheafOfModules.bijective_overFunctor_map hB).1 ?_)
    exact hom_over_ext hW M.property fun m => congr(($h) m)
  · obtain ⟨s, hs⟩ := exists_overApp_eq (N := B.obj) hW M.property φ.hom
    obtain ⟨f, hf⟩ := SheafOfModules.exists_over_map_eq hB s
    subst hf
    exact ⟨InducedCategory.homMk f, ModuleCat.hom_ext (LinearMap.ext hs)⟩

/-- Maps into a D-module with sections on `W` are the linear maps of the sections over `W`, over
the differential operators of the functions. -/
theorem bijective_openSections_map {M B : DModule X} (hB : HasSectionsOn W B.obj) :
    Function.Bijective ((openSections hW).map : (M ⟶ B) → _) :=
  ((operatorsModulesEquiv hW).fullyFaithfulFunctor.map_bijective _ _).comp
    (bijective_operatorSections_map hW hB)

variable [X.left.IsSeparated]

variable (W) in
/-- The extension from `W` of a quasi-coherent D-module. -/
abbrev extendDModule (hW : IsAffineOpen W) (M : DModule X) : DModule X :=
  ⟨(extendFromOpen W (differentialOperatorSheaf X)).obj M.obj,
    isQuasicoherentDModule_extendFromOpen hW M.property⟩

include hW in
/-- Every module over the operators on `W` is the module of sections of a D-module with sections
on `W`. -/
theorem exists_hasSectionsOn (N : ModuleCat.{u} ((differentialOperatorSheaf X).obj.obj (op W))) :
    ∃ B : DModule X, HasSectionsOn W B.obj ∧ Nonempty ((operatorSections W).obj B ≅ N) := by
  let D := (differentialOperatorSheaf X).obj.obj (op W)
  let p : (N →₀ D) →ₗ[D] N := Finsupp.linearCombination D id
  have hp : Function.Surjective p := fun n => ⟨Finsupp.single n 1,
    (Finsupp.linearCombination_single _ _ _).trans (one_smul _ _)⟩
  let q : (LinearMap.ker p →₀ D) →ₗ[D] (N →₀ D) :=
    (LinearMap.ker p).subtype ∘ₗ Finsupp.linearCombination D id
  let G : DModule X := ⟨SheafOfModules.free N, isQuasicoherentDModule_free N⟩
  let B : DModule X := extendDModule W hW G
  let H : DModule X :=
    ⟨SheafOfModules.free (LinearMap.ker p), isQuasicoherentDModule_free (LinearMap.ker p)⟩
  let eB : (N →₀ D) ≃ₗ[D] ((operatorSections W).obj B : Type u) :=
    LinearEquiv.ofBijective (toFreeExtend (differentialOperatorSheaf X) W N)
      (bijective_toFreeExtend hW N)
  let eH : (LinearMap.ker p →₀ D) ≃ₗ[D] ((operatorSections W).obj H : Type u) :=
    LinearEquiv.ofBijective (toFreeSections W (LinearMap.ker p))
      (bijective_toFreeSections hW (LinearMap.ker p))
  obtain ⟨ψ, hψ⟩ := (bijective_operatorSections_map hW (M := H) (B := B)
    (hasSectionsOn_extendFromOpen _)).2
    (ModuleCat.ofHom (X := (operatorSections W).obj H) (Y := (operatorSections W).obj B)
      (eB.toLinearMap ∘ₗ q ∘ₗ eH.symm.toLinearMap))
  let C := cokernel ψ
  have hr : LinearMap.range ((operatorSections W).map ψ).hom =
      LinearMap.ker (p ∘ₗ eB.symm.toLinearMap) := by
    rw [hψ]
    ext y
    refine ⟨?_, fun hy => ⟨eH (Finsupp.single ⟨eB.symm y, hy⟩ 1), ?_⟩⟩
    · rintro ⟨z, rfl⟩
      exact (congrArg p (eB.symm_apply_apply _)).trans
        (Finsupp.linearCombination D id (eH.symm z)).2
    · refine (congrArg (fun t => eB (q t)) (eH.symm_apply_apply _)).trans ?_
      refine (congrArg (fun t : LinearMap.ker p => eB t.1)
        ((Finsupp.linearCombination_single (R := D) (v := id) (1 : D) _).trans
          (one_smul D _))).trans ?_
      exact eB.apply_symm_apply y
  have := (preservesFiniteLimits_and_colimits_operatorSections (X := X) hW).2
  let e : (operatorSections W).obj C ≅ N :=
    PreservesCokernel.iso (operatorSections W) ψ ≪≫ ModuleCat.cokernelIsoRangeQuotient _ ≪≫
      ((Submodule.quotEquivOfEq _ _ hr).trans
        ((p ∘ₗ eB.symm.toLinearMap).quotKerEquivOfSurjective
          (hp.comp eB.symm.surjective))).toModuleIso
  let η : C ⟶ extendDModule W hW C :=
    InducedCategory.homMk ((extendFromOpenUnit W (differentialOperatorSheaf X)).app C.obj)
  have : IsIso ((operatorSections W).map η) :=
    (ConcreteCategory.isIso_iff_bijective _).2 (bijective_unit_sections W C.obj)
  exact ⟨extendDModule W hW C, hasSectionsOn_extendFromOpen _,
    ⟨(asIso ((operatorSections W).map η)).symm ≪≫ e⟩⟩

/-- A D-module with sections on `W` with given sections over the differential operators. -/
def extendObj (N : ModuleCat.{u} (differentialOperators k Γ(X.left, W))) : DModule X :=
  (exists_hasSectionsOn hW ((operatorsModulesEquiv hW).inverse.obj N)).choose

theorem hasSectionsOn_extendObj (N : ModuleCat.{u} (differentialOperators k Γ(X.left, W))) :
    HasSectionsOn W (extendObj hW N).obj :=
  (exists_hasSectionsOn hW ((operatorsModulesEquiv hW).inverse.obj N)).choose_spec.1

/-- The sections over `W` of the extension of a module. -/
def openSectionsExtendIso (N : ModuleCat.{u} (differentialOperators k Γ(X.left, W))) :
    (openSections hW).obj (extendObj hW N) ≅ N :=
  (operatorsModulesEquiv hW).functor.mapIso
      (exists_hasSectionsOn hW ((operatorsModulesEquiv hW).inverse.obj N)).choose_spec.2.some ≪≫
    (operatorsModulesEquiv hW).counitIso.app N

/-- Maps to the extension of a module are the linear maps from the sections over `W`. -/
def openSectionsHomEquiv (M : DModule X)
    (N : ModuleCat.{u} (differentialOperators k Γ(X.left, W))) :
    ((openSections hW).obj M ⟶ N) ≃ (M ⟶ extendObj hW N) :=
  ((Equiv.ofBijective _ (bijective_openSections_map hW (M := M)
    (hasSectionsOn_extendObj hW N))).trans ((openSectionsExtendIso hW N).homToEquiv)).symm

theorem openSectionsHomEquiv_naturality (M' M : DModule X)
    (N : ModuleCat.{u} (differentialOperators k Γ(X.left, W))) (f : M' ⟶ M)
    (g : (openSections hW).obj M ⟶ N) :
    openSectionsHomEquiv hW M' N ((openSections hW).map f ≫ g) =
      f ≫ openSectionsHomEquiv hW M N g := by
  refine (openSectionsHomEquiv hW M' N).symm.injective ?_
  rw [Equiv.symm_apply_apply]
  change _ = (openSections hW).map (f ≫ openSectionsHomEquiv hW M N g) ≫ _
  rw [Functor.map_comp, Category.assoc]
  exact congrArg (_ ≫ ·) ((openSectionsHomEquiv hW M N).symm_apply_apply g).symm

/-- Extension from `W` of modules over the differential operators of its functions. -/
def extendSections : ModuleCat.{u} (differentialOperators k Γ(X.left, W)) ⥤ DModule X :=
  Adjunction.rightAdjointOfEquiv (openSectionsHomEquiv hW) (openSectionsHomEquiv_naturality hW)

/-- Sections over `W` are left adjoint to extension from `W`. -/
def openSectionsAdjunction : openSections hW ⊣ extendSections hW :=
  Adjunction.adjunctionOfEquivRight (openSectionsHomEquiv hW) (openSectionsHomEquiv_naturality hW)

theorem openSectionsAdjunction_counit_app
    (N : ModuleCat.{u} (differentialOperators k Γ(X.left, W))) :
    (openSectionsAdjunction hW).counit.app N = (openSectionsExtendIso hW N).hom := by
  refine (?_ : _ = (openSections hW).map (𝟙 _) ≫ (openSectionsExtendIso hW N).hom).trans
    (by simp only [CategoryTheory.Functor.map_id, Category.id_comp])
  rfl

/-- The sections over `W` of an extension give the module back. -/
instance isIso_openSectionsAdjunction_counit : IsIso (openSectionsAdjunction hW).counit :=
  haveI : ∀ N, IsIso ((openSectionsAdjunction hW).counit.app N) := fun N => by
    rw [openSectionsAdjunction_counit_app]
    infer_instance
  NatIso.isIso_of_isIso_app _

instance : (extendSections hW).Additive :=
  (openSectionsAdjunction hW).right_adjoint_additive

instance : PreservesFiniteLimits (extendSections hW) :=
  haveI := (openSectionsAdjunction hW).rightAdjoint_preservesLimits
  inferInstance

include hW in
omit [CharZero k] [Smooth X.hom] in
/-- A map between D-modules with sections on `W` is an epimorphism if it is one on the sections
over `W`. -/
theorem epi_of_epi_openSections {B B' : DModule X} (hB : HasSectionsOn W B.obj)
    (hB' : HasSectionsOn W B'.obj) (ψ : B ⟶ B') [Epi ((openSections hW).map ψ)] : Epi ψ := by
  refine Preadditive.epi_of_isZero_cokernel ψ ?_
  have h0 : IsZero ((openSections hW).obj (cokernel ψ)) :=
    (isZero_cokernel_of_epi ((openSections hW).map ψ)).of_iso
      (PreservesCokernel.iso (openSections hW) ψ)
  refine IsZero.of_full_of_faithful_of_isZero (isQuasicoherentDModule X).ι _
    (isZero_of_sections_eq_zero fun x U hx => ?_)
  obtain ⟨V, hV, hxV, hVU⟩ := exists_isAffineOpen_mem_and_subset hx
  refine ⟨V, hxV, hVU, fun c => ?_⟩
  have : Epi (cokernel.π ψ).hom :=
    inferInstanceAs (Epi ((isQuasicoherentDModule X).ι.map (cokernel.π ψ)))
  obtain ⟨s, rfl⟩ := app_surjective_of_epi hV (cokernel.π ψ).hom B'.property
    (cokernel ψ).property c
  obtain ⟨t, ht⟩ := (ShortComplex.moduleCat_exact_iff _).1
    (exact_operatorSections (hV.inf hW) (ShortComplex.exact_cokernel ψ))
    (B'.obj.val.map (homOfLE (inf_le_left : V ⊓ W ≤ V)).op s)
    (sections_eq_zero_of_le hW h0 inf_le_right _)
  obtain ⟨t', rfl⟩ := (hB V).2 t
  have hs : ψ.hom.val.app (op V) t' = s := (hB' V).1
    ((PresheafOfModules.naturality_apply ψ.hom.val
      (homOfLE (inf_le_left : V ⊓ W ≤ V)).op t').symm.trans ht)
  rw [← hs]
  exact congr((($(cokernel.condition ψ)).hom.val.app (op V)) t')

/-- Extension from `W` keeps epimorphisms. -/
instance preservesEpimorphisms_extendSections : (extendSections hW).PreservesEpimorphisms where
  preserves {N N'} f _ :=
    haveI : Epi ((openSections hW).map ((extendSections hW).map f)) :=
      ((MorphismProperty.epimorphisms _).arrow_mk_iso_iff (Arrow.isoMk
        (asIso ((openSectionsAdjunction hW).counit.app N))
        (asIso ((openSectionsAdjunction hW).counit.app N'))
        ((openSectionsAdjunction hW).counit.naturality f).symm)).2
        (MorphismProperty.epimorphisms.infer_property f)
    epi_of_epi_openSections hW (hasSectionsOn_extendObj hW N) (hasSectionsOn_extendObj hW N')
      ((extendSections hW).map f)

instance : PreservesFiniteColimits (extendSections hW) :=
  haveI : (extendSections hW).PreservesHomology :=
    Functor.preservesHomology_of_preservesEpis_and_kernels _
  Functor.preservesFiniteColimits_of_preservesHomology _

/-- An extension from `W` is supported in `W`. -/
theorem isSupported_extendSections (N : ModuleCat.{u} (differentialOperators k Γ(X.left, W))) :
    IsAffineOpen.IsSupported W ((forgetAction X).obj ((extendSections hW).obj N).obj) :=
  (hasSectionsOn_extendObj hW N).isSupported

end SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals

end
