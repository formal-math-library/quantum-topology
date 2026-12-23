import Canon.Lemmas.StatementNotions.WebsterWilliamson.DerivedLocalisation

/-!
# The localisations of a closed subset and of its complement

For the inclusion `i` of a closed subset or of an open one the unit `𝟭 ⟶ i_* i^*` and its kernel
have right derived functors that form a localisation of the derived category of sheaves.

## Main results

* `WebsterWilliamson.isLocalisation_closed`: for the inclusion of a closed subset.
* `WebsterWilliamson.isLocalisation_open`: for the inclusion of its complement.
-/

open CategoryTheory Limits DerivedCategory Pretriangulated

noncomputable section

namespace WebsterWilliamson

open StatementNotions.WebsterWilliamson

section Kernel

variable {A B : Type*} [Category* A] [Category* B] [Abelian B] {F G : A ⥤ B} (η : F ⟶ G)

/-- The inclusion of the kernel composes to zero, at every object. -/
theorem kernel_condition_app (X : A) : (kernel.ι η).app X ≫ η.app X = 0 :=
  (NatTrans.comp_app _ _ X).symm.trans (congrArg (NatTrans.app · X) (kernel.condition η))

/-- The kernel of a natural transformation, at an object, is the kernel of its component. -/
def isLimitKernelApp (X : A) :
    IsLimit (KernelFork.ofι ((kernel.ι η).app X) (kernel_condition_app η X)) :=
  isLimitForkMapOfIsLimit' ((evaluation A B).obj X) (kernel.condition η) (kernelIsKernel η)

/-- A natural transformation whose component is an epimorphism gives a short exact sequence. -/
theorem shortExact_kernel_app {X : A} (h : Epi (η.app X)) :
    (ShortComplex.mk ((kernel.ι η).app X) (η.app X) (kernel_condition_app η X)).ShortExact where
  exact := ShortComplex.exact_of_f_is_kernel _ (isLimitKernelApp η X)
  mono_f := inferInstanceAs (Mono ((kernel.ι η).app X))
  epi_g := h

/-- The kernel of a natural transformation vanishes where the component is an isomorphism. -/
theorem isZero_kernel_obj {X : A} (h : IsIso (η.app X)) : IsZero ((kernel η).obj X) := by
  have h₁ : (kernel.ι η).app X = 0 := by
    rw [← cancel_mono (η.app X), kernel_condition_app, zero_comp]
  rw [IsZero.iff_id_eq_zero, ← cancel_mono ((kernel.ι η).app X), h₁, comp_zero, comp_zero]

instance additive_kernel [Preadditive A] [F.Additive] [G.Additive] : (kernel η).Additive where
  map_add {X Y f g} := by
    rw [← cancel_mono ((kernel.ι η).app Y)]
    simp

/-- A morphism from an injective object with an injective kernel is an epimorphism followed by a
split monomorphism. -/
theorem exists_epi_comp_split {K X Y : B} {i : K ⟶ X} {f : X ⟶ Y} (w : i ≫ f = 0)
    (h : IsLimit (KernelFork.ofι i w)) (hK : Injective K) (hX : Injective X) :
    ∃ (Q : B) (e : X ⟶ Q) (m : Q ⟶ Y) (s : Y ⟶ Q), Epi e ∧ e ≫ m = f ∧ m ≫ s = 𝟙 Q := by
  have hf : Abelian.factorThruImage f ≫ Abelian.image.ι f = f := Abelian.image.fac f
  have w' : i ≫ Abelian.factorThruImage f = 0 := by
    rw [← cancel_mono (Abelian.image.ι f), Category.assoc, hf, zero_comp, w]
  have hi : Mono i := mono_of_isLimit_fork h
  have hS : (ShortComplex.mk _ _ w').ShortExact :=
    { exact := ShortComplex.exact_of_f_is_kernel _ (isKernelOfComp _ _ h w' hf) }
  let σ := hS.splittingOfInjective
  have hQ : Injective (Abelian.image f) := Retract.injective
    { i := σ.s, r := Abelian.factorThruImage f, retract := σ.s_g : Retract (Abelian.image f) X }
  exact ⟨_, _, _, _, inferInstance, hf,
    Injective.comp_factorThru (𝟙 (Abelian.image f)) (Abelian.image.ι f)⟩

/-- A natural transformation that is objectwise the kernel of another one is its kernel. -/
theorem isIso_kernel_lift {N : A ⥤ B} (ν : N ⟶ F) (w : ν ≫ η = 0)
    (h : ∀ X, Nonempty (IsLimit (KernelFork.ofι (ν.app X)
      ((NatTrans.comp_app _ _ X).symm.trans (congrArg (NatTrans.app · X) w))))) :
    IsIso (kernel.lift η ν w) := by
  refine (NatTrans.isIso_iff_isIso_app _).2 fun X ↦ ?_
  obtain ⟨h⟩ := h X
  have e : (kernel.lift η ν w).app X = (h.conePointUniqueUpToIso (isLimitKernelApp η X)).hom := by
    rw [← cancel_mono ((kernel.ι η).app X), ← NatTrans.comp_app, kernel.lift_ι]
    exact (h.conePointUniqueUpToIso_hom_comp (isLimitKernelApp η X) WalkingParallelPair.zero).symm
  rw [e]
  infer_instance

end Kernel

section Unit

variable {A B : Type*} [Category* A] [Category* B] {L : A ⥤ B} {R : B ⥤ A} (adj : L ⊣ R)
  [IsIso adj.counit]

/-- The unit is an isomorphism on local objects. -/
theorem isIso_unit_app_obj (Y : B) : IsIso (adj.unit.app (R.obj Y)) :=
  isIso_of_comp_hom_eq_id (R.map (adj.counit.app Y)) (adj.right_triangle_components Y)

/-- The localisation turns the unit into an isomorphism. -/
theorem isIso_map_unit_app (X : A) : IsIso (L.map (adj.unit.app X)) :=
  isIso_of_comp_hom_eq_id (adj.counit.app (L.obj X)) (adj.left_triangle_components X)

variable [Abelian A] [Abelian B] [L.Additive]

/-- The localisation kills the kernel of the unit. -/
theorem isZero_obj_kernel_unit [R.Additive] [PreservesFiniteLimits L] (X : A) :
    IsZero ((L ⋙ R).obj ((kernel adj.unit).obj X)) := by
  refine R.map_isZero ?_
  have h := isIso_map_unit_app adj X
  have h₁ : L.map ((kernel.ι adj.unit).app X) = 0 := by
    rw [← cancel_mono (L.map (adj.unit.app X)), ← Functor.map_comp, kernel_condition_app,
      Functor.map_zero, zero_comp]
  rw [IsZero.iff_id_eq_zero, ← cancel_mono (L.map ((kernel.ι adj.unit).app X)), h₁, comp_zero,
    comp_zero]

/-- A map between local objects is zero if its composition with the unit is. -/
theorem eq_zero_of_unit_comp {X : A} {Y : B} (f : R.obj (L.obj X) ⟶ R.obj Y)
    (h : adj.unit.app X ≫ f = 0) : f = 0 := by
  have h₁ := isIso_map_unit_app adj X
  refine (adj.homEquiv _ _).symm.injective ?_
  have h₂ : L.map f = 0 := by
    rw [← cancel_epi (L.map (adj.unit.app X)), ← L.map_comp, h, L.map_zero, comp_zero]
  simp [Adjunction.homEquiv_counit, h₂]

/-- The unit at an injective object is an epimorphism if its kernel is injective too. -/
theorem epi_unit_app {X : A} (h : Injective X) (h' : Injective ((kernel adj.unit).obj X)) :
    Epi (adj.unit.app X) := by
  obtain ⟨Q, e, m, s, he, hf, hs⟩ :=
    exists_epi_comp_split (kernel_condition_app adj.unit X) (isLimitKernelApp adj.unit X) h' h
  have h₀ : 𝟙 _ - s ≫ m = 0 := eq_zero_of_unit_comp adj _ (by
    rw [← hf, Category.assoc, Preadditive.comp_sub, reassoc_of% hs, Category.comp_id, sub_self,
      comp_zero])
  have : Epi m := (SplitEpi.mk s (sub_eq_zero.1 h₀).symm).epi
  exact hf ▸ epi_comp e m

end Unit

section Localisation

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B] [HasDerivedCategory A]
  [EnoughInjectives A] {L : A ⥤ B} {R : B ⥤ A} (adj : L ⊣ R) [IsIso adj.counit] [L.Additive]
  [R.Additive] [PreservesFiniteLimits L]

/-- The kernel of the unit of a localisation of abelian categories and the localisation have derived
functors that form a localisation, if both can be derived on each other's values. -/
theorem isLocalisation_unit (h : ∀ X, Injective X → Epi (adj.unit.app X))
    (h₁ : ∀ K : HomotopyCategory.Plus A, (∀ n, Injective (K.obj.as.X n)) →
      IsIso ((kernel adj.unit).rightDerivedFunctorPlusUnit.app
        ((L ⋙ R).mapHomotopyCategoryPlus.obj K)))
    (h₂ : ∀ K : HomotopyCategory.Plus A, (∀ n, Injective (K.obj.as.X n)) →
      IsIso ((L ⋙ R).rightDerivedFunctorPlusUnit.app
        ((kernel adj.unit).mapHomotopyCategoryPlus.obj K))) :
    IsLocalisation (derivedMap (kernel.ι adj.unit) ≫ (rightDerivedIdIso A).hom)
      ((rightDerivedIdIso A).inv ≫ derivedMap adj.unit) :=
  isLocalisation_derivedMap _ _ (kernel_condition_app adj.unit)
    (fun X hX ↦ shortExact_kernel_app _ (h X hX)) h₁ h₂
    (fun X _ ↦ isZero_kernel_obj _ (isIso_unit_app_obj adj (L.obj X)))
    (fun X _ ↦ isZero_obj_kernel_unit adj X)

end Localisation

section Sheaves

open TopologicalSpace TopCat.Sheaf TopCat.Sheaf.Microlocal

universe u w

variable {R : Type u} [Ring R] {X : TopCat.{u}}
  [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} R) X)] (C : Closeds X)

/-- The derived functors of the map to the restriction to a closed subset and of its kernel form a
localisation. -/
theorem isLocalisation_closed :
    IsLocalisation (derivedMap (kernel.ι (cutClosedMap R C)) ≫ (rightDerivedIdIso _).hom)
      ((rightDerivedIdIso _).inv ≫ derivedMap (cutClosedMap R C)) := by
  have : IsIso (pullbackPushforwardAdjunction (ModuleCat.{u} R) (closedIncl C)).counit :=
    isIso_inducingCounit (isClosedEmbedding_closedIncl C).isInducing
  refine isLocalisation_unit (pullbackPushforwardAdjunction _ (closedIncl C))
    (fun X _ ↦ epi_cutClosedMap_app C X) (fun K _ ↦ ?_)
    fun K _ ↦ (cutClosed R C).isIso_rightDerivedUnit_of_exact _
  have hU : ∀ x, x ∈ C.compl ↔ x ∉ C := fun _ ↦ Iff.rfl
  have w : cutOpenMap R C.compl ≫ cutClosedMap R C = 0 :=
    NatTrans.ext (funext (cutOpenMap_cutClosedMap_app fun x hx ↦ (hU x).1 hx))
  have h := isIso_kernel_lift (cutClosedMap R C) _ w
    fun F ↦ ⟨(cutShortComplex_shortExact hU F).fIsKernel⟩
  let i := asIso (kernel.lift (cutClosedMap R C) _ w)
  have := preservesFiniteLimits_of_natIso i
  have := preservesFiniteColimits_of_natIso i
  exact (kernel (cutClosedMap R C)).isIso_rightDerivedUnit_of_exact _

/-- The derived functors of the map to the direct image from the complement of a closed subset and
of its kernel form a localisation. -/
theorem isLocalisation_open :
    IsLocalisation (derivedMap (kernel.ι (awayMap R C)) ≫ (rightDerivedIdIso _).hom)
      ((rightDerivedIdIso _).inv ≫ derivedMap (awayMap R C)) := by
  have : IsIso (pullbackPushforwardAdjunction (ModuleCat.{u} R) C.compl.inclusion').counit :=
    isIso_inducingCounit C.compl.isOpenEmbedding.isInducing
  have h₁ (F : TopCat.Sheaf (ModuleCat.{u} R) X) (_ : Injective F) :
      Injective ((kernel (awayMap R C)).obj F) :=
    Injective.of_iso ((kernelIsKernel _).conePointUniqueUpToIso (isLimitKernelApp (awayMap R C) F))
      (Injective.injective_of_adjoint (closedSectionsAdjunction C) F)
  have h₂ (F : TopCat.Sheaf (ModuleCat.{u} R) X) (_ : Injective F) :
      Injective ((pullback (ModuleCat.{u} R) C.compl.inclusion').obj F) :=
    Injective.injective_of_adjoint (extendByZeroAdjunction C.compl.isOpenEmbedding) F
  exact isLocalisation_unit (pullbackPushforwardAdjunction _ C.compl.inclusion')
    (fun F h ↦ epi_unit_app _ h (h₁ F h))
    (fun K h ↦ (kernel (awayMap R C)).isIso_rightDerivedUnit_of_injective fun n ↦
      (pullbackPushforwardAdjunction _ C.compl.inclusion').map_injective _ (h₂ _ (h n)))
    (fun K h ↦ (pullback (ModuleCat.{u} R) C.compl.inclusion' ⋙
      pushforward _ C.compl.inclusion').isIso_rightDerivedUnit_of_injective fun n ↦ h₁ _ (h n))

end Sheaves

end WebsterWilliamson
