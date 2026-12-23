import Canon.Lemmas.MicrolocalSheaf.Derived.Plus
import Canon.Lemmas.StatementNotions.WebsterWilliamson.DerivedSingle
import Canon.Lemmas.StatementNotions.WebsterWilliamson.OpenLocalisation
import Mathlib.CategoryTheory.Triangulated.Yoneda

/-!
# The closed part of a localisation

Let `E ⊣ L ⊣ R` be the extension by zero, the restriction and the direct image for an open part. The
restriction to the closed part is the cokernel of `E L ⟶ 𝟭`. It is left adjoint to the sections with
support in the closed part, the kernel of `𝟭 ⟶ R L`. This determines the maps in the derived
category from an object in degree zero to the derived sections with support in the closed part.

## Main definitions and results

* `WebsterWilliamson.closedAdjunction`: the adjunction.
* `WebsterWilliamson.bijective_single_comp`: the maps depend only on the restriction to the closed
  part.
* `WebsterWilliamson.bijective_comp_support`: an object that is supported in the closed part has the
  same maps to the sections with support as to all sections.
-/

open CategoryTheory Limits DerivedCategory

noncomputable section

namespace WebsterWilliamson

open StatementNotions.WebsterWilliamson

variable {A B : Type*} [Category* A] [Category* B] {E R : B ⥤ A} {L : A ⥤ B} (adj : E ⊣ L)
  (adj' : L ⊣ R) [Abelian A] [Abelian B]

section Hom

variable {X Y : A} {f : X ⟶ Y}

include adj' in
theorem comp_unit_eq_zero_iff [L.Additive] [R.Additive] :
    f ≫ adj'.unit.app Y = 0 ↔ L.map f = 0 := by
  have h : adj'.homEquiv _ _ (L.map f) = f ≫ adj'.unit.app Y := by
    rw [Adjunction.homEquiv_unit]
    exact (adj'.unit.naturality f).symm
  rw [← h, ← (adj'.homEquiv X (L.obj Y)).apply_eq_iff_eq (x := L.map f)]
  simp [Adjunction.homEquiv_unit]

include adj in
theorem counit_comp_eq_zero_iff [E.Additive] [L.Additive] :
    adj.counit.app X ≫ f = 0 ↔ L.map f = 0 := by
  have h : (adj.homEquiv _ _).symm (L.map f) = adj.counit.app X ≫ f := by
    rw [Adjunction.homEquiv_counit]
    exact adj.counit.naturality f
  rw [← h, ← (adj.homEquiv (L.obj X) Y).symm.apply_eq_iff_eq (x := L.map f)]
  simp [Adjunction.homEquiv_counit]

end Hom

section Adjunction

variable [E.Additive] [L.Additive] [R.Additive] (X Y : A)

/-- Maps from the restriction to the closed part are maps to the sections with support in it. -/
def closedHomEquiv :
    ((cokernel adj.counit).obj X ⟶ Y) ≃ (X ⟶ (kernel adj'.unit).obj Y) where
  toFun g := (isLimitKernelApp adj'.unit Y).lift (KernelFork.ofι ((cokernel.π adj.counit).app X ≫ g)
    ((comp_unit_eq_zero_iff adj').2 ((counit_comp_eq_zero_iff adj).1
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ g)
        (cokernel_condition_app adj.counit X)).trans zero_comp)))))
  invFun f := (isColimitCokernelApp adj.counit X).desc (CokernelCofork.ofπ
    (f ≫ (kernel.ι adj'.unit).app Y) ((counit_comp_eq_zero_iff adj).2
      ((comp_unit_eq_zero_iff adj').1 ((Category.assoc _ _ _).trans ((congrArg (f ≫ ·)
        (kernel_condition_app adj'.unit Y)).trans comp_zero)))))
  left_inv _ := Cofork.IsColimit.hom_ext (isColimitCokernelApp adj.counit X) <|
    ((isColimitCokernelApp adj.counit X).fac _ .one).trans
      ((isLimitKernelApp adj'.unit Y).fac _ .zero)
  right_inv _ := Fork.IsLimit.hom_ext (isLimitKernelApp adj'.unit Y) <|
    ((isLimitKernelApp adj'.unit Y).fac _ .zero).trans
      ((isColimitCokernelApp adj.counit X).fac _ .one)

variable {X Y} in
theorem closedHomEquiv_comp (g : (cokernel adj.counit).obj X ⟶ Y) :
    closedHomEquiv adj adj' X Y g ≫ (kernel.ι adj'.unit).app Y =
      (cokernel.π adj.counit).app X ≫ g :=
  (isLimitKernelApp adj'.unit Y).fac _ .zero

/-- The restriction to the closed part is left adjoint to the sections with support in it. -/
def closedAdjunction : cokernel adj.counit ⊣ kernel adj'.unit :=
  .mkOfHomEquiv
    { homEquiv := closedHomEquiv adj adj'
      homEquiv_naturality_left_symm {X' X Y} f g := by
        refine (Equiv.symm_apply_eq _).2 (Fork.IsLimit.hom_ext (isLimitKernelApp adj'.unit Y) ?_)
        have h := closedHomEquiv_comp adj adj' ((closedHomEquiv adj adj' X Y).symm g)
        have h' := closedHomEquiv_comp adj adj'
          ((cokernel adj.counit).map f ≫ (closedHomEquiv adj adj' X Y).symm g)
        have h'' := (cokernel.π adj.counit).naturality_assoc f
          ((closedHomEquiv adj adj' X Y).symm g)
        rw [Equiv.apply_symm_apply] at h
        exact (Category.assoc _ _ _).trans ((congrArg (f ≫ ·) h).trans (h''.trans h'.symm))
      homEquiv_naturality_right {X Y Y'} f g := by
        refine Fork.IsLimit.hom_ext (isLimitKernelApp adj'.unit Y') ?_
        have h := closedHomEquiv_comp adj adj' f
        have h' := (kernel.ι adj'.unit).naturality g
        refine (closedHomEquiv_comp adj adj' (f ≫ g)).trans ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ g) h.symm).trans ?_))
        exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h'.symm).trans
          (Category.assoc _ _ _).symm) }

end Adjunction

/-- Maps to the values of a right adjoint do not change along a map that the left adjoint inverts.
-/
theorem bijective_comp_of_isIso_map {C D : Type*} [Category* C] [Category* D] {G : C ⥤ D}
    {F : D ⥤ C} (adj : G ⊣ F) {X X' : C} {f : X ⟶ X'} (hf : IsIso (G.map f)) (Y : D) :
    Function.Bijective fun g : X' ⟶ F.obj Y ↦ f ≫ g := by
  have h : (fun g : X' ⟶ F.obj Y ↦ f ≫ g) =
      adj.homEquiv X Y ∘ (fun g ↦ G.map f ≫ g) ∘ (adj.homEquiv X' Y).symm := funext fun g ↦ by
    simp [Adjunction.homEquiv_naturality_left]
  rw [h]
  exact (adj.homEquiv X Y).bijective.comp
    (((asIso (G.map f)).homFromEquiv.symm.bijective).comp (adj.homEquiv X' Y).symm.bijective)

section Exact

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D] [HasDerivedCategory C]
  [HasDerivedCategory D] [EnoughInjectives C] (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]
  [PreservesFiniteColimits F]

/-- The right derived functor of an exact functor applies the functor to complexes. -/
def rightDerivedExactIso : F.rightDerivedFunctorPlus ≅ F.mapDerivedPlus :=
  have (K : HomotopyCategory.Plus C) := F.isIso_rightDerivedUnit_of_exact K
  have : IsIso F.rightDerivedFunctorPlusUnit := NatIso.isIso_of_isIso_app _
  let : Localization.Lifting Plus.Qh (HomotopyCategory.Plus.quasiIso C)
    (F.mapHomotopyCategoryPlus ⋙ Plus.Qh) F.rightDerivedFunctorPlus :=
      ⟨(asIso F.rightDerivedFunctorPlusUnit).symm⟩
  let : Localization.Lifting Plus.Qh (HomotopyCategory.Plus.quasiIso C)
    (F.mapHomotopyCategoryPlus ⋙ Plus.Qh) F.mapDerivedPlus := ⟨F.mapDerivedPlusFactors⟩
  Localization.liftNatIso Plus.Qh (HomotopyCategory.Plus.quasiIso C)
    (F.mapHomotopyCategoryPlus ⋙ Plus.Qh) (F.mapHomotopyCategoryPlus ⋙ Plus.Qh) _ _ (Iso.refl _)

/-- The right derived functor of an exact functor, on objects in degree zero. -/
def rightDerivedSingleIso :
    Plus.singleFunctor C 0 ⋙ F.rightDerivedFunctorPlus ≅ F ⋙ Plus.singleFunctor D 0 :=
  Functor.isoWhiskerLeft _ (rightDerivedExactIso F) ≪≫ singlePlusIso F

end Exact

section Derived

variable [E.Additive] [L.Additive] [∀ Y, Mono (adj.counit.app Y)] [IsIso adj'.counit]
  [HasDerivedCategory A] [EnoughInjectives A]

include adj' in
/-- The restriction to the closed part of a map between objects in degree zero. -/
theorem isIso_map_single {X X' : A} {f : X ⟶ X'} (hf : IsIso ((cokernel adj.counit).map f)) :
    IsIso ((cokernel adj.counit).rightDerivedFunctorPlus.map ((Plus.singleFunctor A 0).map f)) := by
  obtain ⟨_, _⟩ := exact_cokernel_counit adj adj'
  exact (NatIso.isIso_map_iff (rightDerivedSingleIso _) f).2
    (inferInstanceAs (IsIso ((Plus.singleFunctor A 0).map ((cokernel adj.counit).map f))))

include adj' in
/-- An object that is supported in the closed part, in degree zero, is its restriction to it. -/
theorem isIso_app_single {X : A} (hX : IsIso ((cokernel.π adj.counit).app X)) :
    IsIso (((rightDerivedIdIso A).inv ≫ derivedMap (cokernel.π adj.counit)).app
      ((Plus.singleFunctor A 0).obj X)) := by
  have := preservesFiniteLimits_extension adj adj'
  have := adj.leftAdjoint_preservesColimits
  have := adj.rightAdjoint_preservesLimits
  have := adj'.leftAdjoint_preservesColimits
  have : PreservesFiniteColimits (L ⋙ E) := comp_preservesFiniteColimits _ _
  have : PreservesFiniteLimits (L ⋙ E) := comp_preservesFiniteLimits _ _
  obtain ⟨δ, hδ⟩ := (isLocalisation_extension adj adj').1 ((Plus.singleFunctor A 0).obj X)
  refine (Pretriangulated.Triangle.isZero₁_iff_isIso₂ _ hδ).1 ?_
  have h : adj.counit.app X = 0 :=
    (cancel_mono _).1 ((cokernel_condition_app adj.counit X).trans zero_comp.symm)
  exact ((Plus.singleFunctor A 0).map_isZero (IsZero.of_mono_eq_zero (adj.counit.app X) h)).of_iso
    ((rightDerivedSingleIso (L ⋙ E)).app X)

variable [R.Additive]

/-- The maps from an object in degree zero to the derived sections with support in the closed part
depend only on the restriction of the object to the closed part. -/
theorem bijective_single_comp {X X' : A} {f : X ⟶ X'} (hf : IsIso ((cokernel adj.counit).map f))
    (Y : DerivedCategory.Plus A) (n : ℤ) :
    Function.Bijective fun g : (singleFunctor A 0).obj X' ⟶ (Plus.ι.obj
      ((kernel adj'.unit).rightDerivedFunctorPlus.obj Y))⟦n⟧ ↦ (singleFunctor A 0).map f ≫ g := by
  obtain ⟨_, _⟩ := exact_cokernel_counit adj adj'
  let _ := (kernel adj'.unit).rightDerivedPlusCommShift
  have h := bijective_comp_of_isIso_map (closedAdjunction adj adj').derivedPlus
    (f := (Plus.singleFunctor A 0).map f) ((NatIso.isIso_map_iff (singlePlusIso _) f).2
      (inferInstanceAs (IsIso ((Plus.singleFunctor A 0).map ((cokernel adj.counit).map f))))) (Y⟦n⟧)
  let e : (Plus.ι.obj ((kernel adj'.unit).rightDerivedFunctorPlus.obj Y))⟦n⟧ ≅
      Plus.ι.obj ((kernel adj'.unit).rightDerivedFunctorPlus.obj (Y⟦n⟧)) :=
    (Plus.ι.commShiftIso n).symm.app _ ≪≫
      Plus.ι.mapIso (((kernel adj'.unit).rightDerivedFunctorPlus.commShiftIso n).symm.app Y)
  let a (X : A) := ((TStructure.t (C := A)).plus.fullyFaithfulι.homEquiv
    (X := (Plus.singleFunctor A 0).obj X) (Y := (kernel adj'.unit).rightDerivedFunctorPlus.obj
      (Y⟦n⟧))).trans e.symm.homToEquiv
  refine (Function.Bijective.of_comp_iff _ (a X').bijective).1
    ((congrArg Function.Bijective (funext fun g ↦ ?_)).mp ((a X).bijective.comp h))
  exact (congrArg (· ≫ e.inv) (Plus.ι.map_comp _ _)).trans (Category.assoc _ _ _)

/-- An object that is supported in the closed part has no maps to a complex whose derived sections
with support in the closed part vanish. -/
theorem eq_zero_of_isZero_support {X : A} (hX : IsIso ((cokernel.π adj.counit).app X))
    {Y : DerivedCategory.Plus A} (hY : IsZero ((kernel adj'.unit).rightDerivedFunctorPlus.obj Y))
    (n : ℤ) (f : (singleFunctor A 0).obj X ⟶ (Plus.ι.obj Y)⟦n⟧) : f = 0 := by
  obtain ⟨_, _⟩ := exact_cokernel_counit adj adj'
  let _ := (kernel adj'.unit).rightDerivedPlusCommShift
  have hY' : IsZero ((kernel adj'.unit).rightDerivedFunctorPlus.obj (Y⟦n⟧)) :=
    ((shiftFunctor _ n).map_isZero hY).of_iso
      (((kernel adj'.unit).rightDerivedFunctorPlus.commShiftIso n).app Y)
  obtain ⟨g, hg⟩ : ∃ g : (Plus.singleFunctor A 0).obj X ⟶ Y⟦n⟧,
      Plus.ι.map g = f ≫ (Plus.ι.commShiftIso n).inv.app Y := Plus.ι.map_surjective _
  let u : (cokernel adj.counit).mapDerivedPlus.obj ((Plus.singleFunctor A 0).obj X) ≅
      (Plus.singleFunctor A 0).obj X :=
    (singlePlusIso _).app X ≪≫
      (Plus.singleFunctor A 0).mapIso (asIso ((cokernel.π adj.counit).app X)).symm
  have h : u.hom ≫ g = 0 :=
    ((closedAdjunction adj adj').derivedPlus.homEquiv _ _).injective (hY'.eq_of_tgt _ _)
  have h' : g = 0 := by rw [← cancel_epi u.hom, h, comp_zero]
  rw [h', Functor.map_zero] at hg
  exact (cancel_mono _).1 (hg.symm.trans zero_comp.symm)

/-- An object that is supported in the closed part has the same maps to the derived sections with
support in the closed part as to all sections. -/
theorem bijective_comp_support {X : A} (hX : IsIso ((cokernel.π adj.counit).app X))
    (Y : DerivedCategory.Plus A) (n : ℤ) :
    Function.Bijective fun g : (singleFunctor A 0).obj X ⟶ (Plus.ι.obj
      ((kernel adj'.unit).rightDerivedFunctorPlus.obj Y))⟦n⟧ ↦ g ≫ (Plus.ι.map
        ((derivedMap (kernel.ι adj'.unit) ≫ (rightDerivedIdIso A).hom).app Y))⟦n⟧' := by
  obtain ⟨h₁, h₂, -⟩ := isLocalisation_directImage adj adj'
  obtain ⟨δ, hδ⟩ := h₁ Y
  let G := preadditiveCoyoneda.obj (Opposite.op ((singleFunctor A 0).obj X))
  have : G.IsHomological := inferInstanceAs (preadditiveCoyoneda.obj _).IsHomological
  have h : G.homologicalKernel.trW (Plus.ι.map
      ((derivedMap (kernel.ι adj'.unit) ≫ (rightDerivedIdIso A).hom).app Y)) :=
    ObjectProperty.trW.mk _ (Plus.ι.map_distinguished _ hδ) fun n ↦ by
      rw [IsZero.iff_id_eq_zero]
      ext f
      exact eq_zero_of_isZero_support adj adj' hX (h₂ Y) n f
  have h' := (G.mem_homologicalKernel_trW_iff _).1 h n
  exact (ConcreteCategory.isIso_iff_bijective _).1 h'

end Derived

end WebsterWilliamson
