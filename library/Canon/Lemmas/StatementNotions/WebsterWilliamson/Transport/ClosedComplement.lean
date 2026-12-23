import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.Derived
import Mathlib.CategoryTheory.Abelian.Subcategory

/-!
# The closed complement of a localisation

Let `L` be the restriction of sheaves to an open part. The sheaves on the closed complement are the
objects with zero image under `L`. Their inclusion has a left adjoint, the restriction to the closed
complement, and a right adjoint, the sections with support in it.

## Main definitions and results

* `StatementNotions.WebsterWilliamson.supportAdjunction`, `StatementNotions.WebsterWilliamson.complementAdjunction`
* `StatementNotions.WebsterWilliamson.nonempty_leftAdjoint_rightDerived_iso`,
  `StatementNotions.WebsterWilliamson.nonempty_rightAdjoint_rightDerived_iso`
-/

open CategoryTheory Limits WebsterWilliamson

noncomputable section

namespace StatementNotions.WebsterWilliamson

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B] (L : A ⥤ B)

instance [PreservesFiniteLimits L] : L.kernel.IsClosedUnderFiniteProducts where
  isClosedUnderLimitsOfShape J _ := ⟨fun X ⟨h⟩ ↦ by
    have := Fintype.ofFinite J
    refine (IsZero.iff_id_eq_zero _).2 ((isLimitOfPreserves L h.isLimit).hom_ext fun j ↦ ?_)
    exact (h.prop_diag_obj j).eq_of_tgt _ _⟩

section Exact

variable [PreservesFiniteLimits L] [PreservesFiniteColimits L]

instance : PreservesFiniteLimits L.kernel.ι :=
  have (X Y : L.kernel.FullSubcategory) (f : X ⟶ Y) := L.kernel.preservesKernels_ι f
  Functor.preservesFiniteLimits_of_preservesKernels _

instance : PreservesFiniteColimits L.kernel.ι :=
  have (X Y : L.kernel.FullSubcategory) (f : X ⟶ Y) := L.kernel.preservesCokernels_ι f
  Functor.preservesFiniteColimits_of_preservesCokernels _

end Exact

variable {L} [L.Additive]

section Right

variable {R : B ⥤ A} [R.Additive] (adj : L ⊣ R) [PreservesFiniteLimits L]

theorem kernel_kernel_unit (X : A) : L.kernel ((kernel adj.unit).obj X) := by
  have h : (kernel.ι adj.unit).app X ≫ adj.unit.app X = 0 := kernel_condition_app adj.unit X
  have h' : L.map ((kernel.ι adj.unit).app X) = 0 := (comp_unit_eq_zero_iff adj).1 h
  have : Mono ((kernel.ι adj.unit).app X) := mono_of_isLimit_fork (isLimitKernelApp adj.unit X)
  exact IsZero.of_mono_eq_zero (L.map ((kernel.ι adj.unit).app X)) h'

/-- The inclusion of the sheaves on the closed complement is left adjoint to the sections with
support in it. -/
def supportAdjunction :
    L.kernel.ι ⊣ L.kernel.lift (kernel adj.unit) (kernel_kernel_unit adj) :=
  .mkOfHomEquiv
    { homEquiv K X :=
        { toFun f := ObjectProperty.homMk ((isLimitKernelApp adj.unit X).lift (KernelFork.ofι f
            ((comp_unit_eq_zero_iff adj).2 (IsZero.eq_of_src K.property _ _))))
          invFun f := f.hom ≫ (kernel.ι adj.unit).app X
          left_inv f := (isLimitKernelApp adj.unit X).fac _ .zero
          right_inv f := ObjectProperty.hom_ext _ (Fork.IsLimit.hom_ext (isLimitKernelApp adj.unit X)
            ((isLimitKernelApp adj.unit X).fac _ .zero)) }
      homEquiv_naturality_left_symm f g := Category.assoc _ _ _
      homEquiv_naturality_right {K X Y} f g := by
        refine ObjectProperty.hom_ext _ (Fork.IsLimit.hom_ext (isLimitKernelApp adj.unit Y) ?_)
        refine ((isLimitKernelApp adj.unit Y).fac _ .zero).trans (Eq.symm ?_)
        refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
          ((kernel.ι adj.unit).naturality g)).trans ?_)
        exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ g)
          ((isLimitKernelApp adj.unit X).fac _ .zero)) }

end Right

section Left

variable {E : B ⥤ A} [E.Additive] (adj : E ⊣ L) [PreservesFiniteColimits L]

theorem kernel_cokernel_counit (X : A) : L.kernel ((cokernel adj.counit).obj X) := by
  have h : adj.counit.app X ≫ (cokernel.π adj.counit).app X = 0 :=
    cokernel_condition_app adj.counit X
  have h' : L.map ((cokernel.π adj.counit).app X) = 0 := (counit_comp_eq_zero_iff adj).1 h
  have : Epi ((cokernel.π adj.counit).app X) :=
    epi_of_isColimit_cofork (isColimitCokernelApp adj.counit X)
  exact IsZero.of_epi_eq_zero (L.map ((cokernel.π adj.counit).app X)) h'

/-- The restriction to the closed complement is left adjoint to the inclusion of the sheaves on it.
-/
def complementAdjunction :
    L.kernel.lift (cokernel adj.counit) (kernel_cokernel_counit adj) ⊣ L.kernel.ι :=
  .mkOfHomEquiv
    { homEquiv X K :=
        { toFun f := (cokernel.π adj.counit).app X ≫ f.hom
          invFun f := ObjectProperty.homMk ((isColimitCokernelApp adj.counit X).desc
            (CokernelCofork.ofπ f ((counit_comp_eq_zero_iff adj).2
              (IsZero.eq_of_tgt K.property _ _))))
          left_inv f := ObjectProperty.hom_ext _ (Cofork.IsColimit.hom_ext
            (isColimitCokernelApp adj.counit X) ((isColimitCokernelApp adj.counit X).fac _ .one))
          right_inv f := (isColimitCokernelApp adj.counit X).fac _ .one }
      homEquiv_naturality_left_symm {X Y K} f g := by
        refine ObjectProperty.hom_ext _ (Cofork.IsColimit.hom_ext
          (isColimitCokernelApp adj.counit X) ?_)
        refine ((isColimitCokernelApp adj.counit X).fac _ .one).trans (Eq.symm ?_)
        refine ((cokernel.π adj.counit).naturality_assoc f _).symm.trans (congrArg (f ≫ ·) ?_)
        exact (isColimitCokernelApp adj.counit Y).fac _ .one
      homEquiv_naturality_right f g := (Category.assoc _ _ _).symm }

end Left

section Derived

variable [PreservesFiniteLimits L] [PreservesFiniteColimits L]

instance [L.IsLeftAdjoint] : L.kernel.ι.IsLeftAdjoint :=
  have := (Adjunction.ofIsLeftAdjoint L).right_adjoint_additive
  (supportAdjunction (.ofIsLeftAdjoint L)).isLeftAdjoint

instance [L.IsRightAdjoint] : L.kernel.ι.IsRightAdjoint :=
  have := (Adjunction.ofIsRightAdjoint L).left_adjoint_additive
  (complementAdjunction (.ofIsRightAdjoint L)).isRightAdjoint

instance [L.IsLeftAdjoint] [EnoughInjectives A] : EnoughInjectives L.kernel.FullSubcategory :=
  .of_adjunction (.ofIsLeftAdjoint L.kernel.ι)

instance [L.IsLeftAdjoint] : L.kernel.ι.rightAdjoint.Additive :=
  (Adjunction.ofIsLeftAdjoint L.kernel.ι).right_adjoint_additive

instance [L.IsRightAdjoint] : L.kernel.ι.leftAdjoint.Additive :=
  (Adjunction.ofIsRightAdjoint L.kernel.ι).left_adjoint_additive

variable [EnoughInjectives A] [HasDerivedCategory A] [HasDerivedCategory L.kernel.FullSubcategory]

/-- The direct image of a derived functor to the sheaves on the closed complement. -/
theorem nonempty_rightDerived_kernel_iso [L.IsLeftAdjoint] {G : A ⥤ L.kernel.FullSubcategory}
    {G' : A ⥤ A} [G.Additive] [G'.Additive] [PreservesFiniteLimits G'] (e : G ⋙ L.kernel.ι ≅ G') :
    Nonempty (G.rightDerivedFunctorPlus ⋙ L.kernel.ι.mapDerivedPlus ≅
      G'.rightDerivedFunctorPlus) :=
  (nonempty_rightDerived_mapDerivedPlus_iso (T := 𝟭 A) e fun _ _ ↦ ‹_›).map fun i ↦
    i ≪≫ Functor.isoWhiskerRight (Functor.mapDerivedPlusId A) G'.rightDerivedFunctorPlus

/-- The derived sections with support in the closed complement are the derived kernel of the unit. -/
theorem nonempty_rightAdjoint_rightDerived_iso [L.IsLeftAdjoint] {R : B ⥤ A} [R.Additive]
    (adj : L ⊣ R) :
    Nonempty (L.kernel.ι.rightAdjoint.rightDerivedFunctorPlus ⋙ L.kernel.ι.mapDerivedPlus ≅
      (kernel adj.unit).rightDerivedFunctorPlus) := by
  let e : L.kernel.ι.rightAdjoint ⋙ L.kernel.ι ≅ kernel adj.unit :=
    Functor.isoWhiskerRight
      ((Adjunction.ofIsLeftAdjoint L.kernel.ι).rightAdjointUniq (supportAdjunction adj)) L.kernel.ι
  have := (Adjunction.ofIsLeftAdjoint L.kernel.ι).rightAdjoint_preservesLimits
  have := preservesFiniteLimits_of_natIso e
  exact nonempty_rightDerived_kernel_iso e

/-- The restriction of complexes to the closed complement is the derived cokernel of the counit. -/
theorem nonempty_leftAdjoint_rightDerived_iso [L.IsLeftAdjoint] [L.IsRightAdjoint] {E : B ⥤ A}
    [E.Additive] (adj : E ⊣ L) [PreservesFiniteLimits (cokernel adj.counit)] :
    Nonempty (L.kernel.ι.leftAdjoint.rightDerivedFunctorPlus ⋙ L.kernel.ι.mapDerivedPlus ≅
      (cokernel adj.counit).rightDerivedFunctorPlus) :=
  nonempty_rightDerived_kernel_iso (Functor.isoWhiskerRight
    ((Adjunction.ofIsRightAdjoint L.kernel.ι).leftAdjointUniq (complementAdjunction adj)) L.kernel.ι)

end Derived

end StatementNotions.WebsterWilliamson
