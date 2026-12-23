import Canon.Lemmas.StatementNotions.WebsterWilliamson.LetterLocalisation
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.Algebra.Homology.ShortComplex.SnakeLemma

/-!
# The localisations of an open part

Let `E ⊣ L ⊣ R` be the extension by zero, the restriction and the direct image for an open part. If
`E` is exact and `E L ⟶ 𝟭` is a monomorphism, both `R L` and `E L` have derived functors that belong
to a localisation of the derived category.

## Main results

* `WebsterWilliamson.isLocalisation_directImage`: the localisation with the quotient `R L`.
* `WebsterWilliamson.isLocalisation_extension`: the localisation with the subobject `E L`.
-/

open CategoryTheory Limits DerivedCategory

noncomputable section

namespace WebsterWilliamson

open StatementNotions.WebsterWilliamson

section Cokernel

variable {A B : Type*} [Category* A] [Category* B] [Abelian B] {F G : A ⥤ B} (η : F ⟶ G)

/-- The projection to the cokernel composes to zero, at every object. -/
theorem cokernel_condition_app (X : A) : η.app X ≫ (cokernel.π η).app X = 0 :=
  (NatTrans.comp_app _ _ X).symm.trans (congrArg (NatTrans.app · X) (cokernel.condition η))

/-- The cokernel of a natural transformation, at an object, is the cokernel of its component. -/
def isColimitCokernelApp (X : A) :
    IsColimit (CokernelCofork.ofπ ((cokernel.π η).app X) (cokernel_condition_app η X)) :=
  isColimitCoforkMapOfIsColimit' ((evaluation A B).obj X) (cokernel.condition η)
    (cokernelIsCokernel η)

instance additive_cokernel [Preadditive A] [F.Additive] [G.Additive] : (cokernel η).Additive where
  map_add {X Y f g} := by
    rw [← cancel_epi ((cokernel.π η).app X), Preadditive.comp_add, ← NatTrans.naturality,
      ← NatTrans.naturality, ← NatTrans.naturality, G.map_add, Preadditive.add_comp]

variable [Abelian A] [F.Additive] [G.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G] [∀ X, Mono (η.app X)]

/-- The cokernel of a monomorphism of exact functors preserves short exact sequences. -/
theorem shortExact_map_cokernel {S : ShortComplex A} (hS : S.ShortExact) :
    (S.map (cokernel η)).ShortExact := by
  let T : ShortComplex.SnakeInput B :=
    { L₀ := kernel (S.mapNatTrans η)
      L₁ := S.map F
      L₂ := S.map G
      L₃ := S.map (cokernel η)
      v₀₁ := kernel.ι _
      v₁₂ := S.mapNatTrans η
      v₂₃ := S.mapNatTrans (cokernel.π η)
      w₀₂ := kernel.condition _
      w₁₃ := by ext <;> exact cokernel_condition_app η _
      h₀ := kernelIsKernel _
      h₃ := ShortComplex.isColimitOfIsColimitπ _
        ((CokernelCofork.isColimitMapCoconeEquiv _ _).symm (isColimitCokernelApp η S.X₁))
        ((CokernelCofork.isColimitMapCoconeEquiv _ _).symm (isColimitCokernelApp η S.X₂))
        ((CokernelCofork.isColimitMapCoconeEquiv _ _).symm (isColimitCokernelApp η S.X₃))
      L₁_exact := (hS.map_of_exact F).exact
      epi_L₁_g := (hS.map_of_exact F).epi_g
      L₂_exact := (hS.map_of_exact G).exact
      mono_L₂_f := (hS.map_of_exact G).mono_f }
  have h : IsZero T.L₀.X₃ := by
    have : Mono T.v₀₁.τ₃ := mono_of_isLimit_fork T.h₀τ₃
    have : Mono T.v₁₂.τ₃ := inferInstanceAs (Mono (η.app S.X₃))
    rw [IsZero.iff_id_eq_zero, ← cancel_mono T.v₀₁.τ₃, ← cancel_mono T.v₁₂.τ₃]
    simp
  have : Epi T.L₂.g := (hS.map_of_exact G).epi_g
  exact
    { exact := T.L₃_exact
      mono_f := (T.L₂'.exact_iff_mono (h.eq_of_src _ _)).1 T.L₂'_exact
      epi_g := T.epi_L₃_g }

/-- The cokernel of a monomorphism of exact functors is exact. -/
theorem exact_cokernel :
    PreservesFiniteLimits (cokernel η) ∧ PreservesFiniteColimits (cokernel η) :=
  ((cokernel η).exact_tfae.out 0 3).1 fun _ ↦ shortExact_map_cokernel η

end Cokernel

/-- The kernel of a morphism with a section is injective if the source is. -/
theorem injective_of_isKernel {C : Type*} [Category* C] [Preadditive C] {K X Y : C} {i : K ⟶ X}
    {f : X ⟶ Y} {w : i ≫ f = 0} (h : IsLimit (KernelFork.ofι i w)) {s : Y ⟶ X} (hs : s ≫ f = 𝟙 Y)
    (hX : Injective X) : Injective K := by
  obtain ⟨r, hr⟩ := KernelFork.IsLimit.lift' h (𝟙 X - f ≫ s) (by simp [Preadditive.sub_comp, hs])
  have : Mono i := mono_of_isLimit_fork h
  have hr' : i ≫ r = 𝟙 K := by
    rw [← cancel_mono i, Category.assoc]
    refine (congrArg (i ≫ ·) hr).trans ?_
    simp [Preadditive.comp_sub, reassoc_of% w]
  exact Retract.injective ⟨i, r, hr'⟩

variable {A B : Type*} [Category* A] [Category* B] {E R : B ⥤ A} {L : A ⥤ B} (adj : E ⊣ L)
  (adj' : L ⊣ R) [∀ Y, Mono (adj.counit.app Y)]

include adj adj'

/-- The unit of the direct image has a section at every injective object. -/
theorem exists_section_unit {X : A} (hX : Injective X) : ∃ s, s ≫ adj'.unit.app X = 𝟙 _ := by
  let Y := R.obj (L.obj X)
  let f : L.obj Y ⟶ L.obj X := adj'.counit.app (L.obj X)
  let g : Y ⟶ X := Injective.factorThru ((adj.homEquiv _ _).symm f) (adj.counit.app Y)
  have hg : adj.counit.app Y ≫ g = (adj.homEquiv _ _).symm f := Injective.comp_factorThru _ _
  have hg' : L.map g = f := by
    apply (adj.homEquiv _ _).symm.injective
    rw [← hg, Adjunction.homEquiv_counit]
    exact adj.counit.naturality g
  refine ⟨g, (adj'.homEquiv _ _).symm.injective ?_⟩
  rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit]
  simp [hg', f, Y]

variable [Abelian A] [Abelian B] [IsIso adj'.counit]

/-- The extension by zero is exact. -/
theorem preservesFiniteLimits_extension [E.Additive] : PreservesFiniteLimits E := by
  let ν : E ⟶ R := Functor.whiskerRight (inv adj'.counit) E ≫ Functor.whiskerLeft R adj.counit
  have hν (Y : B) : Mono (ν.app Y) := by
    have : Mono (adj.counit.app (R.obj Y)) := inferInstance
    exact mono_comp (E.map ((inv adj'.counit).app Y)) (adj.counit.app (R.obj Y))
  have := adj.leftAdjoint_preservesColimits
  have := adj'.rightAdjoint_preservesLimits
  suffices h : PreservesFiniteLimits E ∧ PreservesFiniteColimits E from h.1
  refine (E.exact_tfae.out 0 3).1 fun S hS ↦ ?_
  have h := E.preservesFiniteColimits_iff_forall_exact_map_and_epi.1 inferInstance S hS
  have := hS.mono_f
  have hf : Mono (E.map S.f ≫ ν.app S.X₂) := by
    rw [ν.naturality]
    infer_instance
  exact
    { exact := h.1
      mono_f := mono_of_mono (E.map S.f) (ν.app S.X₂)
      epi_g := h.2 }

variable [E.Additive] [L.Additive]

/-- The restriction to the closed part, the cokernel of `E L ⟶ 𝟭`, is exact. -/
theorem exact_cokernel_counit :
    PreservesFiniteLimits (cokernel adj.counit) ∧
      PreservesFiniteColimits (cokernel adj.counit) := by
  have := preservesFiniteLimits_extension adj adj'
  have := adj.leftAdjoint_preservesColimits
  have := adj.rightAdjoint_preservesLimits
  have := adj'.leftAdjoint_preservesColimits
  have : PreservesFiniteColimits (L ⋙ E) := comp_preservesFiniteColimits _ _
  have : PreservesFiniteLimits (L ⋙ E) := comp_preservesFiniteLimits _ _
  exact exact_cokernel adj.counit

variable [HasDerivedCategory A] [EnoughInjectives A]

/-- The derived functor of the direct image of the restriction belongs to a localisation. -/
theorem isLocalisation_directImage [R.Additive] :
    IsLocalisation (derivedMap (kernel.ι adj'.unit) ≫ (rightDerivedIdIso A).hom)
      ((rightDerivedIdIso A).inv ≫ derivedMap adj'.unit) := by
  have := preservesFiniteLimits_extension adj adj'
  have := adj.rightAdjoint_preservesLimits
  have h₁ (X : A) (hX : Injective X) : Injective ((kernel adj'.unit).obj X) := by
    obtain ⟨s, hs⟩ := exists_section_unit adj adj' hX
    exact injective_of_isKernel (isLimitKernelApp adj'.unit X) hs hX
  have h₂ (X : A) (hX : Injective X) : Injective ((L ⋙ R).obj X) :=
    have := Injective.injective_of_adjoint adj X
    Injective.injective_of_adjoint adj' (L.obj X)
  refine isLocalisation_unit adj' (fun X hX ↦ ?_)
    (fun K hK ↦ (kernel adj'.unit).isIso_rightDerivedUnit_of_injective fun n ↦ h₂ _ (hK n))
    fun K hK ↦ (L ⋙ R).isIso_rightDerivedUnit_of_injective fun n ↦ h₁ _ (hK n)
  obtain ⟨s, hs⟩ := exists_section_unit adj adj' hX
  exact (SplitEpi.mk s hs).epi

/-- The derived functor of the extension by zero of the restriction belongs to a localisation. -/
theorem isLocalisation_extension :
    IsLocalisation (derivedMap adj.counit ≫ (rightDerivedIdIso A).hom)
      ((rightDerivedIdIso A).inv ≫ derivedMap (cokernel.π adj.counit)) := by
  have := preservesFiniteLimits_extension adj adj'
  have := adj.leftAdjoint_preservesColimits
  have := adj.rightAdjoint_preservesLimits
  have := adj'.leftAdjoint_preservesColimits
  have : IsIso adj.unit :=
    (Adjunction.Triple.mk adj adj').isIso_unit_iff_isIso_counit.2 inferInstance
  have : PreservesFiniteColimits (L ⋙ E) := comp_preservesFiniteColimits _ _
  have : PreservesFiniteLimits (L ⋙ E) := comp_preservesFiniteLimits _ _
  obtain ⟨_, _⟩ := exact_cokernel_counit adj adj'
  have hπ (X : A) : Epi ((cokernel.π adj.counit).app X) :=
    epi_of_isColimit_cofork (isColimitCokernelApp adj.counit X)
  refine isLocalisation_derivedMap _ _ (cokernel_condition_app adj.counit)
    (fun X _ ↦ ⟨ShortComplex.exact_of_g_is_cokernel _ (isColimitCokernelApp adj.counit X)⟩)
    (fun K _ ↦ (L ⋙ E).isIso_rightDerivedUnit_of_exact _)
    (fun K _ ↦ (cokernel adj.counit).isIso_rightDerivedUnit_of_exact _)
    (fun X _ ↦ E.map_isZero ?_) fun X _ ↦ ?_
  · have h : IsIso (L.map (adj.counit.app X)) :=
      isIso_of_hom_comp_eq_id (adj.unit.app (L.obj X)) (adj.right_triangle_components X)
    have h₀ : L.map ((cokernel.π adj.counit).app X) = 0 := by
      rw [← cancel_epi (L.map (adj.counit.app X)), ← L.map_comp, cokernel_condition_app, L.map_zero,
        comp_zero]
    exact IsZero.of_epi_eq_zero _ h₀
  · have h : IsIso (adj.counit.app (E.obj (L.obj X))) :=
      isIso_of_hom_comp_eq_id (E.map (adj.unit.app (L.obj X))) (adj.left_triangle_components _)
    have h₀ : (cokernel.π adj.counit).app (E.obj (L.obj X)) = 0 := by
      rw [← cancel_epi (adj.counit.app (E.obj (L.obj X))), cokernel_condition_app, comp_zero]
    exact IsZero.of_epi_eq_zero _ h₀

end WebsterWilliamson
