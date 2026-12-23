import Canon.Lemmas.StatementNotions.WebsterWilliamson.ClosedAdjunction

/-!
# The derived extensions from an open part

Let `E ⊣ L ⊣ R` be the extension by zero, the restriction and the direct image for an open part. The
derived functor of `L R` is right adjoint to the one of `L E`, and each of the two does not change
if one of them is applied first.

## Main results

* `WebsterWilliamson.openExtensionAdjunction`
* `WebsterWilliamson.nonempty_openExtension_comp_iso`
-/

open CategoryTheory Limits DerivedCategory Pretriangulated

noncomputable section

namespace StatementNotions.WebsterWilliamson.IsLocalisation

variable {D : Type*} [Category* D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] {A C : D ⥤ D} {τ : A ⟶ 𝟭 D}
  {η : 𝟭 D ⟶ C} (h : IsLocalisation τ η) (W : D ⥤ D) [W.CommShift ℤ] [W.IsTriangulated]

include h

/-- A functor that kills the values of `C` does not change if `A` is applied first. -/
theorem nonempty_comp_iso_left (hW : ∀ X, IsZero (W.obj (C.obj X))) : Nonempty (A ⋙ W ≅ W) := by
  have (X : D) : IsIso ((Functor.whiskerRight τ W).app X) := by
    obtain ⟨δ, hδ⟩ := h.1 X
    exact (Triangle.isZero₃_iff_isIso₁ _ (W.map_distinguished _ hδ)).1 (hW X)
  have := NatIso.isIso_of_isIso_app (Functor.whiskerRight τ W)
  exact ⟨asIso (Functor.whiskerRight τ W) ≪≫ W.leftUnitor⟩

/-- A functor that kills the values of `A` does not change if `C` is applied first. -/
theorem nonempty_comp_iso_right (hW : ∀ X, IsZero (W.obj (A.obj X))) : Nonempty (C ⋙ W ≅ W) := by
  have (X : D) : IsIso ((Functor.whiskerRight η W).app X) := by
    obtain ⟨δ, hδ⟩ := h.1 X
    exact (Triangle.isZero₁_iff_isIso₂ _ (W.map_distinguished _ hδ)).1 (hW X)
  have := NatIso.isIso_of_isIso_app (Functor.whiskerRight η W)
  exact ⟨(asIso (Functor.whiskerRight η W)).symm ≪≫ W.leftUnitor⟩

end StatementNotions.WebsterWilliamson.IsLocalisation

namespace WebsterWilliamson

open StatementNotions.WebsterWilliamson

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B] {E R : B ⥤ A}
  {L : A ⥤ B} (adj : E ⊣ L) (adj' : L ⊣ R) [∀ Y, Mono (adj.counit.app Y)] [IsIso adj'.counit]
  [E.Additive]

include adj adj'

/-- The extension by zero of the restriction is exact. -/
theorem exact_comp_extension :
    PreservesFiniteLimits (L ⋙ E) ∧ PreservesFiniteColimits (L ⋙ E) := by
  have := preservesFiniteLimits_extension adj adj'
  have := adj.leftAdjoint_preservesColimits
  have := adj.rightAdjoint_preservesLimits
  have := adj'.leftAdjoint_preservesColimits
  exact ⟨comp_preservesFiniteLimits _ _, comp_preservesFiniteColimits _ _⟩

variable [L.Additive] [R.Additive] [HasDerivedCategory A] [EnoughInjectives A]

/-- The derived direct image is right adjoint to the extension by zero, after restriction. -/
def openExtensionAdjunction :
    (L ⋙ E).rightDerivedFunctorPlus ⊣ (L ⋙ R).rightDerivedFunctorPlus :=
  have := (exact_comp_extension adj adj').1
  have := (exact_comp_extension adj adj').2
  (adj'.comp adj).derivedPlus.ofNatIsoLeft (rightDerivedExactIso _).symm

/-- The extension by zero does not see the sections with support in the closed part. -/
theorem isZero_extension_support (X : DerivedCategory.Plus A) :
    IsZero ((L ⋙ E).rightDerivedFunctorPlus.obj
      ((kernel adj'.unit).rightDerivedFunctorPlus.obj X)) := by
  obtain ⟨_, _⟩ := exact_comp_extension adj adj'
  have := adj.rightAdjoint_preservesLimits
  refine isZero_rightDerived_comp (fun K _ ↦ (L ⋙ E).isIso_rightDerivedUnit_of_exact _)
    (fun X _ ↦ E.map_isZero ?_) X
  exact (L.map_isZero (isZero_obj_kernel_unit adj' X)).of_iso
    (asIso (adj'.counit.app (L.obj ((kernel adj'.unit).obj X)))).symm

/-- The derived direct image does not see the restriction to the closed part. -/
theorem isZero_directImage_closed (X : DerivedCategory.Plus A) :
    IsZero ((L ⋙ R).rightDerivedFunctorPlus.obj
      ((cokernel adj.counit).rightDerivedFunctorPlus.obj X)) := by
  have h := isLocalisation_extension adj adj'
  let Y := (cokernel adj.counit).rightDerivedFunctorPlus.obj X
  have key (Z : DerivedCategory.Plus A) (g : (L ⋙ E).rightDerivedFunctorPlus.obj Z ⟶ Y) :
      g = 0 := by
    have := h.isIso_left Z
    rw [← cancel_epi ((derivedMap adj.counit ≫ (rightDerivedIdIso A).hom).app
      ((L ⋙ E).rightDerivedFunctorPlus.obj Z)), comp_zero]
    refine ((derivedMap adj.counit ≫ (rightDerivedIdIso A).hom).naturality g).symm.trans ?_
    rw [(h.2.1 X).eq_of_tgt ((L ⋙ E).rightDerivedFunctorPlus.map g) 0, zero_comp]
  rw [IsZero.iff_id_eq_zero]
  exact ((openExtensionAdjunction adj adj').homEquiv _ _).symm.injective
    ((key _ _).trans (key _ _).symm)

/-- Each of the two extensions does not change if one of them is applied first. -/
theorem nonempty_openExtension_comp_iso :
    Nonempty ((L ⋙ E).rightDerivedFunctorPlus ⋙ (L ⋙ E).rightDerivedFunctorPlus ≅
        (L ⋙ E).rightDerivedFunctorPlus) ∧
      Nonempty ((L ⋙ E).rightDerivedFunctorPlus ⋙ (L ⋙ R).rightDerivedFunctorPlus ≅
        (L ⋙ R).rightDerivedFunctorPlus) ∧
      Nonempty ((L ⋙ R).rightDerivedFunctorPlus ⋙ (L ⋙ E).rightDerivedFunctorPlus ≅
        (L ⋙ E).rightDerivedFunctorPlus) ∧
      Nonempty ((L ⋙ R).rightDerivedFunctorPlus ⋙ (L ⋙ R).rightDerivedFunctorPlus ≅
        (L ⋙ R).rightDerivedFunctorPlus) := by
  let _ (G : A ⥤ A) [G.Additive] := G.rightDerivedPlusCommShift
  have (G : A ⥤ A) [G.Additive] := G.isTriangulated_rightDerivedFunctorPlus
  have h := isLocalisation_extension adj adj'
  have h' := isLocalisation_directImage adj adj'
  exact ⟨h.nonempty_comp_iso_left _ h.2.1,
    h.nonempty_comp_iso_left _ (isZero_directImage_closed adj adj'),
    h'.nonempty_comp_iso_right _ (isZero_extension_support adj adj'),
    h'.nonempty_comp_iso_right _ h'.2.2⟩

end WebsterWilliamson
