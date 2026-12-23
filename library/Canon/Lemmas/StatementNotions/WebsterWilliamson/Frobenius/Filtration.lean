import Canon.Lemmas.StatementNotions.WebsterWilliamson.DerivedSquare
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Frobenius.Basic
import Canon.Lemmas.StatementNotions.WebsterWilliamson.WordFiltration

/-!
# The filtration of an extension of sheaves with Frobenius maps

The localisation triangles filter the extensions of complexes of sheaves with Frobenius maps, and
the complex of the graded pieces is the one that is built letter by letter.

## Main results

* `WebsterWilliamson.FrobeniusSheaf.isLocalisation_restriction`: the localisation triangles.
* `WebsterWilliamson.FrobeniusSheaf.isGradedComplex_localComplex`: the filtration.
-/

open CategoryTheory Limits TopologicalSpace TopCat.Sheaf.Microlocal
open StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

section Forget

variable {A' A : Type*} [Category* A'] [Category* A] [Abelian A'] [Abelian A] (U : A' ⥤ A)
  [HasDerivedCategory A'] [HasDerivedCategory A] [PreservesFiniteLimits U]
  [PreservesFiniteColimits U] [U.Additive] [U.ReflectsIsomorphisms]

/-- A complex vanishes in the derived category if its image under a conservative exact functor
does. -/
theorem isZero_of_mapDerivedPlus {E : DerivedCategory.Plus A'}
    (h : IsZero (U.mapDerivedPlus.obj E)) : IsZero E := by
  have h₀ : IsIso (0 : E ⟶ E) := by
    rw [DerivedCategory.Plus.isIso_iff]
    intro n
    have h₁ : IsZero (U.obj ((DerivedCategory.Plus.homologyFunctor A' n).obj E)) :=
      ((DerivedCategory.Plus.homologyFunctor A n).map_isZero h).of_iso
        ((U.mapDerivedPlusHomologyIso n).app E).symm
    have : IsIso (U.map ((DerivedCategory.Plus.homologyFunctor A' n).map (0 : E ⟶ E))) :=
      ⟨0, h₁.eq_of_src _ _, h₁.eq_of_src _ _⟩
    exact isIso_of_reflects_iso _ U
  rw [IsZero.iff_id_eq_zero, ← IsIso.hom_inv_id (0 : E ⟶ E), zero_comp]

variable [EnoughInjectives A'] [EnoughInjectives A] [U.PreservesInjectiveObjects] {N' G' : A' ⥤ A'}
  [N'.Additive] [G'.Additive] {N G : A ⥤ A} [N.Additive] [G.Additive]

/-- Additive functors with maps `N' ⟶ 𝟭 ⟶ G'` have derived functors that form a localisation if the
sequence is short exact on injective objects and `N'` and `G'` lie over functors with this
property. -/
theorem isLocalisation_of_forget (ν : N' ⟶ 𝟭 A') (ρ : 𝟭 A' ⟶ G')
    (w : ∀ X, ν.app X ≫ ρ.app X = 0)
    (h : ∀ X, Injective X → (ShortComplex.mk (ν.app X) (ρ.app X) (w X)).ShortExact)
    (i : N' ⋙ U ≅ U ⋙ N) (j : G' ⋙ U ≅ U ⋙ G)
    {τ : N.rightDerivedFunctorPlus ⟶ 𝟭 _} {η : 𝟭 _ ⟶ G.rightDerivedFunctorPlus}
    (hl : IsLocalisation τ η) :
    IsLocalisation (derivedMap ν ≫ (rightDerivedIdIso A').hom)
      ((rightDerivedIdIso A').inv ≫ derivedMap ρ) := by
  refine ⟨fun E ↦ ?_, fun E ↦ isZero_of_mapDerivedPlus U ?_, fun E ↦ isZero_of_mapDerivedPlus U ?_⟩
  · obtain ⟨δ, hδ⟩ := exists_triangle_derivedMap ν ρ w h E
    exact ⟨δ, distTriang_of_iso ((rightDerivedIdIso A').app E).symm hδ⟩
  · exact (hl.2.1 (U.mapDerivedPlus.obj E)).of_iso
      ((derivedSquareIso U U i).app (G'.rightDerivedFunctorPlus.obj E) ≪≫
        N.rightDerivedFunctorPlus.mapIso ((derivedSquareIso U U j).app E))
  · exact (hl.2.2 (U.mapDerivedPlus.obj E)).of_iso
      ((derivedSquareIso U U j).app (N'.rightDerivedFunctorPlus.obj E) ≪≫
        G.rightDerivedFunctorPlus.mapIso ((derivedSquareIso U U i).app E))

end Forget

namespace FrobeniusSheaf

attribute [local instance] StatementNotions.EndofunctorCoalgebra.abelian
  StatementNotions.EndofunctorCoalgebra.enoughInjectives HasDerivedCategory.standard

variable {X : TopCat.{0}} {φ : X ⟶ X}

variable (φ) in
/-- The sheaf under an injective sheaf with a Frobenius map is injective. -/
theorem preservesInjectiveObjects_forget :
    (Endofunctor.Coalgebra.forget
      (TopCat.Sheaf.pushforward (ModuleCat.{0} ℂ) φ)).PreservesInjectiveObjects where
  injective_obj {V} _ :=
    have := Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
      (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} ℂ) φ)
    StatementNotions.EndofunctorCoalgebra.injective_forget V

/-- The kernel of the map to the restriction to an invariant subset lies over the kernel for sheaves
without Frobenius maps. -/
theorem exists_kernel_restriction_iso (S : {S : Set X // φ ⁻¹' S = S}) :
    ∃ i : kernel (restriction S) ⋙ Endofunctor.Coalgebra.forget _ ≅
        Endofunctor.Coalgebra.forget _ ⋙ kernel (WebsterWilliamson.restriction S.1),
      i.hom ≫ Functor.whiskerLeft _ (kernel.ι (WebsterWilliamson.restriction S.1)) =
        Functor.whiskerRight (kernel.ι (restriction S)) _ := by
  let U := Endofunctor.Coalgebra.forget (TopCat.Sheaf.pushforward (ModuleCat.{0} ℂ) φ)
  let η : U ⟶ U ⋙ WebsterWilliamson.restrict S.1 :=
    Functor.whiskerLeft U (WebsterWilliamson.restriction S.1)
  have w₁ : Functor.whiskerRight (kernel.ι (restriction S)) U ≫ η = 0 :=
    NatTrans.ext (funext fun V ↦ congrArg U.map (kernel_condition_app (restriction S) V))
  have w₂ : Functor.whiskerLeft U (kernel.ι (WebsterWilliamson.restriction S.1)) ≫ η = 0 :=
    NatTrans.ext (funext fun V ↦ kernel_condition_app (WebsterWilliamson.restriction S.1) V.V)
  have h₁ := isIso_kernel_lift η _ w₁ fun V ↦
    ⟨isLimitForkMapOfIsLimit' U _ (isLimitKernelApp (restriction S) V)⟩
  have h₂ := isIso_kernel_lift η _ w₂ fun V ↦
    ⟨isLimitKernelApp (WebsterWilliamson.restriction S.1) V.V⟩
  refine ⟨asIso (kernel.lift η _ w₁) ≪≫ (asIso (kernel.lift η _ w₂)).symm, ?_⟩
  refine (Category.assoc _ _ _).trans ((congrArg (kernel.lift η _ w₁ ≫ ·) ?_).trans
    (kernel.lift_ι η _ w₁))
  exact (asIso (kernel.lift η _ w₂)).inv_comp_eq.2 (kernel.lift_ι η _ w₂).symm

/-- The derived functors of the map to the restriction to an invariant subset and of its kernel form
a localisation, if they do for sheaves without Frobenius maps. -/
theorem isLocalisation_restriction (S : {S : Set X // φ ⁻¹' S = S})
    (h : ∀ F : X.Sheaf (ModuleCat.{0} ℂ), Injective F →
      Epi ((WebsterWilliamson.restriction S.1).app F))
    (hl : IsLocalisation (derivedMap (kernel.ι (WebsterWilliamson.restriction S.1)) ≫
      (rightDerivedIdIso _).hom)
        ((rightDerivedIdIso _).inv ≫ derivedMap (WebsterWilliamson.restriction S.1))) :
    IsLocalisation (derivedMap (kernel.ι (restriction S)) ≫ (rightDerivedIdIso _).hom)
      ((rightDerivedIdIso _).inv ≫ derivedMap (restriction S)) := by
  have := preservesInjectiveObjects_forget φ
  obtain ⟨i, -⟩ := exists_kernel_restriction_iso S
  refine isLocalisation_of_forget (Endofunctor.Coalgebra.forget _) _ _
    (kernel_condition_app (restriction S)) (fun V hV ↦ shortExact_kernel_app _ ?_) i (Iso.refl _) hl
  exact (Endofunctor.Coalgebra.forget _).epi_of_epi_map
    (h V.V (Functor.injective_obj_of_injective (Endofunctor.Coalgebra.forget _) hV))

/-- The map from an injective sheaf to the direct image of its restriction to the complement of a
closed subset is an epimorphism. -/
theorem epi_restriction_compl (C : Closeds X) (F : X.Sheaf (ModuleCat.{0} ℂ)) (hF : Injective F) :
    Epi ((WebsterWilliamson.restriction (C : Set X)ᶜ).app F) := by
  have : IsIso (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} ℂ)
      C.compl.inclusion').counit :=
    isIso_inducingCounit C.compl.isOpenEmbedding.isInducing
  exact epi_unit_app (TopCat.Sheaf.pullbackPushforwardAdjunction _ C.compl.inclusion') hF
    (Injective.of_iso ((kernelIsKernel _).conePointUniqueUpToIso
      (isLimitKernelApp (awayMap ℂ C) F)) (Injective.injective_of_adjoint
        (closedSectionsAdjunction C) F))

/-- The complex that is built letter by letter consists of the graded pieces of a finite filtration
of the extension. -/
theorem isGradedComplex_localComplex (L : List (InvariantClosed φ × Bool))
    (E : DerivedCategory.Plus (FrobeniusSheaf φ)) :
    IsGradedComplex ((extension L).obj E) ((localComplex L).obj E) := by
  suffices IsFiltered (extension L) (localComplex L) from this.isGradedComplex E
  let _ (F : FrobeniusSheaf φ ⥤ FrobeniusSheaf φ) [F.Additive] := F.rightDerivedPlusCommShift
  have (F : FrobeniusSheaf φ ⥤ FrobeniusSheaf φ) [F.Additive] :=
    F.isTriangulated_rightDerivedFunctorPlus
  induction L with
  | nil => exact isFiltered_single
  | cons x L h =>
    obtain ⟨Z, _ | _⟩ := x
    · exact h.left (rightDerivedIdIso _) (derivedMap (restriction Z.toSet))
        (isLocalisation_restriction Z.toSet (fun F _ ↦ epi_cutClosedMap_app Z.1 F)
          (isLocalisation_closed Z.1))
    · exact h.right (rightDerivedIdIso _) (derivedMap (kernel.ι (restriction Z.compl)))
        (isLocalisation_restriction Z.compl (epi_restriction_compl Z.1) (isLocalisation_open Z.1))

end FrobeniusSheaf

end WebsterWilliamson
