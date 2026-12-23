import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.FrobeniusStalk
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.OpenStalks
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.OpenUnits

/-!
# Exact sequences of stalks of Weil sheaves

A Weil sheaf has the same stalks as its extension by zero from an open substack at the points of the
open substack, and the same stalks as its restriction to the closed complement at the other points.
-/

open CategoryTheory Limits DerivedCategory StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

section

variable {A B C : Type*} [Category* A] [Category* B] [Category* C] [Abelian A] [Abelian C]
  {E : B ⥤ A} {L : A ⥤ B} (adj : E ⊣ L) [∀ Y, Mono (adj.counit.app Y)]

/-- An object is an extension of its restriction to the closed part by its restriction to the open
part. -/
theorem shortExact_counit (X : A) : (ShortComplex.mk (adj.counit.app X)
    ((cokernel.π adj.counit).app X) (cokernel_condition_app adj.counit X)).ShortExact where
  exact := ShortComplex.exact_of_g_is_cokernel _ (isColimitCokernelApp adj.counit X)
  mono_f := inferInstanceAs (Mono (adj.counit.app X))
  epi_g := epi_of_isColimit_cofork (isColimitCokernelApp adj.counit X)

variable (G : A ⥤ C) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G] {X : A}

/-- An exact functor that inverts the inclusion of the open part kills the closed part. -/
theorem isZero_map_cokernel (h : IsIso (G.map (adj.counit.app X))) :
    IsZero (G.obj ((cokernel adj.counit).obj X)) :=
  ((shortExact_counit adj X).map_of_exact G).isIso_f_iff.1 h

/-- An exact functor that kills the open part inverts the map to the closed part. -/
theorem isIso_map_cokernel_π (h : IsZero (G.obj (E.obj (L.obj X)))) :
    IsIso (G.map ((cokernel.π adj.counit).app X)) :=
  ((shortExact_counit adj X).map_of_exact G).isIso_g_iff.2 h

end

open QuotientStack Weil

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]

section

variable [Algebra.IsAlgebraic k F] {R : Type} [CommRing R]

/-- The stalks of the members of a Weil system. -/
def memberStalk (P : (lisseEtaleTopology S F).Point) (m : ℕᵒᵖ) :
    WeilSystem S F R ⥤ ModuleCat.{0} R :=
  forgetSystem S F R ⋙ (evaluation _ _).obj m ⋙ P.sheafFiber

instance (P : (lisseEtaleTopology S F).Point) (m : ℕᵒᵖ) :
    PreservesFiniteLimits (memberStalk (R := R) P m) := by
  let A := Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R)
  have h₁ : PreservesFiniteLimits (P.sheafFiber : A ⥤ ModuleCat.{0} R) := inferInstance
  have h₂ : PreservesFiniteLimits ((evaluation ℕᵒᵖ A).obj m) := inferInstance
  have h₃ : PreservesFiniteLimits (forgetSystem S F R) := inferInstance
  exact @comp_preservesFiniteLimits _ _ _ _ _ _ _ _ h₃
    (@comp_preservesFiniteLimits _ _ _ _ _ _ _ _ h₂ h₁)

instance (P : (lisseEtaleTopology S F).Point) (m : ℕᵒᵖ) :
    PreservesFiniteColimits (memberStalk (R := R) P m) := by
  let A := Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R)
  have h₁ : PreservesFiniteColimits (P.sheafFiber : A ⥤ ModuleCat.{0} R) := inferInstance
  have h₂ : PreservesFiniteColimits ((evaluation ℕᵒᵖ A).obj m) := inferInstance
  have h₃ : PreservesFiniteColimits (forgetSystem S F R) := inferInstance
  exact @comp_preservesFiniteColimits _ _ _ _ _ _ _ _ h₃
    (@comp_preservesFiniteColimits _ _ _ _ _ _ _ _ h₂ h₁)

instance (P : (lisseEtaleTopology S F).Point) (m : ℕᵒᵖ) : (memberStalk (R := R) P m).Additive :=
  Functor.additive_of_preserves_binary_products _

theorem isIso_systemStalk_map {P : (lisseEtaleTopology S F).Point} {n : ℕ}
    (f : frobeniusPoint^[n] P ≅ P) {V W : WeilSystem S F R} (g : V ⟶ W)
    (h : ∀ m, IsIso ((memberStalk P m).map g)) : IsIso ((systemStalk f).map g) := by
  have : IsIso ((Endofunctor.Algebra.forget _).map ((systemStalk f).map g)) :=
    @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ h
  exact isIso_of_reflects_iso _ (Endofunctor.Algebra.forget _)

end

variable [IsAlgClosure k F] {R : Type} [CommRing R] {P : GeometricPoint S F} {U : OpenPart S}

theorem isIso_memberStalk_counit (hP : P.point ∈ U.1 F) (V : WeilSystem S F R) (m : ℕᵒᵖ) :
    IsIso ((memberStalk P.toPoint m).map
      ((Adjunction.ofIsRightAdjoint (restriction F U R)).counit.app V)) := by
  let adj := Adjunction.ofIsRightAdjoint (restriction F U R)
  have : IsIso adj.unit := (Adjunction.Triple.mk adj
    (Adjunction.ofIsLeftAdjoint (restriction F U R))).isIso_unit_iff_isIso_counit.2 inferInstance
  have h : IsIso ((restriction F U R).map (adj.counit.app V)) :=
    isIso_of_hom_comp_eq_id (adj.unit.app _) (adj.right_triangle_components V)
  have : IsIso ((sheafRestriction F U R).map ((adj.counit.app V).hom.f.app m)) :=
    inferInstanceAs (IsIso ((forgetSystem _ F R ⋙ (evaluation _ _).obj m).map
      ((restriction F U R).map (adj.counit.app V))))
  exact isIso_sheafFiber_map hP ((adj.counit.app V).hom.f.app m)

theorem isZero_memberStalk_closed (hP : P.point ∈ U.1 F) (V : WeilSystem S F R) (m : ℕᵒᵖ) :
    IsZero ((memberStalk P.toPoint m).obj
      ((cokernel (Adjunction.ofIsRightAdjoint (restriction F U R)).counit).obj V)) :=
  isZero_map_cokernel _ _ (isIso_memberStalk_counit hP V m)

theorem isIso_memberStalk_cokernel_π (hP : P.point ∉ U.1 F) (V : WeilSystem S F R) (m : ℕᵒᵖ) :
    IsIso ((memberStalk P.toPoint m).map
      ((cokernel.π (Adjunction.ofIsRightAdjoint (restriction F U R)).counit).app V)) :=
  isIso_map_cokernel_π _ _ (isZero_sheafFiber_leftAdjoint hP _ m)

end WebsterWilliamson
