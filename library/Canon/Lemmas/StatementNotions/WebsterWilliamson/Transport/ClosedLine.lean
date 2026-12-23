import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Transport.Single
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.OpenLine
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.OpenUnits
import Canon.StatementNotions.WebsterWilliamson.WeilSheaf

/-!
# The origin of the affine line

On the affine line, the restriction of a constant sheaf to the origin has sections. No section of a
constant sheaf has its support in the origin.

## Main results

* `WebsterWilliamson.OpenLine.nontrivial_origin_hom`
* `WebsterWilliamson.OpenLine.subsingleton_origin_hom`
-/

open CategoryTheory DerivedCategory Limits FurtherNotions.WebsterWilliamson
  StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

section Closed

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] {E : B ⥤ A} {L : A ⥤ B} (adj : E ⊣ L)
  {X V : A}

/-- If the extension by zero from the open part has no sections, then the sections do not change
under the restriction to the closed part. -/
theorem injective_comp_cokernel_counit [Mono (adj.counit.app V)]
    (h : Subsingleton (X ⟶ E.obj (L.obj V))) :
    Function.Injective fun f : X ⟶ V ↦ f ≫ (cokernel.π adj.counit).app V := fun f g hfg ↦ by
  have h' : (f - g) ≫ (cokernel.π adj.counit).app V = 0 := by
    rw [Preadditive.sub_comp, sub_eq_zero]
    exact hfg
  let T : ShortComplex A := .mk _ _ (cokernel_condition_app adj.counit V)
  have hT : T.Exact := T.exact_of_g_is_cokernel (isColimitCokernelApp adj.counit V)
  have : Mono T.f := inferInstanceAs (Mono (adj.counit.app V))
  have hl := hT.lift_f (f - g) h'
  rw [← sub_eq_zero, ← hl, h.elim (hT.lift (f - g) h') 0, zero_comp]

/-- If sections are determined by their restriction to the open part, then the closed part has no
maps to the whole. -/
theorem subsingleton_cokernel_counit_hom [Abelian B] [E.Additive] [L.Additive]
    (h : Function.Injective fun f : X ⟶ V ↦ L.map f) :
    Subsingleton ((cokernel adj.counit).obj X ⟶ V) := by
  have : Epi ((cokernel.π adj.counit).app X) :=
    epi_of_isColimit_cofork (isColimitCokernelApp adj.counit X)
  refine subsingleton_of_forall_eq 0 fun f ↦ ?_
  rw [← cancel_epi ((cokernel.π adj.counit).app X), comp_zero]
  refine h ?_
  exact ((counit_comp_eq_zero_iff adj).1 (by rw [← Category.assoc, cokernel_condition_app,
    zero_comp])).trans (L.map_zero _ _).symm

end Closed

section Adjunction

variable {A C : Type*} [Category* A] [Category* C] [Abelian A] [Abelian C] [HasDerivedCategory A]
  [HasDerivedCategory C] [EnoughInjectives A] {ι : C ⥤ A} [ι.Full] [ι.Faithful] [ι.Additive]
  [PreservesFiniteLimits ι] [PreservesFiniteColimits ι] {P Q : A ⥤ C} [P.Additive] [Q.Additive]
  (adj : P ⊣ ι) (adj' : ι ⊣ Q) {T : A ⥤ A} [PreservesFiniteLimits T] (i : P ⋙ ι ≅ T) {X V : A}
  (h : Subsingleton (T.obj X ⟶ V)) (h' : Nontrivial (X ⟶ T.obj V))

include adj adj' i h h'

/-- The left adjoint and the right adjoint of the inclusion of the closed part are different, if
there is an object `X` with maps to the restriction of `V` to the closed part, such that the
restriction of `X` to the closed part has no maps to `V`. -/
theorem isEmpty_rightDerived_iso :
    IsEmpty (P.rightDerivedFunctorPlus ≅ Q.rightDerivedFunctorPlus) := by
  have := preservesFiniteLimits_of_natIso i.symm
  have := preservesFiniteLimits_of_reflects_of_preserves P ι
  have := adj.leftAdjoint_preservesColimits
  refine ⟨fun e ↦ ?_⟩
  let s := Plus.singleFunctor A 0
  let t := Plus.singleFunctor C 0
  have e₁ : (T.obj X ⟶ V) ≃ (t.obj (P.obj X) ⟶ Q.rightDerivedFunctorPlus.obj (s.obj V)) :=
    (((i.app X).homFromEquiv.symm.trans (Functor.FullyFaithful.ofFullyFaithful s).homEquiv).trans
      ((singlePlusIso ι).app (P.obj X)).homFromEquiv.symm).trans (adj'.derivedPlus.homEquiv _ _)
  have e₂ : (X ⟶ T.obj V) ≃ (t.obj (P.obj X) ⟶ P.rightDerivedFunctorPlus.obj (s.obj V)) :=
    (((i.app V).homToEquiv.symm.trans (adj.homEquiv X (P.obj V)).symm).trans
      (Functor.FullyFaithful.ofFullyFaithful t).homEquiv).trans
        ((rightDerivedSingleIso P).app V).symm.homToEquiv
  exact not_subsingleton _ (((e₂.trans (e.app _).homToEquiv).trans e₁.symm).subsingleton_congr.2 h)

/-- The derived functors of the two adjoints of the inclusion cannot be exchanged. -/
theorem isEmpty_derived_adjunction :
    IsEmpty (ι.mapDerivedPlus ⊣ P.rightDerivedFunctorPlus) ∧
      IsEmpty (Q.rightDerivedFunctorPlus ⊣ ι.mapDerivedPlus) := by
  have key := isEmpty_rightDerived_iso adj adj' i h h'
  have : EnoughInjectives C := .of_adjunction adj'
  have := preservesFiniteLimits_of_natIso i.symm
  have := preservesFiniteLimits_of_reflects_of_preserves P ι
  have := adj.leftAdjoint_preservesColimits
  exact ⟨⟨fun a ↦ key.false (a.rightAdjointUniq adj'.derivedPlus)⟩,
    ⟨fun a ↦ key.false (((adj.derivedPlus.ofNatIsoLeft (rightDerivedExactIso P).symm).ofNatIsoRight
      (rightDerivedExactIso ι)).leftAdjointUniq a)⟩⟩

end Adjunction

namespace OpenLine

open QuotientStack

variable (k : Type) [Field k] [Fintype k] {R : Type} [CommRing R] {M : ℕᵒᵖ ⥤ ModuleCat.{0} R}
  (θ : Aut M) (m : ℕ)

variable (R) in
/-- The restriction of Weil sheaves to the origin: the quotient by the extension by zero from the
affine line without the origin. -/
abbrev originPart : WeilSystem (baseLine k) k R ⥤ WeilSystem (baseLine k) k R :=
  cokernel (Adjunction.ofIsRightAdjoint (restriction k R)).counit

/-- The restriction of a constant sheaf to the origin has sections. -/
theorem nontrivial_origin_hom [Nontrivial (M.obj (.op m))] : Nontrivial
    (freeSystem k R m ⟶ (originPart k R).obj (Weil.constantSystem (baseLine k) k θ)) :=
  have := nontrivial_constant_hom (k := k) (θ := θ) (m := m)
  (injective_comp_cokernel_counit (Adjunction.ofIsRightAdjoint (restriction k R))
    (subsingleton_of_forall_eq 0 eq_zero_of_hom)).nontrivial

/-- No section of a constant sheaf has its support in the origin. -/
theorem subsingleton_origin_hom : Subsingleton
    ((originPart k R).obj (freeSystem k R m) ⟶ Weil.constantSystem (baseLine k) k θ) :=
  subsingleton_cokernel_counit_hom _ injective_restriction_map

/-- On the affine line, the restrictions `i^*` and `i^!` to the origin cannot be exchanged. -/
theorem isEmpty_derived_adjunction [Nontrivial R] {C : Type*} [Category* C] [Abelian C]
    [HasDerivedCategory C] {ι : C ⥤ WeilSystem (baseLine k) k R} [ι.Full] [ι.Faithful] [ι.Additive]
    [PreservesFiniteLimits ι] [PreservesFiniteColimits ι] {P Q : WeilSystem (baseLine k) k R ⥤ C}
    [P.Additive] [Q.Additive] (adj : P ⊣ ι) (adj' : ι ⊣ Q) (i : P ⋙ ι ≅ originPart k R) :
    IsEmpty (ι.mapDerivedPlus ⊣ P.rightDerivedFunctorPlus) ∧
      IsEmpty (Q.rightDerivedFunctorPlus ⊣ ι.mapDerivedPlus) := by
  let M : ℕᵒᵖ ⥤ ModuleCat.{0} R := (Functor.const _).obj (.of R R)
  have : Nontrivial (M.obj (.op 0)) := inferInstanceAs (Nontrivial R)
  have := (exact_cokernel_counit (.ofIsRightAdjoint (restriction k R)) (.ofIsLeftAdjoint _)).1
  exact WebsterWilliamson.isEmpty_derived_adjunction adj adj' i
    (subsingleton_origin_hom k (1 : Aut M) 0) (nontrivial_origin_hom k 1 0)

end OpenLine

end WebsterWilliamson
