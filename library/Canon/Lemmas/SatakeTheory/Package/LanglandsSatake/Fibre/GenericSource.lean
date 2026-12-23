import Mathlib.RingTheory.LocalRing.Defs
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.FundamentalFamily
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Pinning.TransferPullbackStalk

/-!
# The classes of an object at a generic fibre

A fibre of the family of an object is the direct image by a closed immersion `s` of a pullback
along a smooth `π`. Classes of the object, pulled back and followed by a fundamental family of
`s`, are its classes there: a linear map.

## Main results

* `LanglandsSatake.exists_sourceClasses`
-/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory Limits Abelian DerivedGeometry ClassicalLanglands

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

attribute [local instance] sectionsAlgebra SheafOfModules.hasExt

section Abstract

universe t u₁ u₂ u₃ v₁ v₂ v₃ w

variable {k : Type t} [Field k] {C : Type u₁} [Category.{v₁} C] [Abelian C] [Linear k C]
  [HasExt.{w} C] {D : Type u₂} [Category.{v₂} D] [Abelian D] [Linear k D] [HasExt.{w} D]
  {D' : Type u₃} [Category.{v₃} D'] [Abelian D'] [Linear k D'] [HasExt.{w} D'] (G : C ⥤ D)
  [G.Additive] [G.Linear k] [PreservesFiniteLimits G] [PreservesFiniteColimits G] (F : D ⥤ D')
  [F.Additive] [F.Linear k] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {O A : C} {O₁ : D} {O₂ : D'} (e : O₁ ⟶ G.obj O) (γ : ∀ c, Ext.{w} O₂ (F.obj O₁) c)
  {H : Type*} [AddCommGroup H] [Module k H] (f : H →ₗ[k] ∀ n, Ext.{w} O A n)

/-- Images of images of classes preceded by a map and a fixed family are linear in the classes. -/
theorem exists_linearMap_gradedComp_gradedMap :
    ∃ S : H →ₗ[k] ∀ n, Ext.{w} O₂ (F.obj (G.obj A)) n,
      ∀ x, S x = gradedComp γ (LanglandsSatake.gradedMap F (gradedPre e (LanglandsSatake.gradedMap G
          (f x)))) :=
  ⟨{ toFun := fun x => gradedComp γ (LanglandsSatake.gradedMap F (gradedPre e
      (LanglandsSatake.gradedMap G (f x))))
     map_add' := fun x y => by
       rw [map_add, gradedMap_add, gradedPre_add, gradedMap_add, gradedComp_add]
     map_smul' := fun r x => by
       rw [map_smul, gradedMap_smul, gradedPre_smul, gradedMap_smul, gradedComp_smul]
       rfl }, fun _ => rfl⟩

end Abstract

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  {V W T : Over (Spec (CommRingCat.of k))} [Smooth V.hom] [QuasiCompact V.hom] [Smooth W.hom]
  [QuasiCompact W.hom] [Smooth T.hom] (s : V ⟶ W) [IsClosedImmersion s.left]
  [PreservesFiniteLimits (pushforwardDModule s)] [PreservesFiniteColimits (pushforwardDModule s)]
  (π : V ⟶ T) [PreservesFiniteLimits (modulePullback π)]
  [PreservesFiniteColimits (modulePullback π)] [(modulePullback π).Linear k]
  {A : SheafOfModules.{u} (differentialOperatorSheaf T)}
  {H : Type v} [AddCommGroup H] [Module k H]
  (f : H →ₗ[k] ∀ n, Ext.{u} (structureModule T) A n)

/-- **Classes at a generic fibre**: pullback followed by a fundamental family of the closed
immersion, linear in the classes. -/
theorem exists_sourceClasses :
    ∃ γ : ∀ c, Ext (structureModule W) ((pushforwardDModule s).obj (structureModule V)) c,
      (∀ M : SheafOfModules.{u} (differentialOperatorSheaf V), Function.Bijective
        fun x : ∀ l, Ext (structureModule V) M l =>
          gradedComp γ (LanglandsSatake.gradedMap (pushforwardDModule s) x)) ∧
      (∀ m : ℕ, gradedPost γ ((pushforwardDModule s).map (dimensionProjection V m)) ∈
        degreeClasses (-(m : ℤ)) (structureModule W)
          ((pushforwardDModule s).obj (structureModule V))) ∧
      ∃ source : H →ₗ[k]
          ∀ n, Ext (structureModule W) ((pushforwardDModule s).obj ((modulePullback π).obj A)) n,
        ∀ x, source x = gradedComp γ (LanglandsSatake.gradedMap (pushforwardDModule s)
          (gradedPre (transferPullbackEvalIso π).inv (LanglandsSatake.gradedMap (modulePullback π)
              (f x)))) := by
  have h := exists_fundamentalFamily (k := k) (X := V) (Y := W) s
  obtain ⟨γ, hγ, hdeg⟩ := h
  exact ⟨γ, hγ, hdeg, exists_linearMap_gradedComp_gradedMap (modulePullback π)
    (pushforwardDModule s) (transferPullbackEvalIso π).inv γ f⟩

end SatakePackage.LanglandsSatake

end
