import Canon.Lemmas.ClassicalLanglands.SheafOfModules.GrothendieckAbelian
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.DModule.OpenImmersion.Operators

/-!
# Restriction of D-modules along an open immersion

For an open immersion `j : V ⟶ Y` of schemes over `k`, restriction of `D_Y`-modules to `V` is
exact and left adjoint to the pushforward of `D_V`-modules, with invertible counit.

## Main definitions

* `ClassicalLanglands.restrictDModules`: restriction along `j`.
* `ClassicalLanglands.restrictDModulesAdjunction`: its adjunction with the pushforward.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry

namespace SatakeTheory.RankOne.ClassicalLanglands

variable {k : Type u} [CommRing k] {V Y : Over (Spec (CommRingCat.of k))} (j : V ⟶ Y)
  [IsOpenImmersion j.left]

attribute [local instance] sectionsAlgebra

/-- A homomorphism of subalgebras as a map of rings. -/
def subalgebraHom {A B : Type u} [Ring A] [Ring B] [Algebra k A] [Algebra k B]
    {S : Subalgebra k A} {T : Subalgebra k B} (f : S →ₐ[k] T) : RingCat.of S ⟶ RingCat.of T :=
  RingCat.ofHom f.toRingHom

/-- The map `D_Y → j_* D_V` restricting operators to the preimages. -/
def pullOperatorsHom : differentialOperatorSheaf Y ⟶
    ((Opens.map j.left.base).sheafPushforwardContinuous RingCat.{u}
      (Opens.grothendieckTopology Y.left) (Opens.grothendieckTopology V.left)).obj
      (differentialOperatorSheaf V) :=
  ⟨{ app := fun W => subalgebraHom (pullOperators j (j.left.image_preimage_le W.unop))
     naturality := fun _ _ _ => rfl }⟩

/-- Restriction of `D_Y`-modules along an open immersion. -/
def restrictDModules : SheafOfModules.{u} (differentialOperatorSheaf Y) ⥤
    SheafOfModules.{u} (differentialOperatorSheaf V) :=
  SheafOfModules.pushforward.{u} (openOperatorsIso j).inv

/-- Pushforward of `D_V`-modules along an open immersion. -/
def pushforwardDModules : SheafOfModules.{u} (differentialOperatorSheaf V) ⥤
    SheafOfModules.{u} (differentialOperatorSheaf Y) :=
  SheafOfModules.pushforward.{u} (pullOperatorsHom j)

instance additive_pushforwardDModules : (pushforwardDModules j).Additive where
  map_add := rfl

section Adjunction

variable {C D : Type u} [Category.{u} C] [Category.{u} D] {J : GrothendieckTopology C}
  {K : GrothendieckTopology D} {F : C ⥤ D} {G : D ⥤ C} {S : Sheaf J RingCat.{u}}
  {R : Sheaf K RingCat.{u}} [Functor.IsContinuous F J K] [Functor.IsContinuous G K J] (adj : F ⊣ G)
  (φ : S ⟶ (F.sheafPushforwardContinuous RingCat.{u} J K).obj R)
  (ψ : R ⟶ (G.sheafPushforwardContinuous RingCat.{u} K J).obj S)

/-- Pushforwards of modules along adjoint functors are adjoint, the two conditions on the maps of
sheaves of rings being checked on sections. -/
def pushforwardAdjunctionOfApp
    (h₁ : ∀ (W : Dᵒᵖ) (P : R.obj.obj W), (R.obj.map (adj.counit.app W.unop).op).hom P =
      (φ.hom.app (op (G.obj W.unop))).hom ((ψ.hom.app W).hom P))
    (h₂ : ∀ (W : Cᵒᵖ) (P : S.obj.obj W), (S.obj.map (adj.unit.app W.unop).op).hom
      ((ψ.hom.app (op (F.obj W.unop))).hom ((φ.hom.app W).hom P)) = P) :
    SheafOfModules.pushforward.{u} φ ⊣ SheafOfModules.pushforward.{u} ψ :=
  SheafOfModules.pushforwardPushforwardAdj adj φ ψ
    (NatTrans.ext <| funext fun W => RingCat.hom_ext <| RingHom.ext fun P => h₁ W P)
    (NatTrans.ext <| funext fun W => RingCat.hom_ext <| RingHom.ext fun P => h₂ W P)

end Adjunction

/-- Restriction along an open immersion is left adjoint to pushforward. -/
def restrictDModulesAdjunction : restrictDModules j ⊣ pushforwardDModules j :=
  pushforwardAdjunctionOfApp j.left.opensFunctorAdjunction _ _
    (fun W P => (pushOperators_pullOperators j (j.left.image_le_opensRange (j.left ⁻¹ᵁ W.unop))
      le_rfl (j.left.preimage_image_eq _).le
      (restrictOperators Y (j.left.image_preimage_le W.unop) P)).symm)
    (fun W P => pullOperators_pushOperators j (j.left.image_le_opensRange W.unop) le_rfl
      (j.left.preimage_image_eq _).le P)

instance isLeftAdjoint_restrictDModules : (restrictDModules j).IsLeftAdjoint :=
  (restrictDModulesAdjunction j).isLeftAdjoint

instance preservesFiniteLimits_restrictDModules :
    PreservesFiniteLimits (restrictDModules j) :=
  have : (PresheafOfModules.pushforward.{u} (F := j.left.opensFunctor)
      (R := (differentialOperatorSheaf Y).obj) (openOperatorsIso j).inv.hom).IsRightAdjoint :=
    Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
      (PresheafOfModules.pullbackObjIsDefined_eq_top _)
  have : PreservesLimitsOfSize.{0, 0} (restrictDModules j) :=
    (SheafOfModules.pullbackPushforwardAdjunction
      (openOperatorsIso j).inv).rightAdjoint_preservesLimits
  PreservesLimitsOfSize.preservesFiniteLimits _

end SatakeTheory.RankOne.ClassicalLanglands
