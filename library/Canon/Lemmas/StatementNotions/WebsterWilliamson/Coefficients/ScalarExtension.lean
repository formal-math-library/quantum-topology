import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.Extension
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.FrobeniusForm
import Canon.StatementNotions.WebsterWilliamson.Charts.HalfTwist

/-!
# Weil sheaves with extended coefficients

Let `O` be a finite projective algebra over `A` with a Frobenius form, such as the ring of integers
of a finite extension of the field of `ℓ`-adic numbers. The extension of scalars from `A` to `O` for
Weil sheaves is adjoint to the restriction of scalars on both sides. The same holds for the twist by
a unit and its inverse. So both commute with the extensions from open substacks.

## Main definitions and results

* `WebsterWilliamson.QuotientStack.scalarExtension`: the extension of scalars.
* `WebsterWilliamson.QuotientStack.twistedExtension`: the extension of scalars, followed by a half
  twist.
-/

open CategoryTheory Limits ModuleCat StatementNotions.WebsterWilliamson

noncomputable section

namespace StatementNotions.WebsterWilliamson

variable {C D E : Type*} [Category* C] [Category* D] [Category* E] (J : GrothendieckTopology C)
  {G : E ⥤ D} {H : D ⥤ E} (adj : G ⊣ H)

/-- Adjoint functors that preserve sheaves are adjoint on sheaves. -/
def sheafComposeAdjunction [J.HasSheafCompose G] [J.HasSheafCompose H] :
    sheafCompose J G ⊣ sheafCompose J H :=
  (adj.whiskerRight Cᵒᵖ).restrictFullyFaithful (fullyFaithfulSheafToPresheaf J E)
    (fullyFaithfulSheafToPresheaf J D) (Iso.refl _) (Iso.refl _)

end StatementNotions.WebsterWilliamson

namespace WebsterWilliamson.QuotientStack

open Charts

variable {k : Type} [Field k] [Fintype k] (S : QuotientStack k) (F : Type) [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F]

section Scalars

variable (A O : Type) [CommRing A] [CommRing O] [Algebra A O]

/-- The extension of scalars for Weil sheaves. On each chart it gives the linear maps from `O` to
the sections, which are the tensor product with `O`. -/
def scalarExtension : WeilSheaf S F A ⥤ WeilSheaf S F O :=
  sheafCompose _ (coextendScalars.{0, 0, 0} (algebraMap A O))

/-- The restriction of scalars for Weil sheaves. -/
def scalarRestriction : WeilSheaf S F O ⥤ WeilSheaf S F A :=
  sheafCompose _ (restrictScalars.{0} (algebraMap A O))

/-- Restriction of scalars is left adjoint to extension of scalars. -/
def restrictionExtensionAdjunction : scalarRestriction S F A O ⊣ scalarExtension S F A O :=
  sheafComposeAdjunction (etaleTopology S F)
    (restrictCoextendScalarsAdj.{0, 0, 0} (algebraMap A O))

instance : (scalarRestriction S F A O).Additive where

instance : (scalarExtension S F A O).Additive :=
  (restrictionExtensionAdjunction S F A O).right_adjoint_additive

instance : PreservesLimits (scalarExtension S F A O) :=
  (restrictionExtensionAdjunction S F A O).rightAdjoint_preservesLimits

variable [Module.Finite A O] [Module.Projective A O] [HasFrobeniusForm A O]

/-- Extension of scalars is left adjoint to restriction of scalars. -/
def extensionRestrictionAdjunction : scalarExtension S F A O ⊣ scalarRestriction S F A O :=
  sheafComposeAdjunction (etaleTopology S F) (coextendRestrictScalarsAdj.{0} A O)

instance : PreservesColimits (scalarExtension S F A O) :=
  (extensionRestrictionAdjunction S F A O).leftAdjoint_preservesColimits

end Scalars

section Twist

variable {R : Type} [CommRing R]

/-- Twists by units compose. -/
def unitTwistComp (u v : Rˣ) : unitTwist S F u ⋙ unitTwist S F v ≅ unitTwist S F (u * v) :=
  NatIso.ofComponents (fun E ↦ (fullyFaithfulSheafToPresheaf _ _).preimageIso
    (NatIso.ofComponents (fun p ↦ Iso.refl (E.obj.obj p)) fun f ↦ by
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      change v ^ f.unop.power • u ^ f.unop.power • E.obj.map f =
        (u * v) ^ f.unop.power • E.obj.map f
      rw [smul_smul, ← mul_zpow, mul_comm]))
    fun f ↦ ObjectProperty.hom_ext _ (NatTrans.ext (funext fun p ↦
      (Category.comp_id _).trans (Category.id_comp _).symm))

/-- The twist by one changes nothing. -/
def unitTwistOne : unitTwist S F (1 : Rˣ) ≅ 𝟭 _ :=
  NatIso.ofComponents (fun E ↦ (fullyFaithfulSheafToPresheaf _ _).preimageIso
    (NatIso.ofComponents (fun p ↦ Iso.refl (E.obj.obj p)) fun f ↦ by
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      change (1 : Rˣ) ^ f.unop.power • E.obj.map f = E.obj.map f
      rw [one_zpow, one_smul]))
    fun f ↦ ObjectProperty.hom_ext _ (NatTrans.ext (funext fun p ↦
      (Category.comp_id _).trans (Category.id_comp _).symm))

/-- The twists by a unit and by its inverse are inverse to each other. -/
def unitTwistEquivalence (u : Rˣ) : WeilSheaf S F R ≌ WeilSheaf S F R :=
  .mk (unitTwist S F u) (unitTwist S F u⁻¹)
    ((unitTwistOne S F).symm ≪≫ eqToIso (by rw [mul_inv_cancel]) ≪≫ (unitTwistComp S F u u⁻¹).symm)
    (unitTwistComp S F u⁻¹ u ≪≫ eqToIso (by rw [inv_mul_cancel]) ≪≫ unitTwistOne S F)

/-- Twists commute with the sections on open parts. -/
def unitTwistAwayIso (c : SemiInvariant S) (u : Rˣ) :
    (restriction F R c.openPart ⋙ awaySections F c R) ⋙ unitTwist S F u ≅
      unitTwist S F u ⋙ restriction F R c.openPart ⋙ awaySections F c R :=
  NatIso.ofComponents (fun E ↦ (fullyFaithfulSheafToPresheaf _ _).preimageIso
    (NatIso.ofComponents (fun p ↦ Iso.refl (E.obj.obj (.op (p.unop.away c)))) fun f ↦ by
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      change u ^ f.unop.power • E.obj.map (Chart.mapAway c f.unop).op =
        u ^ (Chart.mapAway c f.unop).power • E.obj.map (Chart.mapAway c f.unop).op
      rw [Chart.power_mapAway]))
    fun f ↦ ObjectProperty.hom_ext _ (NatTrans.ext (funext fun p ↦
      (Category.comp_id _).trans (Category.id_comp _).symm))

end Twist

section TwistedExtension

variable (A : Type) {O : Type} [CommRing A] [CommRing O] [Algebra A O] (u : Oˣ)

/-- The extension of scalars for Weil sheaves, followed by the twist by a unit. -/
def twistedExtension : WeilSheaf S F A ⥤ WeilSheaf S F O :=
  scalarExtension S F A O ⋙ unitTwist S F u

/-- The twist by the inverse of a unit, followed by the restriction of scalars. -/
def twistedRestriction : WeilSheaf S F O ⥤ WeilSheaf S F A :=
  unitTwist S F u⁻¹ ⋙ scalarRestriction S F A O

/-- The twisted restriction of scalars is left adjoint to the twisted extension. -/
def twistedRestrictionAdjunction : twistedRestriction S F A u ⊣ twistedExtension S F A u :=
  (unitTwistEquivalence S F u).symm.toAdjunction.comp (restrictionExtensionAdjunction S F A O)

instance : (twistedExtension S F A u).Additive :=
  inferInstanceAs (scalarExtension S F A O ⋙ unitTwist S F u).Additive

instance : PreservesLimits (twistedExtension S F A u) :=
  (twistedRestrictionAdjunction S F A u).rightAdjoint_preservesLimits

variable [Module.Finite A O] [Module.Projective A O] [HasFrobeniusForm A O]

/-- The twisted extension of scalars is left adjoint to the twisted restriction. -/
def twistedExtensionAdjunction : twistedExtension S F A u ⊣ twistedRestriction S F A u :=
  (extensionRestrictionAdjunction S F A O).comp (unitTwistEquivalence S F u).toAdjunction

instance : PreservesColimits (twistedExtension S F A u) :=
  (twistedExtensionAdjunction S F A u).leftAdjoint_preservesColimits

variable {S} in
/-- The twisted extension of scalars commutes with the extensions from open substacks. -/
theorem nonempty_extension_twistedExtension_iso (c : SemiInvariant S) (b : Bool) :
    Nonempty (extension F A c.openPart b ⋙ (twistedExtension S F A u).mapDerivedPlus ≅
      (twistedExtension S F A u).mapDerivedPlus ⋙ extension F O c.openPart b) :=
  nonempty_extension_mapDerivedPlus_iso c (twistedExtensionAdjunction S F A u)
    (twistedRestrictionAdjunction S F A u)
    (Functor.isoWhiskerLeft (scalarExtension S F A O) (unitTwistAwayIso S F c u))
    (Functor.isoWhiskerRight (unitTwistAwayIso S F c u⁻¹).symm (scalarRestriction S F A O)) b

end TwistedExtension

end WebsterWilliamson.QuotientStack
