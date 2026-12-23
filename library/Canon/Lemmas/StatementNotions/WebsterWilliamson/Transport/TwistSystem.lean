import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.ConstantSystems
import Canon.StatementNotions.WebsterWilliamson.UnitTwist

/-!
# Twists of Weil sheaves

Twists of Weil sheaves by units multiply, so they are equivalences. The twist of a constant Weil
sheaf is constant.

## Main definitions

* `WebsterWilliamson.Weil.unitTwistComp`
* `WebsterWilliamson.Weil.unitTwistEquivalence`
* `WebsterWilliamson.Weil.constantSystemTwistIso`
-/

noncomputable section

namespace WebsterWilliamson.Weil

open CategoryTheory QuotientStack

variable {k : Type} [Field k] [Fintype k] (S : QuotientStack k) (F : Type) [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R] {u v w : Rˣ}

/-- Twists by units multiply. -/
def unitTwistComp (h : v * u = w) : unitTwist S F u ⋙ unitTwist S F v ≅ unitTwist S F w :=
  NatIso.ofComponents (fun _ ↦ ObjectProperty.isoMk _ (algebraIso _ h)) fun φ ↦
    ObjectProperty.hom_ext _ (Endofunctor.Algebra.ext
      ((Category.comp_id φ.hom.f).trans (Category.id_comp φ.hom.f).symm))

/-- The twist by the unit one is the identity. -/
def unitTwistOne : unitTwist S F (1 : Rˣ) ≅ 𝟭 (WeilSystem S F R) :=
  NatIso.ofComponents (fun V ↦ ObjectProperty.isoMk _ (Endofunctor.Algebra.isoMk (Iso.refl _) (by
    change (frobeniusPullback S F R).map (𝟙 V.obj.a) ≫ _ = ((1 : Rˣ) • V.obj.str) ≫ 𝟙 _
    simp))) fun φ ↦
      ObjectProperty.hom_ext _ (Endofunctor.Algebra.ext
        ((Category.comp_id φ.hom.f).trans (Category.id_comp φ.hom.f).symm))

/-- A twist by a unit is an equivalence. -/
def unitTwistEquivalence (u : Rˣ) : WeilSystem S F R ≌ WeilSystem S F R :=
  .mk (unitTwist S F u) (unitTwist S F u⁻¹)
    ((unitTwistOne S F).symm ≪≫ (unitTwistComp S F (inv_mul_cancel u)).symm)
    (unitTwistComp S F (mul_inv_cancel u) ≪≫ unitTwistOne S F)

/-- The twists of constant Weil sheaves. -/
def constantSystemTwistIso (M : ℕᵒᵖ ⥤ ModuleCat.{0} R) (h : v * u = w) :
    (unitTwist S F v).obj (constantSystem S F (scalarAut M u)) ≅
      constantSystem S F (scalarAut M w) :=
  smulConstantIso S F M h _

end WebsterWilliamson.Weil
