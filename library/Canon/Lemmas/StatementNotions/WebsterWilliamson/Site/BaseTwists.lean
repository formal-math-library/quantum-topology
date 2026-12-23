import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.BasePoint
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.IteratedExtension
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.TwistMaps

/-!
# Twists of the locally constant functions

## Main results

* `WebsterWilliamson.map_scalarAut_mul`: how the Frobenius automorphism acts on the locally constant
  functions, if its action on the values is multiplied by a unit.
-/

open CategoryTheory

namespace WebsterWilliamson

open QuotientStack

/-- If the action of the Frobenius automorphism on the values is multiplied by a unit, then so is
its action on the locally constant functions. -/
theorem map_scalarAut_mul {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type}
    [Field F] [Algebra k F] [Algebra.IsAlgebraic k F] {R : Type} [CommRing R]
    (M : ℕᵒᵖ ⥤ ModuleCat.{0} R) (u v : Rˣ) (Z : Set (SemiInvariant S)) {p q : (Chart S F)ᵒᵖ}
    (f : p ⟶ q) :
    (locallyConstantSheaf F M (scalarAut M (v * u)) Z).obj.map f =
      u ^ f.unop.power • (locallyConstantSheaf F M (scalarAut M v) Z).obj.map f := by
  refine ModuleCat.hom_ext <| LinearMap.ext fun (s : LocallyConstant (p.unop.locus Z)
    (M.obj (.op p.unop.level))) ↦ LocallyConstant.ext fun P ↦ ?_
  refine (valueMap_scalarAut (v * u) f.unop (s (Chart.locusMap Z f.unop P))).trans
    (Eq.trans ?_ (congrArg ((u ^ f.unop.power : Rˣ) • ·)
      (valueMap_scalarAut v f.unop (s (Chart.locusMap Z f.unop P)))).symm)
  rw [mul_comm, mul_zpow, Units.val_mul, mul_smul]
  rfl

end WebsterWilliamson
