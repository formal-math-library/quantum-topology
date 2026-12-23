import Canon.Lemmas.MainEquivalence.CurveClasses.BorelApproximation
import Canon.Lemmas.MainEquivalence.Torsors.RationalTorus
import Canon.MainEquivalence.BorelForm

/-!
# The expansion of a point of a Borel subgroup

Over the field of functions of a curve a point of a Borel subgroup expands at each place to an arc
times a unipotent loop times a translation.

## Main results

* `SatakeTheory.MainEquivalence.exists_arc_mul_eq`: the inverse of a point of a Borel subgroup.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra CurveField
open Multiplicative (ofAdd)
open scoped LaurentSeries

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X} {t : X.left.presheaf.stalk (ratPointImage x)}

/-- **The expansion of a point of a Borel subgroup** over the field of functions. -/
theorem exists_arc_mul_eq {ι Λ : Type*} [AddCommGroup Λ] {D : CellDatum k H ι Λ (Λ →+ ℤ)}
    (hev : ∀ x l, D.P.toLinearMap x l = l x) (b : D.P.Base) (ht : IsUniformizerAt x t)
    (β : D.BorelForm (FunctionField X) b) :
    ∃ (c : ArcGroup k H k) (u : LoopGroup k H k) (y : Λ →+ ℤ), u ∈ D.loopUnipotent b ∧
      (∀ m, y m = -ord (FunctionField.place x) (β.torus (FunctionField.place x) (ofAdd m))) ∧
      (pointsMap k H (FunctionField.expansion ht) (β.point (FunctionField.place x)))⁻¹ =
        ArcGroup.toLoopGroup k H k c * (u * D.tpow (ofAdd y)) := by
  let p := FunctionField.place x
  let e := FunctionField.expansion ht
  have hn : pointsMap k H e (β.unipotent p) ∈ D.loopUnipotent b :=
    D.pointsMap_mem_rootSubgroup e (β.unipotent_mem p)
  obtain ⟨c, y, hy, hc⟩ := exists_pointsMap_tor_eq D ht (β.torus p).toHomUnits⁻¹
  refine ⟨c, D.tpow (ofAdd y) * (pointsMap k H e (β.unipotent p))⁻¹ * (D.tpow (ofAdd y))⁻¹, y,
    D.tpow_loopUnipotent b _ (inv_mem hn), fun m ↦ ?_, ?_⟩
  · rw [← hev, hy, ← ord_inv]
    exact congrArg _ (Units.val_inv_eq_inv_val _)
  · have h : D.tor ((Units.coeHom _).comp (β.torus p).toHomUnits⁻¹) = (D.tor (β.torus p))⁻¹ := by
      refine eq_inv_of_mul_eq_one_right ((torusPoint_mul _ _ _).symm.trans ?_)
      exact (congrArg _ (MonoidHom.ext fun m ↦
        Units.mul_inv ((β.torus p).toHomUnits m))).trans (torusPoint_one _)
    rw [inv_mul_cancel_right, ← mul_assoc, ← hc, h, map_inv, ← mul_inv_rev, ← map_mul]
    rfl

end SatakeTheory.MainEquivalence
