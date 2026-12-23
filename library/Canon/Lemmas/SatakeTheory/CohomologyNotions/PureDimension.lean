import Canon.LanglandsStatement.TotalPushforward
import Canon.Lemmas.SatakeTheory.CohomologyNotions.PointCohomology

/-!
# The total pushforward to the point in pure dimension

For `X` smooth of pure dimension `d` nothing lies below degree `-d`. For the functions of the affine
line everything lies in degree `-1`.

## Main results

* `SatakeTheory.part_eq_bot_of_lt`: nothing lies below minus the dimension.
* `SatakeTheory.part_affineLine`: the affine line.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry ClassicalLanglands
  LanglandsStatement
open scoped DirectSum

namespace SatakeTheory

attribute [local instance] SheafOfModules.hasExt

/-- The total pushforward has nothing below minus the dimension. -/
theorem part_eq_bot_of_lt {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k)))
    (d : ℕ) [SmoothOfRelativeDimension d X.hom] [Smooth X.hom]
    (M : SheafOfModules.{u} (differentialOperatorSheaf X)) {e : ℤ} (he : e < -d) :
    (totalPointPushforwardGrading X).part M e = ⊥ := by
  refine eq_bot_iff.2 ?_
  rintro _ ⟨x, rfl⟩
  have := subsingleton_pointPushforward_of_lt_neg X d M he
  exact (congrArg _ (Subsingleton.elim x 0)).trans (map_zero _)

variable (k : Type u) [Field k] [CharZero k]

/-- The total pushforward of the functions of the affine line is the ground field, in degree
`-1`. -/
theorem part_affineLine :
    (totalPointPushforwardGrading (affineLineOver k)).part
      (structureModule (affineLineOver k)) (-1) = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  induction x using DirectSum.induction_on with
  | zero => exact zero_mem _
  | of e y =>
    by_cases he : e = -1
    · subst he
      exact ⟨y, rfl⟩
    · have := subsingleton_pointPushforward_affineLine k he
      have h0 : y = 0 := Subsingleton.elim _ _
      subst h0
      exact (map_zero (DirectSum.lof k ℤ
        (fun e => ((pointPushforward (affineLineOver k) e).obj
          (structureModule (affineLineOver k)) : Type u)) e)).symm ▸ zero_mem _
  | add a b ha hb => exact add_mem (ha trivial) (hb trivial)

end SatakeTheory

end
