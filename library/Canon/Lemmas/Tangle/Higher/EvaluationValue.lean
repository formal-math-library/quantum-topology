import Canon.HigherCat.PointedEvaluation
import Canon.Tangle.Higher.Evaluation

/-!
# The value of a pointed functor at the origin

Restricting pointed maps along the classifying map of a cell is evaluating them at the cell.

## Main results

* `HigherTangle.evOrigin_comp_toCell`: evaluation at the origin takes a pointed functor on the
  framed tangles to its value on the framed point.
-/

open CategoryTheory Simplicial Opposite HigherCat

/-- Restriction of pointed maps along the classifying map of a cell `c`, followed by the map from
`k`-endomorphisms to `k`-morphisms, is evaluation at `c`. -/
theorem HigherCat.pointedMapSpace.map_desc_comp_toCell {N k : ℕ} {A₀ A : NUpleSimplicialSpace.{0} N}
    {j : A₀ ⟶ A} (c : (A.obj (op (cellIndex N k))) _⦋0⦌) {f₀ : _ ⟶ A₀}
    (w : representableBoundaryι (cellIndex N k) ≫ representable.desc c = f₀ ≫ j)
    (C : NUpleSimplicialSpace.{0} N) (x : C.Obj) :
    pointedMapSpace.map f₀ (representable.desc c) w C x ≫ kEnd.toCell k C x =
      pointedMapSpace.evalAt j C x _ c := by
  let u : ((representable.{0} (cellIndex N k)).obj (op (cellIndex N k))) _⦋0⦌ := ULift.up (𝟙 _)
  have h : ((representable.desc c).app (op (cellIndex N k))).app (op ⦋0⦌) u = c := by
    have e : (⦋0⦌ : SimplexCategory).const ⦋0⦌ 0 = 𝟙 _ := Subsingleton.elim _ _
    show (A.obj _).map ((⦋0⦌ : SimplexCategory).const ⦋0⦌ 0).op ((A.map (𝟙 _)).app _ c) = c
    simp [e]
  rw [kEnd.toCell, pointedMapSpace.map_forget_assoc]
  exact congrArg (pointedMapSpace.forget j C x ≫ ·)
    ((coherentNat.precomp_evalAt (representable.desc c) _ u).trans (congrArg _ h))

namespace HigherTangle

/-- **Evaluation at the origin is evaluation at the framed point**: the `k`-morphism beneath the
`k`-endomorphism `evOrigin k n C x` assigns to a pointed functor is its value on the point `{0}` of
`ℝ^k`. -/
theorem evOrigin_comp_toCell (k n : ℕ) (C : NUpleSimplicialSpace.{0} (k + n)) (x : C.Obj) :
    evOrigin k n C x ≫ kEnd.toCell k C x = pointedMapSpace.evalAt (Tang.empty 0 k n) C x
      (op (cellIndex (k + n) k)) (Tang.point 0 k n) :=
  pointedMapSpace.map_desc_comp_toCell _ _ C x

end HigherTangle
