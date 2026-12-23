/-
The orders of the tetrahedron index and of the summands of the 3D index.
-/
import Canon.Lemmas.KnotResurgence.TetrahedronIndex
import Canon.Lemmas.ThreeDIndex.Summand
import Canon.Published3.ThreeDIndex.Degree

/-!
# Orders in the 3D index

Some proofs use a formula in three arguments for the order of the tetrahedron index in symmetric
form, and the resulting formula for the order of a summand of the 3D index.  They count in powers of
`q ^ (1 / 2)`, and their halves are the official degrees.

## Main results

* `Published3.Links.lowestExponent_eq_tetrahedronDegree`,
  `Published3.Links.argsOrder_eq_tetrahedronDegree`: the tetrahedron index.
* `Published3.Links.summandOrder_eq_order`: the summands of the 3D index at any rows of integers.
* `Published3.Links.summandOrder_eq_summandDegree`: those at the turning numbers of a multicurve.
-/

namespace Published3.Links

open HahnSeries TuraevViro

/-- The order of a Laurent series is the exponent of its first coefficient. -/
private theorem order_eq {x : LaurentSeries ℤ} {n : ℤ} (h : ∀ d < n, x.coeff d = 0)
    (hn : x.coeff n ≠ 0) : x.order = n := by
  refine le_antisymm (order_le_of_coeff_ne_zero hn) (not_lt.1 fun hlt => ?_)
  exact coeff_order_eq_zero.not.2 (ne_zero_of_coeff_ne_zero hn) (h _ hlt)

/-- **The tetrahedron index.**  Half of the quadratic formula in the three arguments is the official
degree of `J_Δ(a, b, c) = (-q ^ (1 / 2)) ^ (-b) I_Δ(b - c, a - b)`. -/
theorem lowestExponent_eq_tetrahedronDegree (a b c : ℤ) :
    (ThreeDIndex.lowestExponent a b c : ℚ) / 2 = tetrahedronDegree (b - c) (a - b) - b / 2 := by
  have h : (ThreeDIndex.symmetricIndex a b c).order = ThreeDIndex.lowestExponent a b c := by
    refine order_eq (fun _ => ThreeDIndex.coeff_symmetricIndex_eq_zero) ?_
    rw [ThreeDIndex.coeff_symmetricIndex_lowestExponent]
    exact Units.ne_zero _
  have h0 : ThreeDIndex.symmetricIndex a b c ≠ 0 := ne_zero_of_coeff_ne_zero (g := _) <| by
    rw [ThreeDIndex.coeff_symmetricIndex_lowestExponent]
    exact Units.ne_zero _
  rw [ThreeDIndex.symmetricIndex] at h0
  rw [← h, ThreeDIndex.symmetricIndex, order_mul (left_ne_zero_of_mul h0)
    (right_ne_zero_of_mul h0), ThreeDIndex.negVarPow, order_single (Units.ne_zero _),
    tetrahedronDegree]
  push_cast
  ring

/-- **The tetrahedron index.**  Half of the formula for a triple of arguments is the official
degree of the symmetric form. -/
theorem argsOrder_eq_tetrahedronDegree (v : Fin 3 → ℤ) :
    (ThreeDIndex.argsOrder v : ℚ) / 2 =
      tetrahedronDegree (v 1 - v 2) (v 0 - v 1) - v 1 / 2 := by
  rw [← lowestExponent_eq_tetrahedronDegree, ThreeDIndex.argsOrder, ThreeDIndex.lowestExponent]
  push_cast
  ring

/-- **The summands of the 3D index.**  For the numbers of edges of an ideal triangulation the
formula is the order of the summand, at any rows of integers. -/
theorem summandOrder_eq_order {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M)
    (ω : T.Tet → Fin 3 → ℤ) (k : T.Edge → ℤ) :
    ThreeDIndex.summandOrder (fun e t j => (T.edgeCount e t j : ℤ)) ω k =
      (T.indexSummand ω k).order :=
  (order_eq (T.indexSummand_order ω k).1 (T.indexSummand_order ω k).2).symm

/-- **The summands of the 3D index.**  At the turning numbers of a multicurve half of the formula is
the official degree. -/
theorem summandOrder_eq_summandDegree {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}
    (ϖ : T.NormalMulticurve) {e₀ : T.Edge} (k : {k : T.Edge → ℤ // k e₀ = 0}) :
    (ThreeDIndex.summandOrder (fun e t j => (T.edgeCount e t j : ℤ)) ϖ.turningNumber k : ℚ) / 2 =
      summandDegree ϖ k := by
  rw [summandDegree, summandOrder_eq_order]

end Published3.Links
