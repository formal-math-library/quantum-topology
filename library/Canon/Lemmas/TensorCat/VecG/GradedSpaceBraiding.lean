/-
The braiding of graded vector spaces on homogeneous vectors.
-/
import Canon.Lemmas.TensorCat.VecG.GradedSpace
import Canon.TensorCat.SuperVec

/-!
# The braiding of graded vector spaces

Under the equivalence of the matrix model `TensorCat.VecG k ω` with the category of graded vector
spaces the braiding exchanges two homogeneous vectors, up to the scalar of their degrees.  For super
vector spaces this is the Koszul sign rule.

## Main results

* `TensorCat.VecG.toGradedSpace_map_braidingIso`: the braiding on homogeneous vectors.
* `TensorCat.SuperVec.toGradedSpace_map_braiding`: the Koszul sign rule.
-/

universe u v

open CategoryTheory MonoidalCategory TensorProduct groupCohomology

noncomputable section

namespace TensorCat.VecG

variable {k : Type u} [Field k] {G : Type v} [CommGroup G] {ω : mulCocycles₃ G kˣ}

/-- **The braiding of graded vector spaces**: homogeneous vectors are exchanged, up to the scalar of
their degrees. -/
theorem toGradedSpace_map_braidingIso (c : G → G → kˣ) (X Y : VecG k ω) {a b : G}
    {x : X.ι → k} {y : Y.ι → k} (hx : x ∈ (functions X).piece a) (hy : y ∈ (functions Y).piece b) :
    (toGradedSpace.map (braidingIso c X Y).hom).toLinearMap
        ((tensorIso X Y).hom.toLinearMap (x ⊗ₜ y)) =
      (c a b : k) • (tensorIso Y X).hom.toLinearMap (y ⊗ₜ x) := by
  funext p
  have h1 : ∑ q : X.ι × Y.ι, (tensorIso X Y).hom.toLinearMap (x ⊗ₜ y) q *
      mat (braidingIso c X Y).hom q p = x p.2 * y p.1 * c (X.deg p.2) (Y.deg p.1) := by
    refine (Finset.sum_eq_single (p.2, p.1) (fun q _ hq => ?_) fun h =>
      (h (Finset.mem_univ _)).elim).trans ?_
    · refine mul_eq_zero_of_right _ (if_neg fun h => hq ?_)
      rw [← h]
      rfl
    · exact congrArg₂ (· * ·) (tensorIso_tmul X Y x y (p.2, p.1)) (if_pos rfl)
  have h2 : ((c a b : k) • (tensorIso Y X).hom.toLinearMap (y ⊗ₜ x)) p =
      c a b * (y p.1 * x p.2) := congrArg ((c a b : k) * ·) (tensorIso_tmul Y X y x p)
  refine h1.trans (Eq.trans ?_ h2.symm)
  by_cases ha : X.deg p.2 = a
  · by_cases hb : Y.deg p.1 = b
    · rw [ha, hb]
      ring
    · rw [show y p.1 = 0 from hy p.1 hb]
      ring
  · rw [show x p.2 = 0 from hx p.2 ha]
    ring

end TensorCat.VecG

namespace TensorCat.SuperVec

open VecG

variable {k : Type u} [Field k]

/-- **The Koszul sign rule**: in the category of super vector spaces homogeneous vectors `x` and `y`
are exchanged, with the sign `-1` if both are odd. -/
theorem toGradedSpace_map_braiding (X Y : (SuperVec k).1) {a b : Multiplicative (ZMod 2)}
    {x : X.ι → k} {y : Y.ι → k} (hx : x ∈ (functions X).piece a) (hy : y ∈ (functions Y).piece b) :
    (toGradedSpace.map (β_ X Y).hom).toLinearMap ((tensorIso X Y).hom.toLinearMap (x ⊗ₜ y)) =
      (if a.toAdd = 1 ∧ b.toAdd = 1 then -1 else 1 : k) •
        (tensorIso Y X).hom.toLinearMap (y ⊗ₜ x) := by
  have h : ((sVecCocycle k).1.2 a b : k) = if a.toAdd = 1 ∧ b.toAdd = 1 then -1 else 1 := by
    rw [sVecCocycle_braid]
    have h1 : ∀ x y : ZMod 2, x * y = if x = 1 ∧ y = 1 then 1 else 0 := by decide
    rw [h1]
    split_ifs <;> simp [zsign]
  rw [← h]
  exact toGradedSpace_map_braidingIso _ X Y hx hy

end TensorCat.SuperVec
