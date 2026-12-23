/-
The linear extension of a Vassiliev invariant vanishes on the next term of the Vassiliev filtration.
-/
import Canon.Vassiliev.Symbol
import Canon.Lemmas.Knot.VassilievFiltration

/-!
# The linear extension of a Vassiliev invariant on the Vassiliev filtration

Let `F_d` be the `d`-th term of the Vassiliev filtration of the free module `RK` on the isotopy
classes of knots in `ℝ³`, over a commutative ring `R`, and let `v` be a Vassiliev invariant of
knots of order at most `d` with values in `R`.

* `Vassiliev.vassilievFiltration_succ_le_ker_linearCombination`: the linear extension of `v` to
  `RK` vanishes on `F_{d + 1}`.
* `Vassiliev.submoduleOf_le_ker_domRestrict`: so its restriction to `F_d` vanishes on the
  submodule `F_{d + 1}` of `F_d`, and `v` induces a linear map on `F_d / F_{d + 1}`.
-/

open scoped Manifold

noncomputable section

namespace Vassiliev

open Knot

variable (R : Type*) [CommRing R] {d : ℕ}

/-- The linear extension of a Vassiliev invariant of knots of order at most `d` to the free module
on the isotopy classes of knots vanishes on the term `F_{d + 1}` of the Vassiliev filtration. -/
theorem vassilievFiltration_succ_le_ker_linearCombination (v : invariantsOfOrderLE R 1 d) :
    vassilievFiltration R 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 (d + 1) ≤
      LinearMap.ker (Finsupp.linearCombination R (Quot.lift v.1 v.2.1)) := by
  refine (vassilievFiltration_succ_le_ker_iff d _).2 ?_
  have e : (fun L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 =>
      Finsupp.linearCombination R (Quot.lift v.1 v.2.1) (Finsupp.single (Quot.mk _ L) 1))
        = v.1 := by
    funext L
    rw [Finsupp.linearCombination_single, one_smul]
  rw [e]
  exact v.2

/-- The linear extension of a Vassiliev invariant of knots of order at most `d`, restricted to the
term `F_d` of the Vassiliev filtration, vanishes on the submodule `F_{d + 1}` of `F_d`. -/
theorem submoduleOf_le_ker_domRestrict (v : invariantsOfOrderLE R 1 d) :
    (vassilievFiltration R 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (EuclideanSpace ℝ (Fin 3)) 1 (d + 1)).submoduleOf
      (vassilievFiltration R 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 d) ≤
      LinearMap.ker ((Finsupp.linearCombination R (Quot.lift v.1 v.2.1)).domRestrict
        (vassilievFiltration R 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          (EuclideanSpace ℝ (Fin 3)) 1 d)) :=
  fun _ hx => vassilievFiltration_succ_le_ker_linearCombination R v hx

end Vassiliev

end
