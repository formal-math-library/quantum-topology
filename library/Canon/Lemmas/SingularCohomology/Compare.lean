import Canon.AlgebraicTopology.SingularCohomology.Basic
import Canon.Lemmas.AlgebraicTopology.TorusSecondCohomology
import Canon.Lemmas.SingularCohomology.Chains
import Canon.Lemmas.SingularCohomology.One
import Canon.Lemmas.SingularCohomology.Zero
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The two descriptions of integral singular cohomology

`TopCat.singularCohomology` is the quotient of the additive group of singular cocycles of an
object of `TopCat` by the coboundaries; `AlgebraicTopology.singularCohomologyB` is the quotient
of the module of cocycles of a topological space by the submodule of coboundaries.  Over `ℤ` the
cochains, the coboundary, the cocycles and the coboundaries are the same, so the two quotients
are isomorphic, and the ranks computed for the second hold for the first.

## Main results

* `TopCat.singularCohomologyAddEquiv`: the isomorphism between the two descriptions.
* `TopCat.finrank_singularCohomology_eq_finrank_singularCohomologyB`: they have the same rank.
* `TopCat.finrank_singularCohomology_zero`: `H^0` of a path-connected space has rank `1`.
* `TopCat.finrank_singularCohomology_one_torus`, `TopCat.finrank_singularCohomology_two_torus`:
  `H^1` and `H^2` of the torus `(ℝ/ℤ) × (ℝ/ℤ)` have the ranks `2` and `1`.
-/

universe u v

open AlgebraicTopology

noncomputable section

namespace TopCat

variable (X : Type u) [TopologicalSpace X] (F : Type v) [AddCommGroup F]

/-- The singular cocycles of the object `TopCat.of X` are the singular cocycles of the space
`X`: the same cochains, killed by the same coboundary. -/
def singularCocyclesAddEquiv (n : ℕ) :
    (TopCat.of X).singularCocycles F n ≃+ singularCocyclesB ℤ X F n where
  toFun c := ⟨c.1, c.2⟩
  invFun c := ⟨c.1, c.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- The identification of the cocycles carries the coboundaries onto the coboundaries. -/
theorem map_singularCocyclesAddEquiv (n : ℕ) :
    AddSubgroup.map (singularCocyclesAddEquiv X F n : _ →+ _)
        (((TopCat.of X).singularCoboundaries F n).addSubgroupOf
          ((TopCat.of X).singularCocycles F n)) =
      ((singularCoboundariesB ℤ X F n).submoduleOf (singularCocyclesB ℤ X F n)).toAddSubgroup := by
  ext c
  constructor
  · rintro ⟨b, hb, rfl⟩
    cases n with
    | zero => exact (Submodule.mem_bot ℤ).2 (AddSubgroup.mem_bot.1 hb)
    | succ m => exact hb
  · intro hc
    refine ⟨(singularCocyclesAddEquiv X F n).symm c, ?_, AddEquiv.apply_symm_apply _ c⟩
    cases n with
    | zero => exact AddSubgroup.mem_bot.2 ((Submodule.mem_bot ℤ).1 hc)
    | succ m => exact hc

/-- The singular cohomology of the object `TopCat.of X` is the singular cohomology of the space
`X` with the ring `ℤ` of scalars: the class of a cocycle goes to the class of the same cocycle. -/
def singularCohomologyAddEquiv (n : ℕ) :
    (TopCat.of X).singularCohomology F n ≃+ singularCohomologyB ℤ X F n :=
  QuotientAddGroup.congr _ _ (singularCocyclesAddEquiv X F n) (map_singularCocyclesAddEquiv X F n)

/-- The two descriptions of singular cohomology have the same rank over `ℤ`. -/
theorem finrank_singularCohomology_eq_finrank_singularCohomologyB (n : ℕ) :
    Module.finrank ℤ ((TopCat.of X).singularCohomology F n) =
      Module.finrank ℤ (singularCohomologyB ℤ X F n) :=
  (singularCohomologyAddEquiv X F n).toIntLinearEquiv.finrank_eq

/-- On a path-connected space `H^0(X; ℤ)` has rank `1`: the `0`-cocycles are the constants. -/
theorem finrank_singularCohomology_zero [PathConnectedSpace X] :
    Module.finrank ℤ ((TopCat.of X).singularCohomology ℤ 0) = 1 := by
  rw [finrank_singularCohomology_eq_finrank_singularCohomologyB,
    (singularCohomologyZeroEquivOfPathConnected ℤ X ℤ).finrank_eq, Module.finrank_self]

/-- The first integral cohomology of the torus `(ℝ/ℤ) × (ℝ/ℤ)` has rank `2`: the torus is
homeomorphic to `S¹ × S¹`, whose first cohomology is `ℤ × ℤ`. -/
theorem finrank_singularCohomology_one_torus :
    Module.finrank ℤ
      ((TopCat.of (UnitAddCircle × UnitAddCircle)).singularCohomology ℤ 1) = 2 := by
  have h : UnitAddCircle × UnitAddCircle ≃ₜ Circle × Circle :=
    (AddCircle.homeomorphCircle one_ne_zero).prodCongr (AddCircle.homeomorphCircle one_ne_zero)
  rw [finrank_singularCohomology_eq_finrank_singularCohomologyB,
    ← (singularCohomologyB.equivOfHomotopyEquiv ℤ ℤ 1 h.toHomotopyEquiv).finrank_eq,
    (singularCohomologyOneTorusEquiv ℤ ℤ).finrank_eq, Module.finrank_prod, Module.finrank_self]

/-- The second integral cohomology of the torus `(ℝ/ℤ) × (ℝ/ℤ)` has rank `1`. -/
theorem finrank_singularCohomology_two_torus :
    Module.finrank ℤ
      ((TopCat.of (UnitAddCircle × UnitAddCircle)).singularCohomology ℤ 2) = 1 := by
  rw [finrank_singularCohomology_eq_finrank_singularCohomologyB,
    AlgebraicTopology.finrank_singularCohomology_two_torus]

end TopCat
