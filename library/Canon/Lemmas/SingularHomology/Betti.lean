import Canon.AlgebraicTopology.BettiNumber
import Canon.Lemmas.SingularHomology.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

/-!
# Values of Betti numbers

Lemmas on `AlgebraicTopology.bettiNumber`, read off the lemmas on Mathlib's singular homology
in `Canon.Lemmas.SingularHomology.Basic`.

* The Betti number, defined as the dimension of `ℚ ⊗ H_n(X; ℤ)`, is the rank of the
  `ℤ`-module `H_n(X; ℤ)`, and its natural number is the `finrank`: `bettiNumber_eq_rank`,
  `toNat_bettiNumber`.  A linear equivalence from the homology group computes it:
  `bettiNumber_eq_rank_of_linearEquiv`, `toNat_bettiNumber_eq_finrank_of_linearEquiv`.
* Invariance under homotopy equivalences, the zeroth Betti number as the number of path
  components, and the vanishing of the higher Betti numbers of contractible and of totally
  disconnected spaces.
-/

universe u v

namespace AlgebraicTopology

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- The Betti number is the rank of the `ℤ`-module `H_n(X; ℤ)`: tensoring with `ℚ` does not
change the rank. -/
theorem bettiNumber_eq_rank (n : ℕ) (X : Type u) [TopologicalSpace X] :
    bettiNumber n X = Module.rank ℤ (((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) :=
  (TensorProduct.isBaseChange ℤ _ ℚ).rank_eq

/-- The natural number of a Betti number is the `finrank` of the `ℤ`-module `H_n(X; ℤ)`; both
are `0` when the rank is infinite. -/
theorem toNat_bettiNumber (n : ℕ) (X : Type u) [TopologicalSpace X] :
    (bettiNumber n X).toNat = Module.finrank ℤ (((singularHomologyFunctor (ModuleCat.{u} ℤ)
      n).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) :=
  congrArg Cardinal.toNat (bettiNumber_eq_rank n X)

/-- A linear equivalence from `H_n(X; ℤ)` onto a module in the same universe computes the
Betti number as a rank. -/
theorem bettiNumber_eq_rank_of_linearEquiv {n : ℕ} {M : Type u} [AddCommGroup M] [Module ℤ M]
    (e : (((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) ≃ₗ[ℤ] M) :
    bettiNumber n X = Module.rank ℤ M :=
  (bettiNumber_eq_rank n X).trans e.rank_eq

/-- A linear equivalence from `H_n(X; ℤ)` onto a module in any universe computes the Betti
number as a rank, up to the lift of universes. -/
theorem lift_bettiNumber_eq_lift_rank_of_linearEquiv {n : ℕ} {M : Type v} [AddCommGroup M]
    [Module ℤ M]
    (e : (((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) ≃ₗ[ℤ] M) :
    Cardinal.lift.{v} (bettiNumber n X) = Cardinal.lift.{u} (Module.rank ℤ M) := by
  rw [bettiNumber_eq_rank]
  exact e.lift_rank_eq

/-- A linear equivalence from `H_n(X; ℤ)` onto a module in any universe computes the natural
number of the Betti number as a `finrank`. -/
theorem toNat_bettiNumber_eq_finrank_of_linearEquiv {n : ℕ} {M : Type v} [AddCommGroup M]
    [Module ℤ M]
    (e : (((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) ≃ₗ[ℤ] M) :
    (bettiNumber n X).toNat = Module.finrank ℤ M :=
  (toNat_bettiNumber n X).trans e.finrank_eq

/-- A linear equivalence from `H_n(X; ℤ)` onto a finitely generated module in any universe
computes the Betti number as a `finrank`. -/
theorem bettiNumber_eq_finrank_of_linearEquiv {n : ℕ} {M : Type v} [AddCommGroup M] [Module ℤ M]
    [Module.Finite ℤ M]
    (e : (((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) ≃ₗ[ℤ] M) :
    bettiNumber n X = Module.finrank ℤ M := by
  have h := lift_bettiNumber_eq_lift_rank_of_linearEquiv e
  rw [← Module.finrank_eq_rank, Cardinal.lift_natCast] at h
  exact Cardinal.lift_eq_nat_iff.1 h

/-- The Betti number vanishes when the homology group is trivial. -/
theorem bettiNumber_eq_zero_of_subsingleton (n : ℕ) (X : Type u) [TopologicalSpace X]
    [Subsingleton (((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))] :
    bettiNumber n X = 0 := by
  rw [bettiNumber_eq_rank]
  exact rank_subsingleton' ℤ _

/-- The rank of the abelian group of finitely supported functions `ι →₀ ULift ℤ` is the
cardinal of `ι`. -/
theorem rank_finsupp_ulift_int (ι : Type u) :
    Module.rank ℤ (ι →₀ ULift.{u} ℤ) = Cardinal.mk ι :=
  (((Finsupp.basisSingleOne (R := ℤ) (ι := ι)).map (Finsupp.mapRange.linearEquiv
    (ULift.moduleEquiv (R := ℤ) (M := ℤ)).symm)).mk_eq_rank'').symm

/-- The `finrank` of the abelian group of finitely supported functions `ι →₀ ULift ℤ` is the
number of elements of `ι` (both are `0` when `ι` is infinite). -/
theorem finrank_finsupp_ulift_int (ι : Type u) :
    Module.finrank ℤ (ι →₀ ULift.{u} ℤ) = Nat.card ι :=
  Module.finrank_eq_nat_card_basis
    ((Finsupp.basisSingleOne (R := ℤ) (ι := ι)).map
      (Finsupp.mapRange.linearEquiv (ULift.moduleEquiv (R := ℤ) (M := ℤ)).symm))

/-- Homotopy equivalent spaces have the same Betti numbers. -/
theorem bettiNumber_eq_of_homotopyEquiv (n : ℕ) (e : ContinuousMap.HomotopyEquiv X Y) :
    bettiNumber n X = bettiNumber n Y := by
  rw [bettiNumber_eq_rank, bettiNumber_eq_rank]
  exact (singularHomologyLinearEquivOfHomotopyEquiv (ModuleCat.of ℤ (ULift.{u} ℤ)) n e).rank_eq

/-- The zeroth Betti number is the cardinal of the set of path components. -/
theorem bettiNumber_zero_eq_mk_zerothHomotopy (X : Type u) [TopologicalSpace X] :
    bettiNumber 0 X = Cardinal.mk (ZerothHomotopy X) := by
  rw [bettiNumber_eq_rank]
  exact (singularHomologyZeroLinearEquiv (ModuleCat.of ℤ (ULift.{u} ℤ)) X).rank_eq.trans
    (rank_finsupp_ulift_int (ZerothHomotopy X))

/-- The natural number of the zeroth Betti number is the number of path components (both are
`0` when there are infinitely many path components). -/
theorem toNat_bettiNumber_zero_eq_card_zerothHomotopy (X : Type u) [TopologicalSpace X] :
    (bettiNumber 0 X).toNat = Nat.card (ZerothHomotopy X) :=
  congrArg Cardinal.toNat (bettiNumber_zero_eq_mk_zerothHomotopy X)

/-- The zeroth Betti number of a path-connected space is `1`. -/
theorem bettiNumber_zero_of_pathConnectedSpace (X : Type u) [TopologicalSpace X]
    [PathConnectedSpace X] : bettiNumber 0 X = 1 := by
  rw [bettiNumber_zero_eq_mk_zerothHomotopy]
  obtain ⟨⟨x⟩, h⟩ := pathConnectedSpace_iff_zerothHomotopy.1 ‹PathConnectedSpace X›
  exact Cardinal.eq_one_iff_unique.2 ⟨h, ⟨x⟩⟩

/-- The zeroth Betti number of a totally disconnected space is the cardinal of its set of
points. -/
theorem bettiNumber_zero_of_totallyDisconnectedSpace (X : Type u) [TopologicalSpace X]
    [TotallyDisconnectedSpace X] : bettiNumber 0 X = Cardinal.mk X := by
  rw [bettiNumber_eq_rank]
  exact (singularHomologyZeroLinearEquivOfTotallyDisconnected
    (ModuleCat.of ℤ (ULift.{u} ℤ)) X).rank_eq.trans (rank_finsupp_ulift_int X)

/-- The natural number of the zeroth Betti number of a totally disconnected space is its number
of points (both are `0` when the space is infinite). -/
theorem toNat_bettiNumber_zero_of_totallyDisconnectedSpace (X : Type u) [TopologicalSpace X]
    [TotallyDisconnectedSpace X] : (bettiNumber 0 X).toNat = Nat.card X :=
  congrArg Cardinal.toNat (bettiNumber_zero_of_totallyDisconnectedSpace X)

/-- The Betti numbers of a totally disconnected space vanish in positive degrees. -/
theorem bettiNumber_of_totallyDisconnectedSpace {n : ℕ} (hn : n ≠ 0) (X : Type u)
    [TopologicalSpace X] [TotallyDisconnectedSpace X] : bettiNumber n X = 0 :=
  haveI := subsingleton_singularHomology_of_totallyDisconnectedSpace
    (ModuleCat.of ℤ (ULift.{u} ℤ)) hn X
  bettiNumber_eq_zero_of_subsingleton n X

/-- The Betti numbers of a contractible space vanish in positive degrees. -/
theorem bettiNumber_of_contractibleSpace {n : ℕ} (hn : n ≠ 0) (X : Type u)
    [TopologicalSpace X] [ContractibleSpace X] : bettiNumber n X = 0 :=
  haveI := subsingleton_singularHomology_of_contractibleSpace
    (ModuleCat.of ℤ (ULift.{u} ℤ)) hn X
  bettiNumber_eq_zero_of_subsingleton n X

end AlgebraicTopology
