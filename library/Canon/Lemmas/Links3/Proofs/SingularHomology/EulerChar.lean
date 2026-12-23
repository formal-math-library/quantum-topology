import Canon.AlgebraicTopology.TQFT.FiniteGauge.Quinn.EulerChar
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerBridge

/-!
# The Euler characteristic by reduced homology

A proof of the library says that a space has Euler characteristic `χ` when the integral reduced
homology groups of the space with a point added have finite ranks, zero from some degree on, with
alternating sum `χ`. The official Euler characteristic is the alternating sum of the dimensions of
the rational homology groups. Both read the same numbers: the first notion holds exactly when all
rational homology groups are finite-dimensional, almost all are zero, and the official Euler
characteristic is `χ`.

## Main results

* `Published3.Links.ReducedEuler.rank_reducedHomology_addPoint_eq_natCast_iff`
* `Published3.Links.ReducedEuler.hasEulerChar_iff`
-/

noncomputable section

open CategoryTheory AlgebraicTopology Module

namespace Published3.Links.ReducedEuler

variable (X : Type) [TopologicalSpace X]

/-- The rational homology group in degree `n` that the official Euler characteristic reads. -/
abbrev RationalHomology (n : ℕ) : ModuleCat.{0} ℚ :=
  ((singularHomologyFunctor (ModuleCat.{0} ℚ) n).obj (ModuleCat.of ℚ (ULift.{0} ℚ))).obj
    (TopCat.of X)

variable {X}

/-- The integral reduced homology of a space with a point added has the finite rank `r` exactly
when the rational homology of the space has the dimension `r`. -/
theorem rank_reducedHomology_addPoint_eq_natCast_iff {n r : ℕ} :
    Module.rank ℤ (Canon.ReducedHomology (X ⊕ Unit) n) = r ↔
      Module.rank ℚ (RationalHomology X n) = r := by
  have h₁ : Module.rank ℤ (Canon.ReducedHomology (X ⊕ Unit) n) =
      Module.rank ℤ (Canon.singularHomology n X) := by
    cases n with
    | zero =>
      exact Canon.rank_reducedHomology_addPoint.trans (Canon.rank_singularHomology_zero X ℤ).symm
    | succ n => exact Canon.rank_reducedHomology_addPoint_succ n
  have h₂ : Module.rank ℚ (RationalHomology X n) = Module.rank ℚ
      (((singularHomologyFunctor (ModuleCat.{0} ℚ) n).obj (ModuleCat.of ℚ ℚ)).obj (TopCat.of X)) :=
    (((singularHomologyFunctor _ n).mapIso
      (ULift.moduleEquiv (R := ℚ) (M := ℚ)).toModuleIso).app _).toLinearEquiv.rank_eq
  have h₃ := Canon.bettiNumber_rat_eq_rank X n
  rw [h₁, h₂, ← Cardinal.toENat_eq_natCast, ← h₃, ← Cardinal.toENat_eq_natCast]
  rfl

/-- A space has Euler characteristic `χ` in the sense of reduced homology exactly when its
rational homology groups are finite-dimensional, vanish from some degree on, and its official
Euler characteristic is `χ`. -/
theorem hasEulerChar_iff {χ : ℤ} :
    Canon.HasEulerChar X χ ↔ (∀ n, Module.Finite ℚ (RationalHomology X n)) ∧
      (∃ N, ∀ n ≥ N, Subsingleton (RationalHomology X n)) ∧
      AlgebraicTopology.eulerChar X = χ := by
  have key {r : ℕ → ℕ} {N : ℕ} (hr : ∀ n, Module.rank ℚ (RationalHomology X n) = r n)
      (hN : ∀ n ≥ N, r n = 0) : AlgebraicTopology.eulerChar X = Canon.alternatingRankSum r N := by
    have hfr (n : ℕ) : finrank ℚ (RationalHomology X n) = r n := finrank_eq_of_rank_eq (hr n)
    have e : AlgebraicTopology.eulerChar X = ∑ᶠ n, (-1) ^ n * (r n : ℤ) :=
      finsum_congr fun n => by
        rw [← hfr]
        simp
    rw [e]
    refine finsum_eq_sum_of_support_subset (s := Finset.range N) _ fun n hn => ?_
    by_contra h
    exact hn (by simp [hN n (not_lt.1 (mt Finset.mem_range.2 h))])
  constructor
  · rintro ⟨r, N, hr, hN, rfl⟩
    simp only [rank_reducedHomology_addPoint_eq_natCast_iff] at hr
    refine ⟨fun n => Module.rank_lt_aleph0_iff.1 (hr n ▸ Cardinal.natCast_lt_aleph0),
      ⟨N, fun n hn => ?_⟩, key hr hN⟩
    rw [← rank_zero_iff (R := ℚ), hr, hN n hn, Nat.cast_zero]
  · rintro ⟨hfin, ⟨N, hN⟩, rfl⟩
    have hr (n : ℕ) : Module.rank ℚ (RationalHomology X n) = finrank ℚ (RationalHomology X n) :=
      (finrank_eq_rank _ _).symm
    have hN' : ∀ n ≥ N, finrank ℚ (RationalHomology X n) = 0 := fun n hn =>
      have := hN n hn
      finrank_zero_of_subsingleton
    exact ⟨_, N, fun n => rank_reducedHomology_addPoint_eq_natCast_iff.2 (hr n), hN',
      (key hr hN').symm⟩

end Published3.Links.ReducedEuler
