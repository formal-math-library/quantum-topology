/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.ClosureCech
import Canon.Lemmas.OblomkovRozansky.FactorisationFiniteness
import Canon.Lemmas.OblomkovRozansky.FinitenessSupport
import Canon.Lemmas.OblomkovRozansky.TowerBottom
import Canon.Lemmas.OblomkovRozansky.TowerFiniteness
import Canon.Lemmas.OblomkovRozansky.TowerTransfer
import Canon.OblomkovRozansky.BraidFactorization
import Mathlib.RingTheory.FiniteType

/-!
# Finiteness of the homology of braids

The homology of a word in a unit and crossings is finite-dimensional in each degree.  It is the
Čech homology, on the cover by the charts of the triple, of the unfolded closure on a chain space,
whose ring of functions is Noetherian; that is supported where all slots agree, so it comes from
the towers of frames over the triples, where finiteness holds.

## Main results

* `OblomkovRozansky.finiteDimensional_braidHomology`: the homology of a word in a unit and
  crossings is finite-dimensional in each degree.
* `OblomkovRozansky.isNoetherianRing_chainRing`.
* `OblomkovRozansky.finiteDimensional_braidHomology_of_cech`.
* `OblomkovRozansky.finiteDimensional_braidHomology_of_supported`: it suffices that modules on a
  chain space supported on the equal slots have finite-dimensional homology.
* `OblomkovRozansky.finiteDimensional_braidHomology_of_tower`: it suffices that modules on the
  tower of all frames over the triples have finite-dimensional homology.
-/

noncomputable section

open MatrixFactorization

namespace OblomkovRozansky

variable {n : ℕ}

/-- The functions on a chain space are Noetherian. -/
theorem isNoetherianRing_chainRing (n l : ℕ) : IsNoetherianRing (chainSpace n l).ring :=
  have : Algebra.FiniteType ℂ (chainRing n l) :=
    (Subalgebra.fg_iff_finiteType _).1 (fg_chainRing n l)
  Algebra.FiniteType.isNoetherianRing ℂ _

/-- The homology of a braid is finite-dimensional when the Čech homology of its closure on the
charts of the triple is. -/
theorem finiteDimensional_braidHomology_of_cech
    (U : MixedFactorization (configurationSpace n 2) (potential n))
    (P N : Fin (n - 1) → MixedFactorization (configurationSpace n 2) (potential n))
    (w : List (Fin (n - 1) × Bool)) (k : ℕ) (q t : ℤ) (ε : ZMod 2)
    (h : FiniteDimensional ℂ ((((restrictToClosureObj (braidFactorization U P N w)).tensorObj
      (EquivariantFactorization.constantObj (restrictedSpace n) (exteriorDualRep n k)
        (isRationalRep_exteriorDualRep k))).cechModule (closureCover n)).Homology Finset.univ
          (cochainDegree n 1 q t ε))) :
    FiniteDimensional ℂ (BraidHomology U P N w k q t ε) := by
  obtain ⟨e⟩ := nonempty_hypercohomology_tensorExteriorDual_equiv
    (restrictToClosureObj (braidFactorization U P N w)) q t ε k
  have := h
  exact e.symm.finiteDimensional

/-- **Reduction to supported modules.** The homology of a word in a unit and crossings is
finite-dimensional as soon as every module with operators of the roots on the chain space, killed
by the gaps of the slots, has finite-dimensional homology on the charts of the triple. -/
theorem finiteDimensional_braidHomology_of_supported
    (U : MixedFactorization (configurationSpace n 2) (potential n))
    (P N : Fin (n - 1) → MixedFactorization (configurationSpace n 2) (potential n))
    (hU : IsUnitFactorization U) (hP : ∀ i, IsPositiveCrossing i (P i))
    (hN : ∀ i, IsNegativeCrossing i (N i)) (w : List (Fin (n - 1) × Bool))
    (hM : ∀ M : RootModule (chainSpace n w.length),
      (∀ (s : Fin (w.length + 1)) (i j : Fin n) (m : M.carrier),
        letI := M.toRootOperators.module
        slotGap s i j • m = 0) →
      ∀ c, FiniteDimensional ℂ
        ((M.formsModule (chainCover (closureCover n) w.length)).Homology Finset.univ c))
    (k : ℕ) (q t : ℤ) (ε : ZMod 2) : FiniteDimensional ℂ (BraidHomology U P N w k q t ε) := by
  refine finiteDimensional_braidHomology_of_cech U P N w k q t ε ?_
  obtain ⟨Z, hZ, hnull, h⟩ := exists_finite_unfold U P N
    (finiteDimensional_of_isKoszulStabilisation hU)
    (fun i => finiteDimensional_of_isKoszulStabilisation (hP i))
    (fun i => finiteDimensional_of_isKoszulStabilisation (hN i)) w k
  obtain ⟨e⟩ := h (closureCover n) q t ε
  have := isNoetherianRing_chainRing n w.length
  have := Z.finiteDimensional_cechModule_homology (chainCover (closureCover n) w.length) rfl
    (I := Finset.univ)
    (hM (Z.homologyModule rfl) fun s i j m =>
      Z.smul_homologyModule_eq_zero rfl (g := slotGap s i j) (hnull s i j) m)
    (cochainDegree n (w.length + 1) q t ε)
  exact e.symm.finiteDimensional

/-- **Reduction to the tower of frames.** The homology of a word in a unit and crossings is
finite-dimensional as soon as every module with operators of the roots on the tower of all its
frames over the triples has finite-dimensional homology on the chart minors. -/
theorem finiteDimensional_braidHomology_of_tower
    (U : MixedFactorization (configurationSpace n 2) (potential n))
    (P N : Fin (n - 1) → MixedFactorization (configurationSpace n 2) (potential n))
    (hU : IsUnitFactorization U) (hP : ∀ i, IsPositiveCrossing i (P i))
    (hN : ∀ i, IsNegativeCrossing i (N i)) (w : List (Fin (n - 1) × Bool))
    (hM : ∀ (M : RootModule (frameTower n w.length (List.finRange w.length))) c,
      FiniteDimensional ℂ ((M.formsModule (BorelSpace.CoverFamily.pull
        (towerTriple (List.finRange w.length)) (tripleCover n))).Homology Finset.univ c))
    (k : ℕ) (q t : ℤ) (ε : ZMod 2) : FiniteDimensional ℂ (BraidHomology U P N w k q t ε) :=
  finiteDimensional_braidHomology_of_supported U P N hU hP hN w
    (fun M hJ c => by
      rw [chainCover_closureCover_eq_pull (List.finRange w.length)]
      exact finiteDimensional_homology_of_tower M hJ (tripleCover n) Finset.univ c (hM · c))
    k q t ε

/-- **Finiteness.** The homology of a word in a unit and crossings is finite-dimensional in each
degree. -/
theorem finiteDimensional_braidHomology
    (U : MixedFactorization (configurationSpace n 2) (potential n))
    (P N : Fin (n - 1) → MixedFactorization (configurationSpace n 2) (potential n))
    (hU : IsUnitFactorization U) (hP : ∀ i, IsPositiveCrossing i (P i))
    (hN : ∀ i, IsNegativeCrossing i (N i)) (w : List (Fin (n - 1) × Bool))
    (k : ℕ) (q t : ℤ) (ε : ZMod 2) : FiniteDimensional ℂ (BraidHomology U P N w k q t ε) :=
  finiteDimensional_braidHomology_of_tower U P N hU hP hN w
    (fun M c => finiteDimensional_homology_tower (tripleCover n) Finset.univ
      finiteDimensional_homology_bottom (List.finRange w.length) (List.nodup_finRange _) M c)
    k q t ε

end OblomkovRozansky
