/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.ClosureCech
import Canon.Lemmas.OblomkovRozansky.FrameTowers

/-!
# The cover of the triples by the chart minors

The chart minors are functions of the triple fixed by the root subgroups and semi-invariant for the
torus, so they form a cover of the space of triples.  The cover of the restricted space by the
minors of the second frame is the one carried along the map that forgets `Y'`.

## Main definitions

* `OblomkovRozansky.tripleCover`: the cover of the triples.
* `OblomkovRozansky.restrictedTriple`: the map of the restricted space to the triples.

## Main results

* `OblomkovRozansky.closureCover_eq_pull`, `OblomkovRozansky.chainCover_closureCover_eq_pull`:
  the covers of the restricted space and of the chain spaces are carried from the triples.
-/

noncomputable section

open MatrixFactorization MatrixFactorization.BorelSpace

namespace OblomkovRozansky

open FreeTriple

variable {n : ℕ}

/-- A chart minor as a function fixed by the root subgroups. -/
def chartInvariant (w : ChartIndex n) : (freeTripleSpace n).rootInvariants :=
  ⟨fun p => evalAt p (chartFunction w),
    ⟨(chartFunction w).2, fun g p => by
      show evalAt (((g, 1, 1) : EquivGroup Unit n 1) • p) (chartFunction w) = _
      rw [show ((g, 1, 1) : EquivGroup Unit n 1) = 1 from rfl, one_smul]⟩,
    fun r t p => (evalAt_smul_chartMinor (rootSubgroup r t) p (ofLex w.1)).trans (by
      rw [chartWeight_rootSubgroup, one_mul])⟩

/-- The cover of the triples by the chart minors. -/
def tripleCover (n : ℕ) : (freeTripleSpace n).CoverFamily (ChartIndex n) where
  fn := chartInvariant
  weight w := ((coverCharacter {w}).comp (torusIncl Unit n 1))⁻¹
  fn_smul w s p := by
    have h := evalAt_smul_coverFunction {w} (torusIncl Unit n 1 s)⁻¹ p
    rw [show coverFunction {w} = chartFunction w from Finset.prod_singleton _ _] at h
    refine h.trans ?_
    rw [← map_inv, MonoidHom.inv_apply, ← map_inv, MonoidHom.comp_apply, coe_coverCharacter]
    rfl

theorem coe_tripleCover_weight (w : ChartIndex n) (s : ScaledTorus n 1) :
    ((tripleCover n).weight w s : ℂ) = (coverWeight {w} (torusIncl Unit n 1 s))⁻¹ := by
  simp [tripleCover, coe_coverCharacter]

/-- The map of the restricted space to the triples that forgets `Y'`. -/
def restrictedTriple (n : ℕ) : CopyMap (restrictedSpace n) (freeTripleSpace n) where
  toFun := RestrictedPoint.triple
  copies := id
  groupPart := MonoidHom.fst _ _
  groupPart_regular a _ := Algebra.subset_adjoin
    (Or.inl (Or.inl (Or.inl ⟨a, Algebra.mem_top, rfl⟩)))
  regular _ := triple_mem_restrictedRing
  map_smul h z := smul_triple h z

/-- The cover of the restricted space is carried from the triples. -/
theorem closureCover_eq_pull (n : ℕ) :
    closureCover n = CoverFamily.pull (restrictedTriple n) (tripleCover n) := by
  have hfn : (closureCover n).fn = (CoverFamily.pull (restrictedTriple n) (tripleCover n)).fn :=
    funext fun w => Subtype.ext (funext fun z => closureCover_fn_apply w z)
  have hw : (closureCover n).weight =
      (CoverFamily.pull (restrictedTriple n) (tripleCover n)).weight :=
    funext fun w => MonoidHom.ext fun s => Units.ext (by
      rw [coe_closureCover_weight]
      exact (coe_tripleCover_weight w _).symm)
  cases h₁ : closureCover n
  cases h₂ : CoverFamily.pull (restrictedTriple n) (tripleCover n)
  rw [h₁, h₂] at hfn hw
  cases hfn
  cases hw
  rfl

/-- The cover of a chain space is carried from the triples through every tower. -/
theorem chainCover_closureCover_eq_pull {l : ℕ} (ks : List (Fin l)) :
    chainCover (closureCover n) l =
      CoverFamily.pull (chainTower ks) (CoverFamily.pull (towerTriple ks) (tripleCover n)) := by
  rw [closureCover_eq_pull, chainCover]
  have hfn : (CoverFamily.pull (chainBase n l)
      (CoverFamily.pull (restrictedTriple n) (tripleCover n))).fn =
      (CoverFamily.pull (chainTower ks) (CoverFamily.pull (towerTriple ks) (tripleCover n))).fn :=
    funext fun w => Subtype.ext (funext fun z =>
      congrArg (fun p : FreeTriple n => evalAt p (chartFunction w))
        (towerPoint_chainTowerPoint ks z).symm)
  have hw : (CoverFamily.pull (chainBase n l)
      (CoverFamily.pull (restrictedTriple n) (tripleCover n))).weight =
      (CoverFamily.pull (chainTower ks)
        (CoverFamily.pull (towerTriple ks) (tripleCover n))).weight :=
    rfl
  cases h₁ : CoverFamily.pull (chainBase n l)
    (CoverFamily.pull (restrictedTriple n) (tripleCover n))
  cases h₂ : CoverFamily.pull (chainTower ks) (CoverFamily.pull (towerTriple ks) (tripleCover n))
  rw [h₁, h₂] at hfn hw
  cases hfn
  cases hw
  rfl

end OblomkovRozansky
