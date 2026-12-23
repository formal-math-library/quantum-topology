import Canon.Lemmas.Links3.Proofs.SpinSystem.TensorTower
import Canon.Lemmas.Links3.SpinSystem.ConditionalExpectation
import Canon.Lemmas.TensorTower.Lattice
import Canon.Published3.SpinSystem.JonesProjection

/-!
# Conditional expectations and Jones projections of the infinite tensor power

The isomorphism of the infinite tensor power `TensorTower n` of the proofs with the algebra of local
observables of the spin system with `n` levels at every natural number carries the conditional
expectations, the matrix units and the Jones projections to one another.

## Main results

* `Published3.Links.SpinSystem.towerEquiv_mem_supportedOn_Ico_iff`: the algebras of intervals.
* `Published3.Links.SpinSystem.towerEquiv_cond`: the conditional expectations.
* `Published3.Links.SpinSystem.towerEquiv_siteUnit`: the matrix units of a site.
* `Published3.Links.SpinSystem.towerEquiv_jonesAt`, `Published3.Links.SpinSystem.towerEquiv_jones`:
  the projections onto the maximally entangled vectors.
-/

open Quantum.Lattice TensorTower

namespace Published3.Links.SpinSystem

variable {n : ℕ}

/-- **Algebras of intervals.** The isomorphism carries the subalgebras of the sites `i, …, j - 1` to
one another. -/
theorem towerEquiv_mem_supportedOn_Ico_iff (i j : ℕ) (a : TensorTower n) :
    towerEquiv n a ∈ LocalObservables.supportedOn (Finset.Ico i j) ↔ a ∈ interval n i j :=
  towerEquiv_mem_supportedOn_iff a

/-- **Conditional expectations.** The isomorphism carries the conditional expectations onto the
algebra of a finite set of sites to one another. -/
theorem towerEquiv_cond [NeZero n] (S : Finset ℕ) (a : TensorTower n) :
    towerEquiv n (cond S a) = LocalObservables.condExp S (towerEquiv n a) := by
  refine (LocalObservables.eq_condExp_iff _ _).2
    ⟨(towerEquiv_mem_supportedOn_iff _).2 (cond_mem_loc S a), fun c hc => ?_⟩
  obtain ⟨b, rfl⟩ : ∃ b, towerEquiv n b = c := (towerEquiv n).surjective c
  rw [← map_mul, ← map_mul, normalizedTrace_towerEquiv, normalizedTrace_towerEquiv]
  exact tr_cond_mul S a ((towerEquiv_mem_supportedOn_iff b).1 hc)

/-- **Conditional expectations onto the algebras of intervals.** The isomorphism carries them to one
another. -/
theorem towerEquiv_intervalCond [NeZero n] (i j : ℕ) (a : TensorTower n) :
    towerEquiv n (intervalCond i j a) =
      LocalObservables.condExp (Finset.Ico i j) (towerEquiv n a) :=
  towerEquiv_cond _ a

/-- **Matrix units.** The isomorphism carries the matrix units at a site to one another. -/
theorem towerEquiv_siteUnit (a : ℕ) (k l : Fin n) :
    towerEquiv n (siteUnit a k l) = LocalObservables.matrixUnit a k l := by
  refine (towerEquiv_of _).trans (congrArg (LocalObservables.of {a})
    (opMatrix_injective (Matrix.ext fun p q => ?_)))
  rw [opMatrix_locEquiv, opMatrix_productOp]
  simp only [Matrix.single_apply, Fintype.prod_boole, forall_and, funext_iff]
  rfl

/-- **Maximally entangled vectors.** The isomorphism carries the projections onto the maximally
entangled vector of two sites to one another. -/
theorem towerEquiv_jonesAt (a b : ℕ) :
    towerEquiv n (jonesAt a b) = LocalObservables.entangledProjection a b := by
  simp only [jonesAt, pairSum, LocalObservables.entangledProjection, map_smul, map_sum, map_mul,
    towerEquiv_siteUnit]

/-- **Jones projections.** The isomorphism carries the Jones projections to one another. The proofs
number them from `1` and put `0` at the index `0`. -/
theorem towerEquiv_jones (j : ℕ) :
    towerEquiv n (jones n j) = if j = 0 then 0 else TensorPower.jonesProjection (j - 1) := by
  rcases j with _ | j
  · simp [jones]
  · rw [jones_of_pos (Nat.le_add_left 1 j), towerEquiv_jonesAt, if_neg j.succ_ne_zero]
    rfl

end Published3.Links.SpinSystem
