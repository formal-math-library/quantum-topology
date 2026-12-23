import Canon.Lemmas.Links3.Proofs.SpinSystem.TensorTower
import Canon.Lemmas.Links3.SpinSystem.Relabel
import Canon.Lemmas.TensorTower.TemperleyLieb

/-!
# Moving the sites of the infinite tensor power

The proofs move the tensor factors of the infinite tensor power `TensorTower n` along an injection
of the sites by re-indexing matrices. Under the isomorphism with the local observables of the spin
system with `n` levels at every natural number, this is the homomorphism that moves the sites there.

## Main results

* `Published3.Links.SpinSystem.locEquiv_relabelFun`: the operators of a finite set of sites.
* `Published3.Links.SpinSystem.towerEquiv_relabel`: the whole infinite tensor power.
* `Published3.Links.SpinSystem.towerEquiv_shift`: the shift by one site.
-/

open Quantum.Lattice Published3.SpinSystem

namespace Published3.Links.SpinSystem

variable {n : ℕ}

/-- **Local algebras.** The matrix with moved sites is the matrix of the moved operator. -/
theorem locEquiv_relabelFun (φ : ℕ ↪ ℕ) (T : Finset ℕ) (x : TensorTower.Loc n T) :
    locEquiv n (T.map φ) (TensorTower.relabelFun φ T x) =
      moveSites (d := fun _ => n) φ T (locEquiv n T x) := by
  refine opMatrix_injective (Matrix.ext fun u v => ?_)
  rw [opMatrix_moveSites, opMatrix_locEquiv, opMatrix_locEquiv]
  rfl

/-- **Moving the sites.** The isomorphism of the infinite tensor powers carries the endomorphisms
that move the tensor factors along an injection of the sites to one another. -/
theorem towerEquiv_relabel (φ : ℕ ↪ ℕ) (a : TensorTower n) :
    towerEquiv n (TensorTower.relabel φ a) =
      LocalObservables.relabel (d := fun _ => n) φ (towerEquiv n a) := by
  obtain ⟨T, x, rfl⟩ := TensorTower.exists_of a
  exact congrArg (LocalObservables.of (T.map φ)) (locEquiv_relabelFun φ T x)

/-- **Shift.** The isomorphism of the infinite tensor powers carries the shifts by one site to one
another. -/
theorem towerEquiv_shift (a : TensorTower n) :
    towerEquiv n (TensorTower.shift n a) = TensorPower.shift n (towerEquiv n a) :=
  towerEquiv_relabel _ a

end Published3.Links.SpinSystem
