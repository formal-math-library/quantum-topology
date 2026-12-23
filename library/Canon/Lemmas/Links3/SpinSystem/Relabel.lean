import Canon.Published3.SpinSystem.Relabel

/-!
# The moved operators of finite sets of sites

* `Published3.LocalObservables.relabel_of`: what an injection of the sites does to the operators of
  a finite set of sites.
* `Published3.LocalObservables.of_congr`: operators of equal sets of sites with equal matrices.
* `Published3.TensorPower.shift_of`: the shift of the operators of a finite set of sites.
-/

open Quantum.Lattice Published3.SpinSystem

namespace Published3

variable {V W : Type*} [DecidableEq V] [DecidableEq W] {d : W → ℕ}

/-- The operators of a finite set of sites are moved to the image of the set. -/
theorem LocalObservables.relabel_of (φ : V ↪ W) (X : Finset V)
    (a : VolumeOp (fun x => d (φ x)) X) :
    relabel φ (of X a) = of (X.map φ) (moveSites φ X a) :=
  rfl

/-- Operators of equal sets of sites with the same matrix entries are the same local observable. -/
theorem LocalObservables.of_congr {X Y : Finset W} (h : X = Y) {a : VolumeOp d X} {b : VolumeOp d Y}
    (hab : ∀ u v : ∀ y : ↥Y, Fin (d y), opMatrix a (fun x => u ⟨x, h ▸ x.2⟩)
      (fun x => v ⟨x, h ▸ x.2⟩) = opMatrix b u v) : of X a = of Y b := by
  subst h
  exact congrArg (of X) (opMatrix_injective (Matrix.ext hab))

/-- The operators of a finite set of sites are shifted to the next sites. -/
theorem TensorPower.shift_of {n : ℕ} (X : Finset ℕ) (a : VolumeOp (fun _ => n) X) :
    shift n (LocalObservables.of X a) = LocalObservables.of (d := fun _ => n)
      (X.map (addRightEmbedding 1)) (moveSites (d := fun _ => n) (addRightEmbedding 1) X a) :=
  rfl

end Published3
