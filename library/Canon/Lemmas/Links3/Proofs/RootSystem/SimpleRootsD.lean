import Canon.Lemmas.LieAlgebra.Classification.ClassicalD
import Canon.Published3.RootSystem.SimpleRootsD

/-!
# The simple roots of type `D`, twice

The proofs about the classification of Lie algebras have the simple roots of type `D` as vectors of
integers, or with coordinates in any ring.  They have the coordinates of the official simple roots.

## Main results

* `Published3.Links.SimpleRootsD.ofLp_simpleRootD`: the real coordinates.
* `Published3.Links.SimpleRootsD.simpleRootD_apply`: the integer coordinates, which give those in
  any ring (`CartanMatrix.intCast_simpleRootD`).
-/

namespace Published3.Links.SimpleRootsD

variable (m : ℕ) (i : Fin (m + 2))

/-- **The real coordinates of the official simple roots are those of the proofs.** -/
theorem ofLp_simpleRootD : (simpleRootD m i).ofLp = CartanMatrix.simpleRootD ℝ m i := by
  induction i using Fin.lastCases with
  | last => simp [simpleRootD]
  | cast i => simp [simpleRootD]

/-- **The official simple roots have the integer coordinates of the proofs.** -/
theorem simpleRootD_apply (j : Fin (m + 2)) :
    simpleRootD m i j = (CartanMatrix.simpleRootD ℤ m i j : ℤ) := by
  rw [CartanMatrix.intCast_simpleRootD, ofLp_simpleRootD]

end Published3.Links.SimpleRootsD
