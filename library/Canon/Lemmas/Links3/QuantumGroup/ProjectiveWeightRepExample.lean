/-
Graded modules of finite rank.
-/
import Canon.Lemmas.Links3.QuantumGroup.WeightRepExample
import Canon.Published3.QuantumGroup.ProjectiveWeightRep

/-!
# Graded modules of finite rank

* `Published3.QuantumGroup.ProjectiveWeightRep.torusRep k q w`: the module `kⁿ` whose basis vectors
  have the weights `w j`, among the finitely generated projective weight representations.
-/

universe u

namespace Published3.QuantumGroup.ProjectiveWeightRep

open _root_.QuantumGroup

/-- The weight representation `kⁿ` of a torus with the weights `w 0, …, w (n - 1)`. -/
def torusRep (k : Type u) [CommRing k] (q : kˣ) {X : Type*} [AddCommGroup X] {n : ℕ} (w : Fin n → X) :
    ProjectiveWeightRep (C := WeightRep.noRoots) (α := fun i : Empty => (i.elim : X))
      (h := fun i => i.elim) (fun i => i.elim) k q :=
  ⟨WeightRep.torusRep k q w, inferInstanceAs (Module.Finite k (Fin n → k)),
    inferInstanceAs (Module.Projective k (Fin n → k))⟩

end Published3.QuantumGroup.ProjectiveWeightRep
