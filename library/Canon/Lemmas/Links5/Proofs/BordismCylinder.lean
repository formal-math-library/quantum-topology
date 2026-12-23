/-
Cylinders of bordisms over the extended and over the topological simplices.
-/
import Canon.Bridge.Proofs.HigherBord.SmoothFamily.Restriction
import Canon.CobordismGeneral.Slices.Proofs.Suspension
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.Kan
import Canon.Published5.BordismCylinder

/-!
# Cylinders of bordisms and the suspension of families of bordisms

The cylinder `Published5.cylinder 1 p` of a smooth family of bordisms over the extended simplex is
`CobordismGeneral.Slices.suspBordism` of it, after restriction to the topological simplex.

## Main results

* `Published5.toOfDim_cylinder`: the two products with the interval agree.
-/

open HigherBord Canon.Bordism CobordismGeneral.Slices

namespace Published5

variable {n m l : ℕ} {k : Fin (n + 1) → ℕ}

/-- Restricted to the topological simplex, the cylinder of a tuple of disjoint bordisms is the
product with the interval of the restriction of the tuple. -/
theorem toOfDim_cylinder (p : StablePBordTuple n n m (fun i ↦ k (Fin.castAdd 1 i)) l) :
    (cylinder 1 p).toOfDim =
      (suspBordism (k := k) (BordismFamily.ofOfDim p.toOfDim)).toOfDim := by
  refine BordismFamilyOfDim.ext (funext fun i ↦ ?_) (funext fun β ↦ Set.ext fun q ↦ ?_)
  · induction i using Fin.lastCases with
    | last =>
      refine Eq.trans (congrArg IntSimplex.toFamily
        (withUnitIntervals_natAdd (k := k) 1 p.1.1 0)) (suspGrid_last (k := k) _).symm
    | cast i =>
      exact (congrArg IntSimplex.toFamily (withUnitIntervals_castAdd (k := k) 1 p.1.1 i)).trans
        (suspGrid_castSucc (k := k) (BordismFamily.ofOfDim p.toOfDim).intervals i).symm
  · exact ⟨fun h ↦ ⟨h.2 0, h.1⟩, fun h ↦ ⟨h.2, fun j ↦ by
      obtain rfl := Subsingleton.elim j 0
      exact h.1⟩⟩

end Published5
