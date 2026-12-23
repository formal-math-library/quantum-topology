/-
The bounds on the arrow polynomial of a virtual link, from invariance and the bounds per diagram.
-/
import Canon.Lemmas.Virtual.Arrow.DiagramLoops
import Canon.Virtual.SupportingGenus

/-!
# From diagrams to virtual links

If the arrow polynomial is the same on the diagrams equivalent to `X`, the bounds that hold for
each diagram give bounds by the invariants that minimise over these diagrams.

## Main results

* `Virtual.OrientedDiagram.kDegree_le_virtualCrossingNumber_of_invariant`: the virtual crossings.
* `Virtual.OrientedDiagram.one_le_supportingGenus_of_invariant`: the supporting genus.
-/

namespace Virtual.OrientedDiagram

/-- An arrow polynomial that is constant on a class of diagrams has `k`-degree at most the virtual
crossing number of the class. -/
theorem kDegree_le_virtualCrossingNumber_of_invariant (X Y : OrientedDiagram)
    (hinv : ∀ Z, X.Equivalent Z → X.arrowPolynomial = Z.arrowPolynomial) (h : X.Equivalent Y) :
    kDegree Y.arrowPolynomial ≤ X.virtualCrossingNumber := by
  obtain ⟨Z, hZ, hk⟩ := Nat.sInf_mem (s := {k | ∃ Z, X.Equivalent Z ∧ Z.numVirtual = k})
    ⟨X.numVirtual, X, Relation.EqvGen.refl X, rfl⟩
  rw [← hinv Y h, hinv Z hZ]
  exact Z.kDegree_arrowPolynomial_le_numVirtual.trans (le_of_eq hk)

/-- If no state of a diagram of genus zero has an arrow number and the arrow polynomial is constant
on a class, positive `k`-degree forces positive supporting genus and a virtual crossing in every
diagram. -/
theorem one_le_supportingGenus_of_invariant (X : OrientedDiagram)
    (hinv : ∀ Z, X.Equivalent Z → X.arrowPolynomial = Z.arrowPolynomial)
    (hgenus : ∀ Z : OrientedDiagram, Z.genus = 0 → ∀ s : Z.State,
      (Arrow.loopSums Z.code.edgePerm (Z.smoothPerm s)
        (Arrow.smoothWeight Z.code Z.orientation (Z.smoothPerm s))).sum = 0)
    (hk : 1 ≤ kDegree X.arrowPolynomial) :
    1 ≤ X.supportingGenus ∧ X.virtualCrossingNumber ≠ 0 := by
  refine ⟨?_, fun h0 => ?_⟩
  · by_contra hlt
    obtain ⟨Z, hZ, hg⟩ := Nat.sInf_mem (s := {g | ∃ Z, X.Equivalent Z ∧ Z.genus = g})
      ⟨X.genus, X, Relation.EqvGen.refl X, rfl⟩
    have hg0 : Z.genus = 0 := hg.trans (Nat.lt_one_iff.1 (not_le.1 hlt))
    have hle := Z.kDegree_arrowPolynomial_le (b := 0) fun s => (hgenus Z hg0 s).le
    rw [← hinv Z hZ] at hle
    omega
  · have hle := kDegree_le_virtualCrossingNumber_of_invariant X X hinv (Relation.EqvGen.refl X)
    omega

end Virtual.OrientedDiagram
