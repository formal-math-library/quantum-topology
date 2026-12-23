import Canon.Lemmas.Links3.Proofs.SingularHomology.EulerChar
import Canon.Lemmas.Port.Topology.SingularHomology.EulerBridge

/-!
# The Euler characteristic by the homology of a space with a point added

`Port.HasEulerChar` reads the Euler characteristic of a space off the ranks of the reduced homology
of the space with a point added. It holds exactly when the rational homology of the space is finite
dimensional, vanishes in high degrees and has the official Euler characteristic.
-/

open Published3.Links.ReducedEuler

namespace Published3.Links.AddedPointEuler

/-- A space has Euler characteristic `χ` in the sense of the ranks of its reduced homology with a
point added exactly when its rational homology groups are finite-dimensional, vanish from some
degree on, and its official Euler characteristic is `χ`. -/
theorem hasEulerChar_agreement (X : Type) [TopologicalSpace X] (χ : ℤ) :
    Port.HasEulerChar X χ ↔ (∀ n, Module.Finite ℚ (RationalHomology X n)) ∧
      (∃ N, ∀ n ≥ N, Subsingleton (RationalHomology X n)) ∧
      AlgebraicTopology.eulerChar X = χ := by
  rw [← hasEulerChar_iff]
  have h : ∀ n, Module.rank ℤ (Port.ReducedHomology (X ⊕ Unit) n) =
      Module.rank ℤ (Canon.ReducedHomology (X ⊕ Unit) n) := by
    rintro (_ | n)
    · exact Port.rank_reducedHomology_addPoint.trans Canon.rank_reducedHomology_addPoint.symm
    · exact (Port.rank_reducedHomology_addPoint_succ n).trans
        (Canon.rank_reducedHomology_addPoint_succ n).symm
  simp only [Port.HasEulerChar, Canon.HasEulerChar, h]
  rfl

end Published3.Links.AddedPointEuler
