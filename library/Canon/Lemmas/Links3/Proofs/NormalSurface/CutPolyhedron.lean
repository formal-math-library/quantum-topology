import Canon.Published3.NormalSurface.CutPolyhedron

/-!
# Polyhedra cut along normal surfaces

The cells of a polyhedron cut along flat discs are studied in the proofs with the very conditions on
the numbers of discs, and the very cut polyhedron, of the official notions.

## Main results

* `Published3.Links.CutPolyhedron.isDiscNumbers_iff`,
  `Published3.Links.CutPolyhedron.isLabelledNumbers_iff`: the numbers of discs.
* `Published3.Links.CutPolyhedron.cutComplement_eq`: the cut polyhedron.
-/

open NormalSurfaces.Retriangulate

namespace Published3.Links.CutPolyhedron

variable {τ : Type} {N : ℕ} (V : τ → Fin 4 → Fin N) (x : τ × Fin 10 → ℕ)

/-- **Numbers of discs** are vectors of normal discs. -/
theorem isDiscNumbers_iff : IsDiscNumbers x ↔ IsNormalDiscVector x := Iff.rfl

/-- **Numbers of discs that agree on common edges** are admissible vectors. -/
theorem isLabelledNumbers_iff : IsLabelledNumbers V x ↔ IsAdmissibleVector V x := Iff.rfl

/-- **What the open bands leave** of the tetrahedra is the polyhedron cut along the surface. -/
theorem cutComplement_eq : cutComplement V x = cutPolyhedron V x := rfl

end Published3.Links.CutPolyhedron
