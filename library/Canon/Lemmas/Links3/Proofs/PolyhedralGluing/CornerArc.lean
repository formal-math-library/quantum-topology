/-
Two constructions of disjoint arcs in triangles.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.SimplicialPattern.Arcs
import Canon.Lemmas.Links3.Proofs.PolyhedralGluing.PatternedComplex
import Canon.Published3.PolyhedralGluing.CornerArc

/-!
# Arcs round the corners of triangles

In a patterned cell complex with triangular regions, disjoint arcs are given by their numbers round
the corners. They are the official normal arcs in the faces of the gluing.

## Main result

* `Published3.Links.CornerArc.triangleArc_eq_cornerArc`
-/

namespace Published3.Links.CornerArc

open NormalSurfaces.Knottedness PatternedComplex Links.PatternedComplex

/-- **The arcs agree** in a complex `C` whose regions are triangles, for any numbers `r` of arcs
round the corners. -/
theorem triangleArc_eq_cornerArc {C : PatternedComplex}
    (h3 : ∀ d, C.next (C.next (C.next d)) = d) (r : Fin C.size → ℕ)
    (p : Point ((gluing C).sideCount r)) :
    triangleArc h3 (fun _ => rfl) p = (gluing C).cornerArc r p := by
  have hs : C.next.symm p.1 = C.next (C.next p.1) :=
    (Equiv.symm_apply_eq _).2 (h3 p.1).symm
  by_cases h : p.2.1 < r p.1
  · obtain ⟨h₁, h₂⟩ := triangleArc_of_lt h3 (fun _ => rfl) h
    rw [PolyhedralGluing.cornerArc, dif_pos h]
    refine Point.ext_val (h₁.trans hs.symm) (h₂.trans ?_)
    simp only [PolyhedralGluing.sideCount, gluing, hs, h3]
    omega
  · obtain ⟨h₁, h₂⟩ := triangleArc_of_le h3 (fun _ => rfl) (not_lt.1 h)
    rw [PolyhedralGluing.cornerArc, dif_neg h]
    exact Point.ext_val h₁ h₂

end Published3.Links.CornerArc
