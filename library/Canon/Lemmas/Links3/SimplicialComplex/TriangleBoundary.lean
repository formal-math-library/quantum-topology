/-
The boundary of a triangle as a geometric simplicial complex.
-/
import Mathlib.Analysis.Convex.SimplicialComplex.AffineIndependentUnion
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.StdBasis

/-!
# The boundary of a triangle

The edges and vertices of the triangle of the three unit vectors are a geometric simplicial complex.
-/

open Set

namespace Geometry.SimplicialComplex

/-- The boundary of a triangle is a geometric simplicial complex. -/
theorem exists_triangleBoundary : ∃ (K : SimplicialComplex ℝ (Fin 3 → ℝ)) (a b c : Fin 3 → ℝ),
    a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ K.faces = {s | s.Nonempty ∧ s ⊂ {a, b, c}} := by
  let p (i : Fin 3) : Fin 3 → ℝ := Pi.single i 1
  have hp {i j : Fin 3} (h : i ≠ j) : p i ≠ p j := fun hij => by
    have := congrFun hij i
    simp [p, h] at this
  refine ⟨.ofAffineIndependent
    { faces := {s | s.Nonempty ∧ s ⊂ {p 0, p 1, p 2}}
      isRelLowerSet_faces := fun _ hs => ⟨hs.1, fun _ hts ht => ⟨ht, hts.trans_ssubset hs.2⟩⟩ }
    ((Pi.basisFun ℝ (Fin 3)).linearIndependent.affineIndependent.range.mono fun x hx => ?_),
    p 0, p 1, p 2, hp (by decide), hp (by decide), hp (by decide), rfl⟩
  simp only [mem_iUnion] at hx
  obtain ⟨s, hs, hx⟩ := hx
  have := hs.2.1 hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at this
  obtain rfl | rfl | rfl := this <;> exact ⟨_, Pi.basisFun_apply _ _ _⟩

end Geometry.SimplicialComplex
