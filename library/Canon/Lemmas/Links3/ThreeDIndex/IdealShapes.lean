/-
Ideal tetrahedra of given shapes fit together across the faces.
-/
import Canon.KnotResurgence.ShapeHolonomy
import Canon.Lemmas.Links3.Hyperbolic.ThreePoints

/-!
# Gluing ideal tetrahedra of given shapes

## Main result

* `Published3.IdealShapes.exists_deck`: across every face there is a Möbius transformation that
  makes the vertices of the two tetrahedra agree.
-/

namespace Published3.IdealShapes

open TuraevViro TuraevViro.GluedTetrahedra Hyperbolic
open scoped MatrixGroups OnePoint

attribute [local instance] sphereMoebiusAction

/-- The vertices of a tetrahedron whose shape is neither zero nor one are different. -/
theorem injective_idealVertices {z : ℂ} (hz : z ≠ 0 ∧ z ≠ 1) :
    Function.Injective (idealVertices z) := by
  obtain ⟨h0, h1⟩ := hz
  intro a b
  fin_cases a <;> fin_cases b <;> simp [idealVertices, h0, h1, h0.symm, h1.symm]

/-- Ideal tetrahedra fit together across every face after a Möbius transformation. -/
theorem exists_deck {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M) {v : T.Tet → Fin 4 →
    OnePoint ℂ} (hv : ∀ t, Function.Injective (v t)) : ∃ deck : T.Face → PSL(2, ℂ), ∀ f b,
      b ≠ (T.side (f, false)).2 →
        deck f • v (T.side (f, true)).1 (T.perm f b) = v (T.side (f, false)).1 b := by
  have key (f : T.Face) := exists_smul_eq_of_injective
    (a := fun i => v (T.side (f, true)).1 (T.perm f ((T.side (f, false)).2.succAbove i)))
    (b := fun i => v (T.side (f, false)).1 ((T.side (f, false)).2.succAbove i))
    ((hv _).comp ((T.perm f).injective.comp Fin.succAbove_right_injective))
    ((hv _).comp Fin.succAbove_right_injective)
  choose deck hdeck using key
  refine ⟨deck, fun f b hb => ?_⟩
  obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hb
  exact hdeck f i

end Published3.IdealShapes
