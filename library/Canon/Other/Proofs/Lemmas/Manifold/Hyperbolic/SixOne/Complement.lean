import Canon.Other.Proofs.Lemmas.Knot.GridJoin.Drilling
import Canon.Other.Proofs.Lemmas.KnotPolynomial.VolumeConjecture.SixOne.Representation
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.IdealGluing.Unfold
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.SixOne.Certificate.Core
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.SixOne.Certificate.Drilled
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.SixOne.Certificate.Path
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.SixOne.Certificate.Table
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.SixOne.Gluing

/-!
# The complement of the knot `6₁`

The complement of a knot `6₁` is the space glued from four ideal tetrahedra. A grid diagram puts
the knot in a join of two cycles; checked stellar moves, coning off and checked moves on glued
tetrahedra lead from there to the table of the four tetrahedra.

## Main results

* `Canon.SixOne.nonempty_compl_homeomorph_gluing`
-/

noncomputable section

namespace Canon.SixOne

open GluedTetrahedra Certificate

/-- The table of the four tetrahedra is that of the gluing. -/
theorem idealTable_eq : idealTable.length = 4 ∧ ∀ i a : Fin 4,
    target idealTable i a = tileNeighbour i a ∧ isIdeal idealTable i a = true ∧
      ∀ b, across idealTable i a b = permTable i a b := by
  decide +kernel

/-- **The complement of a knot `6₁`** is the space glued from four ideal tetrahedra. -/
theorem nonempty_compl_homeomorph_gluing {K : Knot} (hK : K.IsSixOne) {u : ℂ} (hu : IsShape u) :
    Nonempty (↥(K.1.sphereImage)ᶜ ≃ₜ Quot (gluing hu).Glue) := by
  obtain ⟨L, hL, hrep⟩ := exists_represents_word hK
  obtain ⟨a⟩ := grid.nonempty_homeomorph_compl_of_represents_or
    (closureDiagram_grid ▸ .refl _) hL hrep
  obtain ⟨e⟩ := grid.nonempty_homeomorph_space_of_drilling (N := 192) (by omega)
    isPairHomeomorphic_full canConeOff_knot coversFaces_drilledFacets isPairHomeomorphic_reduced
    checkFacets_reduced
  obtain ⟨f⟩ := nonempty_homeomorph_idealTable
  obtain ⟨g⟩ := IdealGluing.nonempty_homeomorph_space (T := idealTable) (gluing hu) idealTable_eq.1
    (fun i a => (idealTable_eq.2 i a).1) (fun i a b => (idealTable_eq.2 i a).2.2 b)
    fun i a => (idealTable_eq.2 i a).2.1
  exact ⟨a.trans ((e.trans f).trans g)⟩

end Canon.SixOne

end
