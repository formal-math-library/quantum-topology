import Canon.Other.Proofs.Lemmas.Knot.GridJoin.Drilling
import Canon.Other.Proofs.Lemmas.KnotPolynomial.VolumeConjecture.FiveTwo.Representation
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FiveTwo.Certificate.Core
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FiveTwo.Certificate.Drilled
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FiveTwo.Certificate.Path
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FiveTwo.Certificate.Table
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FiveTwo.Gluing
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.IdealGluing.Unfold

/-!
# The complement of the knot `5₂`

The complement of a knot `5₂` is the space glued from three ideal tetrahedra. A grid diagram puts
the knot in a join of two cycles; checked stellar moves, coning off and checked moves on glued
tetrahedra lead from there to the table of the three tetrahedra.

## Main results

* `Canon.FiveTwo.nonempty_compl_homeomorph_gluing`
-/

noncomputable section

namespace Canon.FiveTwo

open GluedTetrahedra Certificate

/-- The table of the three tetrahedra is that of the gluing. -/
theorem idealTable_eq : idealTable.length = 3 ∧ ∀ (i : Fin 3) (a : Fin 4),
    target idealTable i a = tileNeighbour i a ∧ isIdeal idealTable i a = true ∧
      ∀ b, across idealTable i a b = permTable i a b := by
  decide +kernel

/-- **The complement of a knot `5₂`** is the space glued from three ideal tetrahedra. -/
theorem nonempty_compl_homeomorph_gluing {K : Knot} (hK : K.IsFiveTwo) (q : ℂ) :
    Nonempty (↥(K.1.sphereImage)ᶜ ≃ₜ Quot (gluing q).Glue) := by
  obtain ⟨L, hL, hrep⟩ := exists_represents_word hK
  obtain ⟨a⟩ := grid.nonempty_homeomorph_compl_of_represents_or
    (closureDiagram_grid ▸ .refl _) hL hrep
  obtain ⟨e⟩ := grid.nonempty_homeomorph_space_of_drilling (N := 192) (by omega)
    isPairHomeomorphic_full canConeOff_knot coversFaces_drilledFacets
    (isPairHomeomorphic_sorted.trans isPairHomeomorphic_reduced) checkFacets_reduced
  obtain ⟨f⟩ := nonempty_homeomorph_idealTable
  obtain ⟨g⟩ := IdealGluing.nonempty_homeomorph_space (T := idealTable) (gluing q) idealTable_eq.1
    (fun i a => (idealTable_eq.2 i a).1) (fun i a b => (idealTable_eq.2 i a).2.2 b)
    fun i a => (idealTable_eq.2 i a).2.1
  exact ⟨a.trans ((e.trans f).trans g)⟩

end Canon.FiveTwo

end
