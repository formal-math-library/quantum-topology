import Canon.Lemmas.SharedLemmasB.SingularBraidClosure
import Canon.Lemmas.ChordDiagram.DrinfeldKohnoEnveloping
import Canon.Lemmas.Published5.PathHolonomy
import Canon.Lemmas.Published5.StrandReversal

/-!
# Two series for the holonomy of a path

The series `KZ.holonomySeries` for the holonomy of the Knizhnik–Zamolodchikov form has the earlier
times on the left, as Chen's series, and values in the completed enveloping algebra of the
Drinfeld–Kohno Lie algebra. In chord diagrams, and with all the strands reversed, it is
`Published5.pathHolonomy`.

## Main results

* `Published5.component_pathHolonomy_eq_reverseStrands`: the comparison of the terms.
-/

open StrandChord GradedCompletion ChordDiagram ChordDiagram.DrinfeldKohnoLieAlgebra

namespace Published5

variable {n : ℕ}

/-- The terms of the holonomy of a path are those of Chen's series, read as chord diagrams, with all
the strands reversed. -/
theorem component_pathHolonomy_eq_reverseStrands (c : ℝ → Fin n → ℂ) (m : ℕ) :
    component (ChordAlgebra.degreePart ℂ (Fin n)) m (pathHolonomy n c) =
      reverseStrands ℂ (Fin n) (SharedLemmasB.SingularBraidClosure.onStrands ℂ n (chordsEquiv ℂ n
        (component (envelopingPart ℂ n) m (KZ.holonomySeries n c)))) := by
  rw [component_pathHolonomy, component_apply, KZ.holonomySeries, PowerSeries.coeff_mk,
    KZ.seriesTerm, KZ.seriesTerm, Finset.unop_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [MulOpposite.unop_smul, map_smul, map_smul, map_smul, map_list_prod, map_list_prod,
    reverseStrands_prod, MulOpposite.unop_list_prod, List.map_ofFn, List.map_ofFn, List.map_ofFn,
    List.map_ofFn]
  refine congrArg (fun l : List _ => _ • l.reverse.prod) (congrArg List.ofFn (funext fun i => ?_))
  have h : chordsEquiv ℂ n (KZ.pairGen n (w i)) =
      HorizontalAlgebra.chord ℂ (w i).1.1 (w i).1.2 (w i).2.ne := chordsEquiv_genChord _
  simp only [Function.comp_apply, MulOpposite.unop_op]
  rw [h, SharedLemmasB.SingularBraidClosure.onStrands_chord, reverseStrands_of_chord ℂ (w i).2.ne]

end Published5
