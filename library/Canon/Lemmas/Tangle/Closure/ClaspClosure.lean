/-
The closures of the clasp.
-/
import Canon.Lemmas.Tangle.Closure.ClaspLoops
import Canon.Lemmas.Tangle.Closure.CoplanarLinking
import Canon.Lemmas.Tangle.Isotopy

/-!
# Closures of the clasp

The clasp of two strands closes to the Hopf link, and the clasp beside a straight third strand to
three loops of which only the first two are linked.  So these three loops with the first and the
third exchanged are not a closure: the numbering of the strands is felt by the closure.

## Main results

* `TangleB.ClaspLoops.clasp_closesTo`: selected strands close to the corresponding loops.
* `TangleB.ClaspLoops.clasp_closesTo_hopfLink`: the clasp closes to the Hopf link.
* `TangleB.ClaspLoops.not_clasp_closesTo_swap`: the exchanged loops are not a closure.
-/

noncomputable section

open Set
open scoped Manifold

namespace TangleB.ClaspLoops

/-- Selected strands close to the corresponding loops. -/
theorem clasp_closesTo {n : ℕ} (f : Fin n ↪ Fin 3) :
    (clasp f).ClosesTo (loops.sublink f) :=
  ⟨⟨_, clasp_isStringLink f⟩, clasp f, loops.sublink f, FixedEndIsotopic.refl _, fun _ => rfl,
    Knot.Link.IsotopicB.refl _, fun i => loops_through_strand (f i)⟩

/-- The clasp of two strands closes to the Hopf link. -/
theorem clasp_closesTo_hopfLink : (clasp Fin.castSuccEmb).ClosesTo Knot.hopfLink :=
  ⟨⟨_, clasp_isStringLink _⟩, clasp Fin.castSuccEmb, loops.sublink Fin.castSuccEmb,
    FixedEndIsotopic.refl _, fun _ => rfl, hopfLink_isotopicB_loops,
    fun _ => loops_through_strand _⟩

/-- The three loops with the first and the third exchanged are not a closure: the second and the
third strand are straight, so the corresponding components of a closure are not linked. -/
theorem not_clasp_closesTo_swap :
    ¬(clasp (Function.Embedding.refl (Fin 3))).ClosesTo (loops.reindex (Equiv.swap 0 2)) := by
  intro h
  have h0 := h.linkingNumber_eq_zero_of_coplanar_pair (i := 1) (j := 2)
    (fun s _ => strand_snd_fst (by decide) s) (fun s _ => strand_snd_fst (by decide) s)
  rw [Knot.Link.linkingNumber_reindex, Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne (by decide) (by decide), Knot.Link.linkingNumber_symm,
    linkingNumber_loops] at h0
  norm_num at h0

end TangleB.ClaspLoops

end
