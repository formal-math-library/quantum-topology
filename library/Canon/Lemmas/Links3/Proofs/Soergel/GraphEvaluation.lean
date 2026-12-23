import Canon.Lemmas.Soergel.Cartan.GraphBimodule
import Canon.Published3.Soergel.TwistedGraph

/-!
# The restriction of functions to twisted graphs

`Soergel.GraphBimodule.evalAt` restricts an element of `R ⊗ R`, for the ring `R` of polynomials, to
one graph, and `Soergel.GraphBimodule.graphEval` records the restrictions to the graphs of a set of
degree-preserving endomorphisms of `R`, with the value zero elsewhere.  Both are the official
restriction `Published3.TwistedGraph.restrict`.

## Main results

* `restrict_eq_evalAt`, `graphEval_apply`: the two restrictions.
* `graphEval_eq_zero_iff_restrict`: they vanish on the same functions.
-/

open TensorProduct MvPolynomial

namespace Published3.Links.TwistedGraph

open Soergel.GraphBimodule

variable {k : Type} [CommRing k] {n : ℕ}

/-- **One graph.**  The restriction to a set of graphs, at one of them, is `evalAt`. -/
theorem restrict_eq_evalAt (A : Set (MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k))
    (w : degreeEnd k n) (hw : w.1 ∈ A) (t : MvPolynomial (Fin n) k ⊗[k] MvPolynomial (Fin n) k) :
    TwistedGraph.restrict A t ⟨w.1, hw⟩ = evalAt w t :=
  rfl

open Classical in
/-- **A set of graphs.**  `graphEval I` is the restriction to the graphs of the elements of `I`,
extended by zero. -/
theorem graphEval_apply (I : Set (degreeEnd k n)) (w : degreeEnd k n)
    (t : MvPolynomial (Fin n) k ⊗[k] MvPolynomial (Fin n) k) :
    graphEval I t w = if hw : w ∈ I then
      TwistedGraph.restrict (Subtype.val '' I) t ⟨w.1, w, hw, rfl⟩ else 0 := by
  split_ifs with hw
  · exact graphEval_of_mem hw t
  · exact graphEval_of_notMem hw t

/-- The two restrictions vanish on the same functions, so the functions on a union of graphs are
the same. -/
theorem graphEval_eq_zero_iff_restrict (I : Set (degreeEnd k n))
    (t : MvPolynomial (Fin n) k ⊗[k] MvPolynomial (Fin n) k) :
    graphEval I t = 0 ↔ TwistedGraph.restrict (Subtype.val '' I) t = 0 := by
  rw [graphEval_eq_zero_iff, funext_iff]
  constructor
  · rintro h ⟨_, w, hw, rfl⟩
    exact h w hw
  · exact fun h w hw => h ⟨w.1, w, hw, rfl⟩

end Published3.Links.TwistedGraph
