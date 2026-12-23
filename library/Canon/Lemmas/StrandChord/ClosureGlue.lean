/-
The closure of chord diagrams on strands after gluing strands end to end.
-/
import Canon.Lemmas.StrandChord.Closure
import Canon.Lemmas.StrandChord.GlueSlide

/-!
# The closure after gluing strands end to end

When strands are glued end to end and no strand is turned, the closure of the glued diagram along
a list `o'` of the glued strands is the closure of the diagram along the list `o` of the strands
in which the pieces of each glued strand follow one another from the top piece to the bottom
piece, the glued strands in the order of `o'` (`ChordAlgebra.closure_glue`).
-/

namespace StrandChord

open ChordDiagram

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

namespace Diagram

/-- The Gauss word of the closure of a glued diagram, no strand being turned: it is the Gauss
word of the closure of the diagram along a list of the strands in which a strand comes before
another when its glued strand comes first, or when both are pieces of one glued strand and it is
the higher piece. -/
theorem closureWord_glue {p : ι → κ × ℕ} (hp : Function.Injective p) {o : List ι} {o' : List κ}
    (ho : ∀ a, a ∈ o) (ho' : ∀ k, k ∈ o')
    (h : ∀ a b, o.idxOf a < o.idxOf b →
      o'.idxOf (p a).1 < o'.idxOf (p b).1 ∨ ((p a).1 = (p b).1 ∧ (p b).2 < (p a).2))
    (D : Diagram ι) :
    (D.glue p fun _ => false).closureWord o' = D.closureWord o := by
  unfold glue
  rw [closureWord_ofRaw ho' (isValid_image_gluePt hp _ D), Finset.image_image, ← Sym2.map_comp]
  unfold closureWord
  refine lineWord_image_congr D.chords (walkKey o)
    (walkKey o' ∘ gluePt p (fun _ => false) (2 * D.degree)) (Raw.points D.chords : Set (ι × ℕ))
    (fun c hc x hx => Raw.mem_points.mpr ⟨c, hc, hx⟩) (walkKey_injective ho).injOn ?_
  intro x hx y hy hxy
  rw [Function.comp_apply, Function.comp_apply, walkKey_lt_walkKey]
  rw [walkKey_lt_walkKey] at hxy
  have hx' := D.snd_lt_two_mul_degree hx
  have hy' := D.snd_lt_two_mul_degree hy
  rcases hxy with hlt | ⟨heq, hlt⟩
  · rcases h x.1 y.1 hlt with h1 | ⟨h1, h2⟩
    · exact Or.inl h1
    · exact Or.inr ⟨congrArg o'.idxOf h1, (gluePt_lt_iff hp _ hy' hx' h1.symm).mpr (Or.inl h2)⟩
  · have e : x.1 = y.1 := (List.idxOf_inj (ho x.1)).1 heq
    have e' : (p x.1).1 = (p y.1).1 := by rw [e]
    exact Or.inr ⟨congrArg o'.idxOf e',
      (gluePt_lt_iff hp _ hy' hx' e'.symm).mpr (Or.inr ⟨e.symm, hlt⟩)⟩

end Diagram

namespace ChordAlgebra

variable (R : Type*) [CommRing R]

/-- **The closure after gluing.**  Let strands be glued end to end, no strand being turned, and
let `o` be a list of the strands in which a strand comes before another when its glued strand
comes first in the list `o'`, or when both are pieces of one glued strand and it is the higher
piece.  Then the closure along `o'` of a glued element is the closure of the element along
`o`. -/
theorem closure_glue {p : ι → κ × ℕ} (hp : Function.Injective p) {o : List ι} {o' : List κ}
    (ho : ∀ a, a ∈ o) (ho' : ∀ k, k ∈ o')
    (h : ∀ a b, o.idxOf a < o.idxOf b →
      o'.idxOf (p a).1 < o'.idxOf (p b).1 ∨ ((p a).1 = (p b).1 ∧ (p b).2 < (p a).2))
    (x : ChordAlgebra R ι) :
    closure R o' (glue R p (fun _ => false) x) = closure R o x := by
  have key : (closure R o').comp (glue R p fun _ => false) = closure R o := by
    refine LinearMap.ext_on (span_range_of R) ?_
    rintro _ ⟨D, rfl⟩
    rw [LinearMap.comp_apply, glue_of R hp, Diagram.glueSign_eq_one fun _ _ => rfl, one_smul,
      closure_of_eq_ofWords R ho', closure_of_eq_ofWords R ho,
      Diagram.closureWord_glue hp ho ho' h]
  exact DFunLike.congr_fun key x

end ChordAlgebra

end StrandChord
