/-
The maps of a dotted annulus in the theory of colourings.
-/
import Canon.Lemmas.FloerLinks.CabledHomology.ColouringAnnuli
import Canon.Lemmas.StatementNotions.CabledColimit.ColourDots
import Canon.Lemmas.StatementNotions.PairInsertion.Basic

/-!
# Dotted annuli on colourings

In the lasagna algebra of colourings a class of a cable is a function of the colours of its
parallels.  A dotted annulus gives the two new parallels one colour, with a weight for each colour;
the sum of the weights is `1`.

## Main result

* `StatementNotions.values_dottedAnnulus`: the image of a class.
-/

open scoped Manifold ContDiff DirectSum
open Lasagna Metric Set
open FloerLinks.ColouringTheory

noncomputable section

namespace StatementNotions

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : E4) 1) m} {T : Knot.Tube L}
  {k : (Fin m → ℕ) × (Fin m → ℕ)} {i : Fin m} {C : Type} [Fintype C] {R : Type} [CommRing R]

/-- The values of the image of a class under a dotted annulus. -/
theorem values_dottedAnnulus [DecidableEq C]
    {E : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => cable T k)
      (cable T (k.1 + Pi.single i 1, k.2 + Pi.single i 1))} (hE : E.IsDottedAnnulus T i)
    {x : (colouringTheory C R).space roundUnknot (0, ((1 : ℕ) : ℤ) - 1)} {d p : ℤ × ℤ}
    {v : (colouringTheory C R).space (cable T k) d}
    {w : (colouringTheory C R).space (cable T (k.1 + Pi.single i 1, k.2 + Pi.single i 1)) p}
    (h : letI := optionOrder Unit
      DirectSum.of (fun p => (colouringTheory C R).space
          (cable T (k.1 + Pi.single i 1, k.2 + Pi.single i 1)) p)
        (E.surface.degree 1 fun b : Option Unit => b.elim (0, ((1 : ℕ) : ℤ) - 1) fun _ => d)
        ((colouringTheory C R).evaluate E
          (fun b : Option Unit => b.elim (0, ((1 : ℕ) : ℤ) - 1) fun _ => d) fun b => match b with
            | none => x
            | some () => v) = DirectSum.of _ p w)
    (e : LocallyConstant (cable T (addPair k i)).carrier C) :
    values C R (cable T (addPair k i)) p w e =
      if colours T e (Strand.born k i true) = colours T e (Strand.born k i false) then
        values C R roundUnknot _ x (LocallyConstant.const _ (colours T e (Strand.born k i true))) *
          values C R _ d v ((colours T).symm fun a => colours T e (Strand.old i a)) else 0 :=
  (congrFun ((values_eq_of_of_eq h).symm.trans (values_evaluation E _ _)) e).trans
    (stateSum_dottedAnnulus hE _ e)

end StatementNotions

end
