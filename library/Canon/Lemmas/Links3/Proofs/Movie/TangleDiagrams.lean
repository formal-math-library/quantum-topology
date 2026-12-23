import Canon.BarNatan.MovieCode
import Canon.Lemmas.Links3.Proofs.Movie.Represented

/-!
# Movies of tangle diagrams are movies of drawn diagrams

A movie of oriented tangle diagrams without ends presents a link cobordism through the codes of its
diagrams. The cobordism then has, up to isotopy, a movie of diagrams drawn on its slices that runs
through the same diagrams and has the same elementary string interactions between them.
-/

noncomputable section

namespace Published3.Links.Movie

open Canon Canon.LinkHomology

/-- If a movie `m` of oriented tangle diagrams without ends presents the cobordism `S`, with the
frames `F₀`, `J`, `F₁`, then `S` has up to isotopy a movie of diagrams drawn on its slices that
follows the steps of `m`, from the drawing of `F₀` to that of `F₁`. -/
theorem exists_follows_toKnot {X Y : BarNatan.OrientedTangleDiagram []} (m : BarNatan.Movie X Y)
    {F₀ : Knot.Frame X.toCode} {J : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Knot.Frame Z)}
    {F₁ : Knot.Frame Y.toCode} {S : Knot.LinkCobordism F₀.link F₁.link}
    (h : m.toKnot.Represents F₀ J F₁ S) :
    ∃ (T : LinkCobordism F₀.link.toPeriodOne F₁.link.toPeriodOne)
      (K : Canon.LinkHomology.Movie T 0 F₀.toDrawing 1 F₁.toDrawing),
      S.toSlab.IsIsotopicRelBoundary T ∧ Follows m.toKnot F₀ J F₁ K :=
  exists_follows h

end Published3.Links.Movie

end
