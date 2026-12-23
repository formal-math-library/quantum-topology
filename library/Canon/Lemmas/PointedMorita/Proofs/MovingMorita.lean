import Canon.Lemmas.PointedMorita.Proofs.CompleteCells
import Canon.Lemmas.PointedMorita.Proofs.MovingComparison

/-!
# The Morita category with moving hyperplanes

Gwilliam and Scheimbauer build the Morita category of factorization algebras from cells in which the
hyperplanes can move, appear and disappear, and do not complete it.  Another model has fixed
hyperplanes and is completed.  We show that the two are the same for a complete symmetric monoidal
`(∞, 1 + m)`-category `S` with small sifted colimits, preserved by the tensor product, and `n ≥ 1`.
Both are the pointed Morita category of `S`.

The cells with moving hyperplanes are built from all covers of the axes by closed intervals.  The
covers with a given multi-index form a contractible space, see
`FactorizationHomology.ClosedCover.isWeakEquivalence_nerve_fiber`; the cells with this index are the
total space over it, see `FactorizationHomology.isWeakEquivalence_fiberMap_movingSpaces`; and the
fibre over a cover without overlaps is the whole space, see
`FactorizationHomology.isWeakEquivalence_ι_movingSpaces`.

## Main results

* `HigherCat.PointedPresentation.isFactorizationMorita_iff_isMovingFactorizationMorita`
* `HigherCat.IsPointedMoritaGamma.isMovingFactorizationMorita`,
  `HigherCat.IsPointedMoritaGamma.areWeaklyEquivalent_of_isMovingFactorizationMorita`
-/

universe u

open CategoryTheory CobordismProgram FactorizationHomology

namespace HigherCat

variable {m n : ℕ} {S : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} (1 + m)}
  {B : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} (n + 1 + m)}

/-- **The Morita category of factorization algebras with fixed hyperplanes, completed, is the one
with moving hyperplanes, not completed.** -/
theorem PointedPresentation.isFactorizationMorita_iff_isMovingFactorizationMorita
    (P : PointedPresentation S n B) (hn : 1 ≤ n) (hP : P.HasSiftedColimits)
    (hS : IsSymmetricMonoidalComplete S)
    {B' : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} (n + 1 + m)} :
    IsFactorizationMorita P.proj (P.isRowPresentation.1 _) B' ↔
      IsMovingFactorizationMorita P.proj (P.isRowPresentation.1 _) B' := by
  refine (isFactorizationMorita_iff hP hn hS).trans (and_congr_right fun _ =>
    exists₂_congr fun Z i => and_congr_left fun _ =>
      ⟨fun hZ => (areWeaklyEquivalent_movingSpaces hZ).symm _ _, fun hZ => ?_⟩)
  have h := P.areWeaklyEquivalent_flagAlgebras hn hP
  exact (AreWeaklyEquivalent.whiskerLeft _
    (hZ.trans _ _ _ (areWeaklyEquivalent_movingSpaces h))).trans _ _ _ h

/-- **The pointed Morita category of `S` is the Morita category of factorization algebras with
moving hyperplanes** and values in `S`, for `n ≥ 1`, if `S` is complete and has small sifted
colimits that are preserved by the tensor product. -/
theorem IsPointedMoritaGamma.isMovingFactorizationMorita (h : IsPointedMoritaGamma S n B)
    (hn : 1 ≤ n) (hS : IsSymmetricMonoidalComplete S) (hP : h.presentation.HasSiftedColimits) :
    IsMovingFactorizationMorita h.presentation.proj (h.presentation.isRowPresentation.1 _) B :=
  (h.presentation.isFactorizationMorita_iff_isMovingFactorizationMorita hn hP hS).1
    (h.isFactorizationMorita hn hP)

/-- Every Morita category of factorization algebras with moving hyperplanes is weakly equivalent to
the pointed Morita category of `S`, under the same conditions. -/
theorem IsPointedMoritaGamma.areWeaklyEquivalent_of_isMovingFactorizationMorita
    (h : IsPointedMoritaGamma S n B) (hn : 1 ≤ n) (hS : IsSymmetricMonoidalComplete S)
    (hP : h.presentation.HasSiftedColimits)
    {B' : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} (n + 1 + m)}
    (hB' : IsMovingFactorizationMorita h.presentation.proj (h.presentation.isRowPresentation.1 _)
      B') : AreWeaklyEquivalent (Functor.uncurry.obj B') (Functor.uncurry.obj B) :=
  ((h.presentation.isFactorizationMorita_iff_isMovingFactorizationMorita hn hP hS).2
    hB').areWeaklyEquivalent (h.isFactorizationMorita hn hP)

end HigherCat
