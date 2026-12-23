import Canon.Bridge.Proofs.HigherCat.PointedMorita.Pointed.Compatible
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.AlgRowsSegal
import Canon.Bridge.Proofs.InfinityCat.GoodBridge.SiftedDelta
import Canon.Lemmas.HigherCat.AlgRowsConst
import Canon.Lemmas.HigherCat.SegalSpaceIso
import Canon.Lemmas.HigherFusion.Condensation.UnderlyingSegalComplete
import Canon.Lemmas.PointedMorita.Proofs.CompleteComposites
import Canon.Lemmas.PointedMorita.Proofs.CompleteCuts
import Canon.Lemmas.PointedMorita.Proofs.CompleteRows
import Canon.Lemmas.PointedMorita.Proofs.FactorizationMorita
import Canon.Lemmas.PointedMorita.Proofs.UncompletedModel

/-!
# The Morita category of a complete target needs no completion

Let `S` be a complete symmetric monoidal `(∞, 1 + m)`-category with small sifted colimits, preserved
by the tensor product.  The composite algebras in the pointed objects of `S` are complete in every
direction: for hyperplanes because an invertible hyperplane cannot be seen, for maps of algebras
because infinity-categories have complete classifying diagrams, and for the rows because `S` is
complete.  So the Morita category of factorization algebras with values in `S` consists of them
without any completion.

## Main results

* `HigherCat.PointedPresentation.satisfiesCSS_algebras`
* `HigherCat.PointedPresentation.isFactorizationMorita_iff`
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat
open FactorizationHomology FactorizationHomology.Stratification

namespace HigherCat.PointedPresentation

variable {m n : ℕ} {S : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} (1 + m)}
  {B : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} (n + 1 + m)} {P : PointedPresentation S n B}
  (hP : P.HasSiftedColimits) (hn : 1 ≤ n) (hS : IsSymmetricMonoidalComplete S)

include hP in
/-- The rows of pointed objects have geometric realizations, preserved by the tensor product. -/
theorem isCompatibleRows_nDelta : IsCompatibleRows (NDelta.{u + 1} 1) P.pointedProj := by
  obtain ⟨k₀, hk₀⟩ := exists_isStronglyInitial_nDelta.{u + 1}
  exact isCompatibleRows_pointed hk₀ P.isRowPresentation.1 P.isPointedObjects
    (hP _ (small_nDelta 1) (isSifted_nDelta 1))

include hP hn hS in
/-- Composite algebras in the pointed objects of a complete `S` form uple Segal spaces. -/
theorem isNUpleSegal_algebras (k : SegalGamma) : IsNUpleSegal (P.algebras.obj k) := by
  obtain ⟨Y, hY, h⟩ := Bridge.exists_isAlgRows_isNUpleSegal hn hS P.isRowPresentation
    P.isPointedObjects (isCompatibleRows_nDelta hP)
  obtain ⟨e⟩ := isAlgRows_nonempty_iso hY P.isAlgRows
  exact (h k).of_iso (e.app k)

include hP hn hS in
/-- **Composite algebras in the pointed objects of a complete `S` are complete** in every
direction. -/
theorem satisfiesCSS_algebras (k : SegalGamma) (i : Fin (n + 1 + m)) :
    SatisfiesCSS (P.algebras.obj k) i :=
  Fin.addCases (fun i => Fin.lastCases (fun _ => P.isCompleteSegalSpace_slice_last hn k _)
    (fun d _ => isCompleteSegalSpace_slice_place P.isRowPresentation.1
      (P.areWeaklyEquivalent_algebras hn hP) k d _ (isNUpleSegal_algebras hP hn hS k _ _)) i)
    (P.isCompleteSegalSpace_slice_natAdd hn hS k) i

include hP hn hS in
/-- The fold Segal spaces that underlie the composite algebras in the pointed objects of a complete
`S` are complete. -/
theorem isCompleteNFoldSegal_underlyingSegal_algebras (k : SegalGamma) :
    IsCompleteNFoldSegal ((underlyingSegal (n + 1 + m)).obj (P.algebras.obj k)) :=
  HigherFusion.Condensation.isCompleteNFoldSegal_underlyingSegal _ _ (P.kanComplex_algebras k)
    (isNUpleSegal_algebras hP hn hS k) (satisfiesCSS_algebras hP hn hS k)

include hP hn hS in
/-- **Nothing is completed** in the Morita category of factorization algebras with values in a
complete `S`. -/
theorem isFactorizationMorita_iff {B' : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} (n + 1 + m)} :
    IsFactorizationMorita P.proj (P.isRowPresentation.1 _) B' ↔
      (∀ k K, SSet.KanComplex ((B'.obj k).obj K)) ∧
      ∃ (Z : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} (n + 1 + m))
        (i : Z ⋙ underlyingSegal (n + 1 + m) ⟶ B'),
        CobordismProgram.AreWeaklyEquivalent
            ((𝟭 SegalGamma).prod (toIndex n m) ⋙ Functor.uncurry.obj Z)
            (factorizationSpaces P.proj {T | IsLowerSet T} (P.isRowPresentation.1 _)) ∧
          (∀ k K, SSet.KanComplex ((Z.obj k).obj K)) ∧
            ∀ k K, IsWeakEquivalence ((i.app k).app K) := by
  have kZ k K : SSet.KanComplex (((P.algebras ⋙ liftablePart (flagDegeneracy n)).obj k).obj K) :=
    have := P.kanComplex_algebras k K
    kanComplex_componentsSubcomplex _
  refine isFactorizationMorita_iff_of_isComplete (P.areWeaklyEquivalent_flagAlgebras hn hP) kZ
    fun k => ?_
  have := isIso_underlyingSegal_map_liftablePartι (P.kanComplex_algebras k) n
  exact (isCompleteNFoldSegal_iff_of_levelwise
    ((underlyingSegal _).map ((liftablePartι (flagDegeneracy n)).app (P.algebras.obj k)))
    (kanComplex_underlyingSegal_obj _ _ (kZ k))
    (kanComplex_underlyingSegal_obj _ _ (P.kanComplex_algebras k))
    fun K => isWeakEquivalence_of_isIso _).2
      (isCompleteNFoldSegal_underlyingSegal_algebras hP hn hS k)

end HigherCat.PointedPresentation
