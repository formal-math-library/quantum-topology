import Canon.Lemmas.StatementNotions.Supercohomology.WittComparison

/-!
# The functor `SH⁴` of the source

The source defines `SH⁴(X)` as the homotopy classes of maps of superspaces from `X` to the
connective cover of the Witt space.  This cover is equivalent to the space of cocycles `Σ⁴SH`, so
the functor of the source is the one of the library.

## Main results

* `StatementNotions.exists_supercohomologyFour_equiv_witt`: the comparison.
-/

open CategoryTheory Opposite HigherFusion
open ComplementaryLemmas.SuperFusion (smallSuper)
open FurtherProofs.ActionSimplex (exists_functor_mod_anodyneExtensions)

namespace StatementNotions

/-- **`SH⁴(X)` is the set of homotopy classes of maps of superspaces from `X` to the component of
`sVect` in the Witt space**, naturally in `X`.  Here `K` is a Kan complex that is equivalent to this
component. -/
theorem exists_supercohomologyFour_equiv_witt : ∃ (K : Superspace.{1}) (_ : SSet.KanComplex K.X)
    (e : ∀ X : Superspace.{0}, supercohomologyFour.obj (op X) ≃
      SSet.π₀ (Superspace.mapSpace (Superspace.lift.obj X) K)),
    ((witt ℂ).component
      (WittContext.component (Delooping.context (smallSuper ℂ)))).AreEquivalent K ∧
      ∀ {X X' : Superspace.{0}} (f : X ⟶ X') (x : supercohomologyFour.obj (op X')),
        e X (supercohomologyFour.map f.op x) =
          SSet.mapπ₀ (Superspace.mapSpacePre (Superspace.lift.map f) K) (e X' x) := by
  obtain ⟨R, η, hR, hη⟩ := exists_functor_mod_anodyneExtensions BZTwo.{1}.X
  have := hR wittCover
  have h : wittCover.AreEquivalent (R.obj wittCover) :=
    .rel _ _ ⟨η.app wittCover, .of_anodyneExtensions (hη wittCover)⟩
  obtain ⟨e, he⟩ := exists_equiv_wittCover h areEquivalent_supercohomologySpace_wittCover
  exact ⟨R.obj wittCover, this, e, h, he⟩

end StatementNotions
