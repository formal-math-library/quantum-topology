import Canon.Lemmas.LowDimensionalTopology.ClosedFibred.Classification
import Canon.Lemmas.Links3.Proofs.Seifert.SeifertGroup

/-!
# The group of the invariants of a closed Seifert space

The classification of the groups of closed Seifert spaces keeps the invariants of a space in one
structure. The group that it presents with them is the official one.

## Main result

* `Published3.Links.SeifertPresentation.exists_invariantsGroup_mulEquiv`: the isomorphism.
-/

namespace Published3.Links.SeifertPresentation

/-- **The group of the invariants** is the official group of a Seifert fibre space with the same
invariants. The isomorphism sends the fibre to the fibre and the other generators to the
corresponding generators. -/
theorem exists_invariantsGroup_mulEquiv (I : LowDimensionalTopology.ClosedFibred.Invariants) :
    ∃ e : I.group ≃* Seifert.SeifertGroup I.orientable I.genus I.obstruction
        fun i => (I.mult i, I.twist i),
      ∀ x, e (PresentedGroup.of x) =
        PresentedGroup.of (x.map (generatorEquiv I.genus I.card I.orientable)) :=
  ⟨seifertGroupEquiv .., seifertGroupEquiv_of _ _ _⟩

end Published3.Links.SeifertPresentation
