/-
The two Euler characteristics of a complex variety.
-/
import Canon.Lemmas.StatementNotions.CompactSupport.Euler
import Canon.Lemmas.StatementNotions.CompactSupport.SchemePoints

/-!
# The two Euler characteristics of a complex variety

The points of a separated scheme of finite type over `ℂ` are covered by the points of finitely
many affine opens, whose intersections are affine, and the points of an affine open form a complex
affine algebraic set.  So `χ_c = χ` for such a scheme.

## Main result

* `StatementNotions.hasEulerCharacteristic_analyticPoints`.
-/

open CategoryTheory AlgebraicGeometry AlgebraicTopology

namespace StatementNotions

open SchemePoints

/-- **`χ_c = χ` for a complex variety**: the homology and the compactly supported cohomology of
the complex points of a separated scheme of finite type are of finite type, and the alternating
sum of the dimensions of the latter is the Euler characteristic. -/
theorem hasEulerCharacteristic_analyticPoints (X : Over (Spec (CommRingCat.of ℂ)))
    [IsSeparated X.hom] [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] :
    (∃ N, IsHomologyFinite (analyticPoints X) N) ∧
      HasEulerCharacteristic ℚ (fun i => compactSupportCohomology ℚ (analyticPoints X) ℚ i)
        (eulerCharacteristic (analyticPoints X)) := by
  have := t2Space_analyticPoints (X := X)
  obtain ⟨k, U, hU, hcov⟩ := exists_finite_affine_cover (X := X)
  refine hasEulerCharacteristic_compactSupportCohomology_of_affinePieces
    (C := fun s => ∃ V : X.left.Opens, IsAffineOpen V ∧ pointsIn V = s)
    ?_ ?_ ?_ ⟨Set.range fun i => pointsIn (U i), Set.finite_range _, ?_, ?_⟩
  · rintro _ ⟨V, -, rfl⟩
    exact isOpen_pointsIn V
  · rintro _ _ ⟨V, hV, rfl⟩ ⟨W, hW, rfl⟩
    exact ⟨V ⊓ W, isAffineOpen_inf hV hW, pointsIn_inf V W⟩
  · rintro _ ⟨V, hV, rfl⟩
    exact exists_homeomorph_complexAlgebraic hV
  · rintro _ ⟨i, rfl⟩
    exact ⟨U i, hU i, rfl⟩
  · rw [Set.biUnion_range]
    exact iUnion_pointsIn hcov

end StatementNotions
