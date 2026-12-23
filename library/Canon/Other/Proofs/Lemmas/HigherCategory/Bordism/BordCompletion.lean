import Canon.Other.Proofs.HigherCategory.Bordism.ExtendedFieldTheory

/-!
# Bordisms with a structure as completions of families of bordisms

The levels of bordisms with a structure are complete `n`-fold Segal spaces; the map to them from
families of bordisms with that structure is universal level by level, and a completion if the levels
of the families are `n`-fold Segal spaces.
-/

open CategoryTheory

namespace Canon.BordismType

variable {n : ℕ}

/-- When the levels of families of bordisms are `n`-fold Segal spaces, their map to the bordisms
with that structure is a completion. -/
theorem isCompletion_toBord {T : BordismType n} (h : ∀ m, (T.space.level m).IsNFoldSegalSpace) :
    GammaSpace.IsCompletion T.toBord :=
  (Classical.indefiniteDescription _ (GammaSpace.exists_completeLevels _)).2.2.2 h

/-- The map to the bordisms with a structure is universal level by level. -/
theorem isLevelwiseLocal_toBord (T : BordismType n) : GammaSpace.IsLevelwiseLocal T.toBord :=
  (Classical.indefiniteDescription _ (GammaSpace.exists_completeLevels _)).2.2.1

/-- The levels of the bordisms with a structure are complete `n`-fold Segal spaces. -/
theorem isCompleteNFoldSegalSpace_bord (T : BordismType n) (m : ℕ) :
    (T.bord.level m).IsCompleteNFoldSegalSpace :=
  (Classical.indefiniteDescription _ (GammaSpace.exists_completeLevels _)).2.1 m

end Canon.BordismType
