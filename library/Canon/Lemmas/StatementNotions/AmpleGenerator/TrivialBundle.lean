import Canon.Lemmas.StatementNotions.AmpleGenerator.Positivity

/-!
# The structure sheaf as a line bundle on the stack of points

If all line bundles on a scheme are trivial, then all powers of its structure sheaf have sections.
The structure sheaf is ample on affine schemes.

## Main definitions

* `StatementNotions.trivialBundle X`: the structure sheaf of `X`, as a line bundle on the stack of its
  points.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry StackModule

namespace StatementNotions

open Scheme.Modules hiding pullback

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))

/-- The structure sheaf, as a line bundle on the stack of points of a scheme. -/
def trivialBundle : StackModule (Over.forget X) :=
  schemeModule _ (structureModule _)

/-- The structure sheaf is a line bundle. -/
theorem isLineBundle_trivialBundle : (trivialBundle X).IsLineBundle :=
  isLineBundle_schemeModule <|
    isInvertible_of_isGenerator fun _ => ⟨⊤, trivial, _, isGenerator_one ⊤⟩

variable {X}

/-- Its values are line bundles. -/
theorem isInvertible_trivialBundle_obj (y : Over X) : ((trivialBundle X).obj y).IsInvertible :=
  isInvertible_of_rank_one ((isLineBundle_trivialBundle X).isLocallyFree y)

/-- Its values on affine schemes are ample. -/
theorem isAmple_trivialBundle_obj (y : Over X) (hy : IsAffine y.left.left) :
    IsAmple ((trivialBundle X).obj y) :=
  @isAmple_of_isAffine _ _ hy (isInvertible_trivialBundle_obj y)

variable [Nonempty X.left] [Subsingleton X.left.LineClass]

/-- If all line bundles are trivial, then the structure sheaf has a non-zero section, as a line
bundle on the stack. -/
theorem sections_trivialBundle_ne_bot : ((trivialBundle X).tensorPow 1).sections ≠ ⊥ := by
  refine (sections_tensorPow_ne_bot_iff (trivialBundle X) 1).2 ?_
  obtain ⟨e⟩ := Scheme.LineClass.mk_eq_one_iff.1 (Subsingleton.elim (α := X.left.LineClass)
    (.mk _ (isInvertible_tensorPower (isInvertible_trivialBundle_obj (Over.mk (𝟙 X))) 1)) 1)
  exact exists_ne_zero_of_iso e.symm (exists_structureModule_ne_zero X.left)

end StatementNotions

end
