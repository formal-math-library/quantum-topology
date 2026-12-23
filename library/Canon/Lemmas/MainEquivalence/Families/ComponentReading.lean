import Canon.Lemmas.MainEquivalence.Families.PartTuples
import Canon.Lemmas.MainEquivalence.Families.SelectedReading

/-!
# Components of the readings of a family

Let a space have points in the spaces over the operations between some operators.  Sections of a
family on correspondences are read there as tuples, one section for each position.  Some of the
positions of an operator give a component of such a tuple.  All components together are one map of
families, so they are natural.

## Main definitions and results

* `SatakeTheory.MainEquivalence.componentReading`: the map of families.
* `SatakeTheory.MainEquivalence.componentReading_square`: it is natural in the operators and in the
  space.
-/

universe w

open CategoryTheory Limits SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat
  SatakeTheory.CoarseFunctor

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {O D D' : Type w} [Category.{0} O] [Category.{0} D] [Category.{0} D'] (Ψ : D ⥤ O)
  (π : O ⥤ FinPtd.{w})

/-- The operator of a tuple with some of its positions. -/
abbrev wholeOperator : PartTuple (Ψ ⋙ π) ⥤ O := PartTuple.toWhole (Ψ ⋙ π) ⋙ Ψ

/-- The positions that are kept, as positions of the operator. -/
abbrev partPositions : PositionEmbedding (PartTuple.toPart (Ψ ⋙ π)) (wholeOperator Ψ π ⋙ π)
    (𝟭 FinPtd.{w}) :=
  PartTuple.positions (Ψ ⋙ π)

/-- The operations between the tuples. -/
abbrev wholeOperation : Operation (wholeOperator Ψ π ⋙ π) ⥤ Operation (Ψ ⋙ π) :=
  Operation.along (PartTuple.toWhole (Ψ ⋙ π)) (Ψ ⋙ π)

variable {Ψ π} {B E W Z Z' : SSet.{w}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B}
  {b : Z ⟶ B} {b' : Z' ⟶ B} {p : E ⟶ B ⊗ NFin.{w}} (a : nerve (Operation (Ψ ⋙ π)) ⊗ Z ⟶ W)

/-- The points of the space over the operations between tuples with some of their positions. -/
def componentPoints : nerve (Operation (wholeOperator Ψ π ⋙ π)) ⊗ Z ⟶ W :=
  nerveMap (wholeOperation Ψ π) ▷ Z ≫ a

variable (hω : a ≫ ω = fst _ _ ≫ nerveMap (Operation.along Ψ π)) (hβ : a ≫ β = snd _ _ ≫ b)

include hω in
theorem componentPoints_operation : componentPoints a ≫ ω =
    fst _ _ ≫ nerveMap (Operation.along (wholeOperator Ψ π) π) := by
  rw [componentPoints, Category.assoc, hω, whiskerRight_fst_assoc]
  rfl

include hβ in
theorem componentPoints_base : componentPoints a ≫ β = snd _ _ ≫ b := by
  rw [componentPoints, Category.assoc, hβ, whiskerRight_snd_assoc]

variable (p) in
/-- **The components of the sections of a family**, at the points of one space. -/
def componentReading : pullback (nerveMap (wholeOperator Ψ π)) (correspondenceFamily.proj ω β p) ⟶
    constantFamily b p :=
  selectedReading (Ψ := wholeOperator Ψ π) (π := π) (partPositions Ψ π) p (componentPoints a)
    (componentPoints_operation a hω) (componentPoints_base a hβ)

variable {a} in
/-- **Components are natural** in the operators and in the space. -/
theorem componentReading_square (T : D' ⥤ D) {a' : nerve (Operation ((T ⋙ Ψ) ⋙ π)) ⊗ Z' ⟶ W}
    (hω' : a' ≫ ω = fst _ _ ≫ nerveMap (Operation.along (T ⋙ Ψ) π)) (hβ' : a' ≫ β = snd _ _ ≫ b')
    (g : Z ⟶ Z') (hg : g ≫ b' = b)
    (h : nerveMap (Operation.along T (Ψ ⋙ π)) ▷ Z ≫ a = _ ◁ g ≫ a') :
    pullback.lift (pullback.fst (nerveMap (wholeOperator (T ⋙ Ψ) π))
          (correspondenceFamily.proj ω β p) ≫ nerveMap (PartTuple.along (Ψ ⋙ π) T))
        (pullback.snd _ _) ((Category.assoc _ _ _).trans pullback.condition) ≫
          componentReading p a hω hβ =
      componentReading p a' hω' hβ' ≫ constantFamily.pullback b' p g hg := by
  refine selectedReading_square (Ψ := wholeOperator Ψ π) (π := π) (partPositions Ψ π) _ _
    (PartTuple.along (Ψ ⋙ π) T) _ _ g hg ?_
  let A := nerveMap (wholeOperation (T ⋙ Ψ) π)
  have e : nerveMap (Operation.along (PartTuple.along (Ψ ⋙ π) T) (wholeOperator Ψ π ⋙ π)) ≫
    nerveMap (wholeOperation Ψ π) = A ≫ nerveMap (Operation.along T (Ψ ⋙ π)) := rfl
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ a) ((comp_whiskerRight _ _ _).symm.trans
    ((congrArg (· ▷ Z) e).trans (comp_whiskerRight A _ _)))).trans ?_)
  refine (Category.assoc _ _ _).trans ((congrArg (A ▷ Z ≫ ·) h).trans ?_)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ a') (whisker_exchange A g).symm).trans
    (Category.assoc _ _ _))

end SatakeTheory.MainEquivalence

end
