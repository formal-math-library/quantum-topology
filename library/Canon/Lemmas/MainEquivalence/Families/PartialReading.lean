import Canon.Lemmas.MainEquivalence.Families.SelectedReading

/-!
# Readings at some positions

Some positions of operators are read.  For this a space needs points only in the spaces over the
operations whose output is read.

## Main definitions and results

* `SatakeTheory.MainEquivalence.partialReading`: the map of families.
* `SatakeTheory.MainEquivalence.selectedReading_eq_partialReading`: at points over all operations.
* `SatakeTheory.MainEquivalence.partialReading_square`: it is natural in the operators and in the
  space.
-/

universe w

open CategoryTheory Limits SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat
  SatakeTheory.CoarseFunctor

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {O D D' : Type w} [Category.{0} O] [Category.{0} D] [Category.{0} D'] {Ψ : D ⥤ O}
  {π : O ⥤ FinPtd.{w}} {Φ : D ⥤ FinPtd.{w}}
  (ι : PositionEmbedding Φ (Ψ ⋙ π) (𝟭 FinPtd.{w})) {B E W Z Z' : SSet.{w}}
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {b : Z ⟶ B} {b' : Z' ⟶ B} {p : E ⟶ B ⊗ NFin.{w}}
  (a : nerve (KeptOperation ι) ⊗ Z ⟶ W)

/-- The points of the space over the operations whose output is read. -/
def partialPoints : pullback (nerveMap (KeptOperation.toKept ι)) (constantOperations Z) ⟶ W :=
  lift (pullback.fst _ _) (pullback.snd _ _ ≫ snd _ _) ≫ a

variable (hω : a ≫ ω = fst _ _ ≫ nerveMap (KeptOperation.toWhole ι ⋙ Operation.along Ψ π))
  (hβ : a ≫ β = snd _ _ ≫ b)

include hω in
theorem partialPoints_operation : partialPoints ι a ≫ ω =
    pullback.fst _ _ ≫ nerveMap (KeptOperation.toWhole ι ⋙ Operation.along Ψ π) := by
  rw [partialPoints, Category.assoc, hω, lift_fst_assoc]

include hβ in
theorem partialPoints_base : partialPoints ι a ≫ β = pullback.snd _ _ ≫ snd _ _ ≫ b := by
  rw [partialPoints, Category.assoc, hβ, lift_snd_assoc, Category.assoc]

variable (p) in
/-- **The sections of a family at some of the positions**, at the points of one space. -/
def partialReading :
    pullback (nerveMap Ψ) (correspondenceFamily.proj ω β p) ⟶ constantFamily b p :=
  correspondenceFamily.span ι p (partialPoints ι a) (partialPoints_operation ι a hω)
    (partialPoints_base ι a hβ)

variable {a} in
/-- **Readings are natural** in the operators and in the space. -/
theorem partialReading_square (F : D' ⥤ D) {a' : nerve (KeptOperation (ι.along F)) ⊗ Z' ⟶ W}
    (hω' : a' ≫ ω = fst _ _ ≫
      nerveMap (KeptOperation.toWhole (ι.along F) ⋙ Operation.along (F ⋙ Ψ) π))
    (hβ' : a' ≫ β = snd _ _ ≫ b') (g : Z ⟶ Z') (hg : g ≫ b' = b)
    (h : nerveMap (KeptOperation.along ι F) ▷ Z ≫ a = _ ◁ g ≫ a') :
    pullback.lift (pullback.fst (nerveMap (F ⋙ Ψ)) (correspondenceFamily.proj ω β p) ≫ nerveMap F)
        (pullback.snd _ _) ((Category.assoc _ _ _).trans pullback.condition) ≫
          partialReading ι p a hω hβ =
      partialReading (ι.along F) p a' hω' hβ' ≫ constantFamily.pullback b' p g hg := by
  refine (correspondenceFamily.span_along ι F p _ _ _).trans
    (span_pullback (ι.along F) p _ _ _ _ _ _ ?_ _ _).symm
  have h' := congrArg (lift (pullback.fst (nerveMap (KeptOperation.toKept (ι.along F)))
    (constantOperations Z)) (pullback.snd _ _ ≫ snd _ _) ≫ ·) h
  simp only [lift_whiskerRight_assoc, lift_whiskerLeft_assoc, Category.assoc] at h'
  have e := alongPoints_fst ι F (ω₂ := constantOperations Z)
  have e' := alongPoints_snd ι F (ω₂ := constantOperations Z)
  rw [partialPoints, keptMap, partialPoints, comp_lift_assoc, comp_lift_assoc, e, reassoc_of% e',
    pullback.lift_fst, pullback.lift_snd_assoc, Category.assoc, whiskerLeft_snd]
  exact h'.symm

variable (p) in
/-- **Readings at points over all operations.** -/
theorem selectedReading_eq_partialReading {a : nerve (Operation (Ψ ⋙ π)) ⊗ Z ⟶ W}
    (hω : a ≫ ω = fst _ _ ≫ nerveMap (Operation.along Ψ π)) (hβ : a ≫ β = snd _ _ ≫ b) :
    selectedReading ι p a hω hβ = partialReading ι p (nerveMap (KeptOperation.toWhole ι) ▷ Z ≫ a)
      (by rw [Category.assoc, hω, whiskerRight_fst_assoc]; rfl)
      (by rw [Category.assoc, hβ, whiskerRight_snd_assoc]) := by
  refine correspondenceFamily.span_congr ι p _ _ _ ?_ _ _
  rw [selectedPoints, partialPoints, lift_whiskerRight_assoc]

end SatakeTheory.MainEquivalence

end
