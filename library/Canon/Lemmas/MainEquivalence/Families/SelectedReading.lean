import Canon.Lemmas.SatakeTheory.CoarseFunctor.Fusion.FamilyReading
import Canon.Lemmas.SatakeTheory.Tori.Scalars.SpanAlong
import Canon.Lemmas.SatakeTheory.Tori.Scalars.SpanHomotopy

/-!
# Families read at some of the positions

Let a space have points in the spaces over the operations between some operators.  Then the sections
of a family on correspondences are read at the points of this space at some of the positions, when
no other position goes to these.

## Main definitions and results

* `SatakeTheory.MainEquivalence.selectedReading`: the map of families.
* `SatakeTheory.MainEquivalence.selectedReading_square`: it is natural in the operators and in the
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
  (a : nerve (Operation (Ψ ⋙ π)) ⊗ Z ⟶ W)

/-- The points of the space over the operations whose output is read. -/
def selectedPoints : pullback (nerveMap (KeptOperation.toKept ι)) (constantOperations Z) ⟶ W :=
  lift (pullback.fst _ _ ≫ nerveMap (KeptOperation.toWhole ι)) (pullback.snd _ _ ≫ snd _ _) ≫ a

variable (hω : a ≫ ω = fst _ _ ≫ nerveMap (Operation.along Ψ π)) (hβ : a ≫ β = snd _ _ ≫ b)

include hω in
theorem selectedPoints_operation : selectedPoints ι a ≫ ω =
    pullback.fst _ _ ≫ nerveMap (KeptOperation.toWhole ι ⋙ Operation.along Ψ π) := by
  rw [selectedPoints, Category.assoc, hω, lift_fst_assoc]
  rfl

include hβ in
theorem selectedPoints_base :
    selectedPoints ι a ≫ β = pullback.snd _ _ ≫ snd _ _ ≫ b := by
  rw [selectedPoints, Category.assoc, hβ, lift_snd_assoc, Category.assoc]

variable (p) in
/-- **The sections of a family at some of the positions**, at the points of one space. -/
def selectedReading :
    pullback (nerveMap Ψ) (correspondenceFamily.proj ω β p) ⟶ constantFamily b p :=
  correspondenceFamily.span ι p (selectedPoints ι a) (selectedPoints_operation ι a hω)
    (selectedPoints_base ι a hβ)

variable {a} in
/-- **Readings are natural** in the operators and in the space. -/
theorem selectedReading_square (F : D' ⥤ D) {a' : nerve (Operation ((F ⋙ Ψ) ⋙ π)) ⊗ Z' ⟶ W}
    (hω' : a' ≫ ω = fst _ _ ≫ nerveMap (Operation.along (F ⋙ Ψ) π)) (hβ' : a' ≫ β = snd _ _ ≫ b')
    (g : Z ⟶ Z') (hg : g ≫ b' = b)
    (h : nerveMap (Operation.along F (Ψ ⋙ π)) ▷ Z ≫ a = _ ◁ g ≫ a') :
    pullback.lift (pullback.fst (nerveMap (F ⋙ Ψ)) (correspondenceFamily.proj ω β p) ≫ nerveMap F)
        (pullback.snd _ _) ((Category.assoc _ _ _).trans pullback.condition) ≫
          selectedReading ι p a hω hβ =
      selectedReading (ι.along F) p a' hω' hβ' ≫ constantFamily.pullback b' p g hg := by
  refine (correspondenceFamily.span_along ι F p _ _ _).trans
    (span_pullback (ι.along F) p _ _ _ _ _ _ ?_ _ _).symm
  have h' := congrArg (lift (pullback.fst (nerveMap (KeptOperation.toKept (ι.along F)))
    (constantOperations Z) ≫ nerveMap (KeptOperation.toWhole (ι.along F)))
      (pullback.snd _ _ ≫ snd _ _) ≫ ·) h
  simp only [lift_whiskerRight_assoc, lift_whiskerLeft_assoc, Category.assoc] at h'
  have e := alongPoints_fst ι F (ω₂ := constantOperations Z)
  have e' := alongPoints_snd ι F (ω₂ := constantOperations Z)
  rw [selectedPoints, keptMap, selectedPoints, comp_lift_assoc, comp_lift_assoc,
    reassoc_of% e, reassoc_of% e', pullback.lift_fst_assoc, pullback.lift_snd_assoc,
    Category.assoc, whiskerLeft_snd]
  exact h'.symm

end SatakeTheory.MainEquivalence

end
