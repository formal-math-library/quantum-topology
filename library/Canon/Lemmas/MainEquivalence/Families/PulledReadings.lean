import Canon.Lemmas.MainEquivalence.Commutators.ReversedFamilies

/-!
# Readings of pullbacks at points over other points

A family on correspondences pulls back along maps of the spaces over the operations.  Let points of
the first space lie over points of the second one.  Then the readings of a pullback at the former
are the pullbacks of the readings at the latter.

## Main results

* `SatakeTheory.MainEquivalence.pullback_familyReading_square`
-/

universe w

open CategoryTheory Limits SSet MonoidalCategory CartesianMonoidalCategory InfinityCat
  SatakeTheory.CoarseFunctor

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {O D : Type w} [Category.{0} O] [Category.{0} D] {Ψ : D ⥤ O} {π : O ⥤ FinPtd.{w}}
  {B E W W' Z Z' : SSet.{w}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B}
  {ω' : W' ⟶ nerve (Operation π)} {β' : W' ⟶ B} {b : Z ⟶ B} {b' : Z' ⟶ B} {p : E ⟶ B ⊗ NFin.{w}}
  {a : nerve (Operation (Ψ ⋙ π)) ⊗ Z ⟶ W} (hω : a ≫ ω = fst _ _ ≫ nerveMap (Operation.along Ψ π))
  (hβ : a ≫ β = snd _ _ ≫ b) {a' : nerve (Operation (Ψ ⋙ π)) ⊗ Z' ⟶ W'}
  (hω' : a' ≫ ω' = fst _ _ ≫ nerveMap (Operation.along Ψ π)) (hβ' : a' ≫ β' = snd _ _ ≫ b')
  (g : W ⟶ W') (gω : g ≫ ω' = ω) (gβ : g ≫ β' = β) (f : Z ⟶ Z') (hf : f ≫ b' = b)

/-- **The readings of a pullback** are the pullbacks of the readings. -/
theorem pullback_familyReading_square (h : a ≫ g = _ ◁ f ≫ a') :
    pullback.lift (pullback.fst (nerveMap Ψ) (correspondenceFamily.proj ω' β' p))
        (pullback.snd _ _ ≫ correspondenceFamily.pullback p g gω gβ)
          (pullback.condition.trans (Category.assoc _ (correspondenceFamily.pullback p g gω gβ)
            (correspondenceFamily.proj ω β p)).symm) ≫ familyReading p a hω hβ =
      familyReading p a' hω' hβ' ≫ constantFamily.pullback b' p f hf := by
  have hω₁ : (a ≫ g) ≫ ω' = fst _ _ ≫ nerveMap (Operation.along Ψ π) :=
    (Category.assoc _ _ _).trans ((congrArg (a ≫ ·) gω).trans hω)
  have hβ₁ : (a ≫ g) ≫ β' = snd _ _ ≫ b :=
    (Category.assoc _ _ _).trans ((congrArg (a ≫ ·) gβ).trans hβ)
  have h₁ := familyReading_square (p := p) hω₁ hβ₁ (𝟭 D) (a' := a') hω' hβ' f hf
    ((congrArg (· ≫ a ≫ g) (id_whiskerRight _ _)).trans ((Category.id_comp _).trans h))
  refine (pullback_familyReading p hω hβ g gω gβ hω₁ hβ₁).trans (Eq.trans ?_ h₁)
  refine (Category.id_comp _).symm.trans (congrArg (· ≫ familyReading p (a ≫ g) hω₁ hβ₁) ?_)
  exact pullback.hom_ext (Eq.trans (Category.id_comp _) (pullback.lift_fst _ _ _).symm)
    (Eq.trans (Category.id_comp _) (pullback.lift_snd _ _ _).symm)

end SatakeTheory.MainEquivalence
