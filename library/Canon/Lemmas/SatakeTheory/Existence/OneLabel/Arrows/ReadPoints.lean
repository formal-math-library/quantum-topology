import Canon.Lemmas.LanglandsTheory.Hecke.FibreSpaces
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Arrows.Evaluation

/-!
# Points over the operations of a diagram from objects over them

Let a category be cofibred in groupoids over operations and algebras and let its chains give the
points over animated algebras.  A prestack in groupoids whose points have objects over all
operations between values of a diagram, functorially, has points over these operations.

## Main definitions and results

* `SatakeTheory.PlacedPoints.ofReading`: the points.
* `SatakeTheory.PlacedPoints.ofReading_comp`: they are natural in the prestack and the operations.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat DerivedGeometry LanglandsSpectral
open DerivedGeometry.ClassicalPrestack (deRhamPoints)

namespace SatakeTheory

variable {k : Type u} [CommRing k] {J O : Type (u + 1)} [Category.{0} J] [Category.{0} O]
  {D : J ⥤ O} {π : O ⥤ FinPtd.{u + 1}}
  {C : Type (u + 1)} [Category.{u} C] {p : C ⥤ Operation π × CommAlgCat.{u} k}
  {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)} {a : W ⟶ animatedAlgebras k}
  {c : W ⟶ nerve C}
  (hc : IsPullback c (lift ω a)
    (lift (smallNerveMap (p ⋙ CategoryTheory.Prod.fst _ _))
      (nerveMap (p ⋙ CategoryTheory.Prod.snd _ _)))
    (nerve (Operation π) ◁ animatedAlgebras.reducedPiZero k))
  {Z : ClassicalPrestack k}

/-- Chains of points and of operations as chains of pairs. -/
def pairChains : Z.points ⊗ nerve (Operation (D ⋙ π)) ⟶ nerve (Z.obj × Operation (D ⋙ π)) where
  app d := ↾fun x => Functor.prod' (x.1 : ComposableArrows Z.obj d.unop.len)
    (x.2 : ComposableArrows (Operation (D ⋙ π)) d.unop.len)

variable (D π Z) in
/-- The dg points of the de Rham prestack over operations as chains of pairs. -/
def dgPairs : (Prestack.dgPoints Z.deRham : SSet.{u + 1}) ⊗ nerve (Operation (D ⋙ π)) ⟶
    nerve (Z.obj × Operation (D ⋙ π)) :=
  ((Prestack.dgPoints Z.deRham).ι ≫ fst _ _ ≫ deRhamPoints Z) ▷ _ ≫ pairChains

/-- The algebras of the chains of pairs are the reduced quotients of those of the dg points. -/
theorem dgPairs_fst : dgPairs D π Z ≫ nerveMap (CategoryTheory.Prod.fst _ _ ⋙ Z.p) =
    (fst _ _ ≫ (Prestack.dgPoints Z.deRham).ι ≫ fst _ _ ≫ Prestack.proj _) ≫
      animatedAlgebras.reducedPiZero k := by
  ext d ⟨⟨⟨⟨⟨x, b⟩, h⟩, r⟩, h'⟩, y⟩
  exact h

namespace PlacedPoints

/-- Chains of objects over the pairs lie over the operations and the reduced quotients. -/
theorem ofReading_w {Θ : Z.obj × Operation (D ⋙ π) ⥤ C}
    (h₁ : Θ ⋙ p ⋙ CategoryTheory.Prod.fst _ _ =
      CategoryTheory.Prod.snd _ _ ⋙ Operation.along D π)
    (h₂ : Θ ⋙ p ⋙ CategoryTheory.Prod.snd _ _ = CategoryTheory.Prod.fst _ _ ⋙ Z.p) :
    (dgPairs D π Z ≫ nerveMap Θ) ≫ lift (smallNerveMap (p ⋙ CategoryTheory.Prod.fst _ _))
      (nerveMap (p ⋙ CategoryTheory.Prod.snd _ _)) =
    lift (snd _ _ ≫ nerveMap (Operation.along D π))
      (fst _ _ ≫ (Prestack.dgPoints Z.deRham).ι ≫ fst _ _ ≫ Prestack.proj _) ≫
        nerve (Operation π) ◁ animatedAlgebras.reducedPiZero k := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · simp only [Category.assoc, lift_fst, whiskerLeft_fst]
    exact congrArg (dgPairs D π Z ≫ smallNerveMap ·) h₁
  · rw [Category.assoc, lift_snd, Category.assoc (lift _ _), whiskerLeft_snd, lift_snd_assoc]
    exact (congrArg (dgPairs D π Z ≫ nerveMap ·) h₂).trans dgPairs_fst

/-- **The points over the operations.** -/
def ofReading (Θ : Z.obj × Operation (D ⋙ π) ⥤ C)
    (h₁ : Θ ⋙ p ⋙ CategoryTheory.Prod.fst _ _ =
      CategoryTheory.Prod.snd _ _ ⋙ Operation.along D π)
    (h₂ : Θ ⋙ p ⋙ CategoryTheory.Prod.snd _ _ = CategoryTheory.Prod.fst _ _ ⋙ Z.p) :
    PlacedPoints D (pullback.fst a (toAnimated k) ≫ ω)
    (pullback.snd a (toAnimated k)) (Prestack.dgPoints.algebra Z.deRham) where
  points := pullback.lift (hc.lift (dgPairs D π Z ≫ nerveMap Θ)
    (lift (snd _ _ ≫ nerveMap (Operation.along D π))
      (fst _ _ ≫ (Prestack.dgPoints Z.deRham).ι ≫ fst _ _ ≫ Prestack.proj _))
    (ofReading_w h₁ h₂)) (fst _ _ ≫ Prestack.dgPoints.algebra Z.deRham) (by
      have h := congrArg (· ≫ snd _ _) (hc.lift_snd _ _ (ofReading_w h₁ h₂))
      simp only [Category.assoc, lift_snd] at h
      rw [h, Category.assoc]
      exact congrArg (fst _ _ ≫ ·) (Prestack.isPullback_dgPoints Z.deRham).w)
  points_toOperation := by
    have h := congrArg (· ≫ fst _ _) (hc.lift_snd _ _ (ofReading_w h₁ h₂))
    simp only [Category.assoc, lift_fst] at h
    rw [pullback.lift_fst_assoc, h]
  points_base := pullback.lift_snd _ _ _

variable {Z' : ClassicalPrestack k} {J' : Type (u + 1)} [Category.{0} J'] {D' : J' ⥤ O}
  (A : Operation (D' ⋙ π) ⥤ Operation (D ⋙ π)) (G : Z.toBasedCategory ⥤ᵇ Z'.toBasedCategory)
  {Θ : Z.obj × Operation (D ⋙ π) ⥤ C} {Θ' : Z'.obj × Operation (D' ⋙ π) ⥤ C}

/-- The chains of pairs are natural. -/
theorem dgPairs_comp (hΘ : G.toFunctor.prod (𝟭 _) ⋙ Θ' = (𝟭 Z.obj).prod A ⋙ Θ) :
    _ ◁ nerveMap A ≫ dgPairs D π Z ≫ nerveMap Θ =
      Prestack.dgPointsMap (ClassicalPrestack.deRhamMap G) ▷ _ ≫ dgPairs D' π Z' ≫ nerveMap Θ' :=
  congrArg (fun T => dgPairs D' π Z ≫ nerveMap T) hΘ.symm

/-- **Points from objects are natural**, in the prestack and in the operations. -/
theorem ofReading_comp (h₁ h₂ h₁' h₂')
    (hA : A ⋙ Operation.along D π = Operation.along D' π)
    (hΘ : G.toFunctor.prod (𝟭 _) ⋙ Θ' = (𝟭 Z.obj).prod A ⋙ Θ) :
    _ ◁ nerveMap A ≫ (ofReading hc Θ h₁ h₂).points =
      Prestack.dgPointsMap (ClassicalPrestack.deRhamMap G) ▷ _ ≫
        (ofReading hc Θ' h₁' h₂').points := by
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, ofReading, ofReading, pullback.lift_fst,
      pullback.lift_fst]
    refine hc.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, hc.lift_fst, hc.lift_fst]
      exact dgPairs_comp A G hΘ
    · rw [Category.assoc, Category.assoc, hc.lift_snd, hc.lift_snd, ← hA]
      rfl
  · rw [Category.assoc, Category.assoc, ofReading, ofReading, pullback.lift_snd,
      pullback.lift_snd]
    rfl

end PlacedPoints

end SatakeTheory

end
