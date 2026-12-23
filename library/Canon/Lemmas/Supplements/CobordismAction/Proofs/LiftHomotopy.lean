import Canon.HigherFusion.Ribbon.FixedPoint.Witnesses.EquivalentDiagrams
import Canon.Lemmas.HigherCat.Cylinder
import Canon.Lemmas.Supplements.CobordismAction.LiftRestriction

/-!
# Homotopic transformations have equivalent spaces of lifts

The spaces of lifts of a family of transformations, as a functor of the members of the family, are
determined up to equivalence by the homotopy class of the family.  Maps of the sources that are
levelwise weak equivalences do not change them either.

## Main results

* `Supplements.AreEquivalent.lifts_restrict`: invariance under weak equivalences of the sources.
* `Supplements.AreEquivalent.lifts_of_homotopy`: invariance under homotopies.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat

noncomputable section

namespace Supplements

variable {J K : Type} [SmallCategory J] [SmallCategory K]

/-- The inclusion of a simplicial set in its cylinder at the end `0` is a weak equivalence. -/
theorem isWeakEquivalence_ι₀ (X : SSet.{0}) : IsWeakEquivalence (SSet.ι₀ : X ⟶ X ⊗ Δ[1]) := by
  have h : IsWeakEquivalence (fst X Δ[1]) :=
    (isWeakEquivalence_ι₁ X).of_comp_left (by
      rw [SSet.ι₁_fst]
      exact isWeakEquivalence_id X)
  exact h.of_comp_right (by
    rw [SSet.ι₀_fst]
    exact isWeakEquivalence_id X)

/-- The cylinders on the values of diagrams. -/
abbrev cylinders (A : J ⥤ K ⥤ SSet.{0}) : J ⥤ K ⥤ SSet.{0} :=
  A ⋙ (Functor.whiskeringRight _ _ _).obj (tensorRight Δ[1])

/-- The ends `0` of the cylinders. -/
def endZero (A : J ⥤ K ⥤ SSet.{0}) : A ⟶ cylinders A where
  app _ := { app _ := SSet.ι₀, naturality _ _ _ := rfl }
  naturality _ _ _ := rfl

/-- The ends `1` of the cylinders. -/
def endOne (A : J ⥤ K ⥤ SSet.{0}) : A ⟶ cylinders A where
  app _ := { app _ := SSet.ι₁, naturality _ _ _ := rfl }
  naturality _ _ _ := rfl

variable {E D : K ⥤ SSet.{0}} (p : E ⟶ D) {S A B S' A' B' : J ⥤ K ⥤ SSet.{0}} {i : S ⟶ A}
  {r : A ⟶ B} {i' : S' ⟶ A'} {r' : A' ⟶ B'} (hE : ∀ k, SSet.KanComplex (E.obj k))
  (hD : ∀ k, SSet.KanComplex (D.obj k))

include hE hD

/-- Levelwise weak equivalences of the sources do not change the spaces of lifts. -/
theorem AreEquivalent.lifts_restrict (s : S' ⟶ S) (a : A' ⟶ A) (b : B' ⟶ B) (h : i' ≫ a = s ≫ i)
    (h' : r' ≫ b = a ≫ r) (hs : ∀ j k, IsWeakEquivalence ((s.app j).app k))
    (ha : ∀ j k, IsWeakEquivalence ((a.app j).app k)) :
    AreEquivalent (lifts p i r)
      (CategoryOfElements.map (transformationVertices.precomp E b) ⋙ lifts p i' r') :=
  .of_isWeakEquivalence (fun _ => kanComplex_liftSpace p hE hD _) (lifts.restrict p s a b h h')
    fun x => isWeakEquivalence_liftSpace_restrict p _ _ (b.app x.1.unop) hE hD (hs _) (ha _) _
      (congrArg (fun t => t.app x.1.unop) h') rfl

/-- Homotopic families of transformations have equivalent spaces of lifts. -/
theorem AreEquivalent.lifts_of_homotopy (i : S ⟶ A) (r : A ⟶ B) {T : Jᵒᵖ ⥤ Type}
    (z : T ⟶ transformationVertices E (cylinders B)) {z₀ z₁ : T ⟶ transformationVertices E B}
    (h₀ : z ≫ transformationVertices.precomp E (endZero B) = z₀)
    (h₁ : z ≫ transformationVertices.precomp E (endOne B) = z₁) :
    AreEquivalent (CategoryOfElements.map z₀ ⋙ lifts p i r)
      (CategoryOfElements.map z₁ ⋙ lifts p i r) := by
  subst h₀ h₁
  let I := Functor.whiskerRight i ((Functor.whiskeringRight K _ _).obj (tensorRight Δ[1]))
  let R := Functor.whiskerRight r ((Functor.whiskeringRight K _ _).obj (tensorRight Δ[1]))
  have e₀ := AreEquivalent.lifts_restrict (i := I) (r := R) (i' := i) (r' := r) p hE hD (endZero S)
    (endZero A) (endZero B) rfl rfl (fun _ _ => isWeakEquivalence_ι₀ _)
      fun _ _ => isWeakEquivalence_ι₀ _
  have e₁ := AreEquivalent.lifts_restrict (i := I) (r := R) (i' := i) (r' := r) p hE hD (endOne S)
    (endOne A) (endOne B) rfl rfl (fun _ _ => isWeakEquivalence_ι₁ _)
      fun _ _ => isWeakEquivalence_ι₁ _
  exact (e₀.symm.trans e₁).restrict (CategoryOfElements.map z)

end Supplements

end
