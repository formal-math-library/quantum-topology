import Canon.DerivedGeometry.PrestackProduct
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.DiscretePoints
import Canon.Lemmas.InfinityCat.Corepresenting

/-!
# Families of points of a product

Let `R` be the algebra of a point of a prestack `S`.  A functorial family of points of a prestack
`Y` gives a family of points of `S × Y`, indexed by the members of the family whose algebras lie
under `R`.

## Main result

* `SatakeTheory.MainEquivalence.exists_familyPoints`: the family.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack

namespace SatakeTheory.MainEquivalence

/-- A family of points of `Y` gives one of `S × Y`, over the algebras under that of a point of
`S`. -/
theorem exists_familyPoints {k : Type u} [CommRing k] {S Y : Prestack k} (x₀ : DiscretePoint S.proj)
    {J : Type (u + 1)} [Category.{u} J] (Φ : J ⥤ CommAlgCat.{u} k)
    {f : (nerve J : SSet.{u + 1}) ⟶ Y.points}
    (hf : f ≫ Y.proj = nerveMap Φ ≫ animatedAlgebras.ofAlgebraFunctor k) :
    ∃ g : (nerve (StructuredArrow x₀.R Φ) : SSet.{u + 1}) ⟶ (Prestack.prod S Y).points,
      g ≫ Hom.points (Prestack.prod.snd S Y) =
        (nerveMap (StructuredArrow.proj x₀.R Φ) : _ ⟶ (nerve J : SSet.{u + 1})) ≫ f ∧
      ∀ A : StructuredArrow x₀.R Φ, ∃ a : Edge x₀.pt ((Hom.points (Prestack.prod.fst S Y)).app _
        (g.app _ (nerveEquiv.symm A))), S.proj.app _ a.edge = (discreteEdge A.hom).edge := by
  have hi : IsStronglyInitial (nerveEquiv.symm (Under.mk (𝟙 x₀.R)) :
      (nerve (Under x₀.R) : SSet.{u + 1}) _⦋0⦌) := fun n τ hτ =>
    nerve_boundary_extension_of_isInitial Under.mkIdInitial n τ hτ
  let F := StructuredArrow.toUnder x₀.R Φ
  obtain ⟨σ, hσ, hσ'⟩ : ∃ σ : nerve (Under x₀.R) ⟶ S.points, _ ∧ _ :=
    S.property.exists_map_of_isStronglyInitial
      (nerveMap (Under.forget x₀.R) ≫ animatedAlgebras.ofAlgebraFunctor k) hi x₀.pt x₀.over
  have w : (nerveMap F ≫ σ) ≫ S.proj =
      ((nerveMap (StructuredArrow.proj x₀.R Φ) : _ ⟶ (nerve J : SSet.{u + 1})) ≫ f) ≫ Y.proj := by
    rw [Category.assoc, hσ, Category.assoc, hf]
    rfl
  obtain ⟨g, h₁, h₂⟩ : ∃ g : _ ⟶ (Prestack.prod S Y).points,
      g ≫ Hom.points (Prestack.prod.fst S Y) = _ ∧ g ≫ Hom.points (Prestack.prod.snd S Y) = _ :=
    (IsPullback.of_hasPullback S.proj Y.proj).exists_lift _ _ w
  refine ⟨g, h₂, fun A => ?_⟩
  let e := nerve.edgeMk (Under.homMk A.hom : Under.mk (𝟙 x₀.R) ⟶ F.obj A)
  have h : σ.app (op ⦋0⦌) (nerveEquiv.symm (F.obj A)) =
      (Hom.points (Prestack.prod.fst S Y)).app (op ⦋0⦌) (g.app (op ⦋0⦌) (nerveEquiv.symm A)) := by
    rw [← show (nerveMap F).app (op ⦋0⦌) (nerveEquiv.symm A) = nerveEquiv.symm (F.obj A) from
      ComposableArrows.ext₀ rfl]
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app h₁ (op ⦋0⦌)) (nerveEquiv.symm A)).symm
  have he : (nerveMap (Under.forget x₀.R)).app (op ⦋1⦌) e.edge = (nerve.edgeMk A.hom).edge :=
    ComposableArrows.ext₁ rfl rfl (by simp; rfl)
  refine ⟨(e.map σ).ofEq hσ' h, ?_⟩
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app hσ (op ⦋1⦌)) e.edge).trans
    (congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋1⦌)) he)

end SatakeTheory.MainEquivalence
