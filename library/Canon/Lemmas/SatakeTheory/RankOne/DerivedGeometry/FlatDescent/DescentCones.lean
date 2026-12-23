import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.Stackification
import Canon.Lemmas.DerivedGeometry.SmoothDescent.ProductModules
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.FlatDescent.AnimatedProducts

/-!
# Descent of modules along the cones that define derived stacks

Given flat descent over semifree algebras, every model over animated algebras of the family of
modules has descent along finite product diagrams and along augmented Čech conerves of étale
faithfully flat maps.

## Main results

* `DerivedGeometry.isEquivalence_restrict_of_isProductDiagram`: finite products;
* `DerivedGeometry.isEquivalence_restrict_descentCone`: all descent cones.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- The opposite of the shape of a product, as the factors with an initial object adjoined. -/
def productShapeIso (n : ℕ) :
    nerve (WithInitial (Discrete (ULift.{u + 1} (Fin n)))ᵒᵖ) ≅ nerve (ProductShape.{u} n)ᵒᵖ where
  hom := nerveMap (WithTerminal.opEquiv _).inverse
  inv := nerveMap (WithTerminal.opEquiv _).functor
  hom_inv_id := by
    have h : (WithTerminal.opEquiv (Discrete (ULift.{u + 1} (Fin n)))).inverse ⋙
        (WithTerminal.opEquiv _).functor =
        𝟭 (WithInitial (Discrete (ULift.{u + 1} (Fin n)))ᵒᵖ) :=
      CategoryTheory.Functor.ext (fun x => by cases x <;> rfl) fun x y f => by
        cases x with
        | star => exact WithInitial.starInitial.hom_ext _ _
        | of x => cases y with
          | star => exact (WithInitial.false_of_to_star f).elim
          | of y => exact ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact congrArg nerveMap h
  inv_hom_id := by
    have h : (WithTerminal.opEquiv (Discrete (ULift.{u + 1} (Fin n)))).functor ⋙
        (WithTerminal.opEquiv _).inverse =
        𝟭 (ProductShape.{u} n)ᵒᵖ :=
      CategoryTheory.Functor.ext (fun x => by rcases x with ⟨_ | _⟩ <;> rfl) fun x y f => by
        rcases x with ⟨x⟩; rcases y with ⟨y⟩
        cases x <;> cases y
        · exact ((Category.id_comp _).trans (Category.comp_id _)).symm
        · exact (show PEmpty from f.unop).elim
        · exact Quiver.Hom.unop_inj (WithTerminal.starTerminal.hom_ext _ _)
        · exact ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact congrArg nerveMap h

/-- A model over animated algebras of the family of modules takes finite products to products. -/
theorem isEquivalence_restrict_of_isProductDiagram (hT : InfinityCat.IsEquivalence (toAnimated k))
    {XM : SSet.{u + 1}} {qM : XM ⟶ (animatedAlgebras k : SSet.{u + 1}) ⊗ NFin.{u + 1}}
    (hqM : IsCoCartesianFibration qM) {j : moduleFamily k ⟶ XM} (hj : InfinityCat.IsEquivalence j)
    (hw : j ≫ qM = moduleFamilyProj k ≫ toAnimated k ▷ NFin.{u + 1}) {n : ℕ}
    {F : nerve (ProductShape.{u} n)ᵒᵖ ⟶ animatedAlgebras k} (hF : IsProductDiagram F) :
    InfinityCat.IsEquivalence (coCartesianSectionsRestrict qM (F ▷ NFin.{u + 1})
      (nerveMap (WithTerminal.incl (C := Discrete (ULift.{u + 1} (Fin n)))).op)) := by
  have hM := isCoCartesianFibration_moduleFamilyProj k
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have := hM.1
  have := quasicategory_of_innerFibration (moduleFamilyProj k)
  obtain ⟨R, T, φ, Y, hR, hφY, hφ, hYF⟩ := exists_product_of_animated hT hF
  refine isEquivalence_restrict_of_toAnimated hT hM hqM hj hw _ hYF ?_
  let Q := (Discrete (ULift.{u + 1} (Fin n)))ᵒᵖ
  let e' : Q ⥤ Discrete (ULift.{u} (Fin n)) :=
    (Discrete.opposite _).functor ⋙ Discrete.functor fun t => ⟨⟨t.down⟩⟩
  let u' : Discrete (ULift.{u} (Fin n)) ⥤ Q := Discrete.functor fun p => op ⟨⟨p.down⟩⟩
  have h : e' ⋙ u' = 𝟭 Q := CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ =>
    Quiver.Hom.unop_inj (Subsingleton.elim _ _)
  have key := isEquivalence_restrict_of_product (k := k) (P₀ := Discrete (ULift.{u} (Fin n)))
    ⟨fun f => Discrete.ext (Discrete.eq_of_hom f), fun _ _ => inferInstance⟩ e' u' h
    ((productShapeIso n).hom ≫ Y) R ?_ (fun p => T p.as.down) (fun p => φ p.as.down) (fun p => ?_)
    fun d => ?_
  · refine isEquivalence_coCartesianSectionsRestrict_of_iso (Y ▷ NFin.{u + 1}) (productShapeIso n)
      (Iso.refl _) ?_ (by rw [← comp_whiskerRight]; exact key)
    rw [Iso.refl_hom, Category.id_comp]
    have hincl : WithInitial.incl ⋙ (WithTerminal.opEquiv _).inverse =
        (WithTerminal.incl (C := Discrete (ULift.{u + 1} (Fin n)))).op :=
      CategoryTheory.Functor.ext (fun _ => rfl) fun x y _ => by
        rcases x with ⟨x⟩; rcases y with ⟨y⟩
        exact Quiver.Hom.unop_inj (@Subsingleton.elim (y ⟶ x) inferInstance _ _)
    exact congrArg nerveMap hincl
  · exact (congrArg (Y.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)).trans hR
  · refine (congrArg (Y.app (op ⦋1⦌)) (?_ : _ = productEdge p.as.down)).trans (hφY p.as.down)
    exact ComposableArrows.ext₁ rfl rfl
      (Quiver.Hom.unop_inj (WithTerminal.starTerminal.hom_ext _ _))
  · refine ⟨fun a b hab => (hφ d).1 (funext fun i => congrFun hab ⟨⟨i⟩⟩), fun z => ?_⟩
    obtain ⟨c, hc⟩ := (hφ d).2 fun i => z ⟨⟨i⟩⟩
    exact ⟨c, funext fun p => congrFun hc p.as.down⟩

/-- **Models of the family of modules have descent along the descent cones**, given flat descent
over semifree algebras. -/
theorem isEquivalence_restrict_descentCone (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hflat : ∀ (R S : {R : CommDGAlgCat.{u} k // IsSemifree R}) (φ : R.1 ⟶ S.1),
      CommDGAlgCat.IsFaithfullyFlatMap φ →
      ∀ X : nerve (AsSmall.{u + 1} AugmentedSimplexCategory) ⟶ DGAlgebra k,
        IsAugmentedCechConerve (algebraEdge φ) X →
        X.app (op ⦋0⦌) augmentationIndex = algebraVertex R →
          InfinityCat.IsEquivalence (coCartesianSectionsRestrict (moduleFamilyProj k)
            (X ▷ NFin.{u + 1}) cosimplicialInclusion))
    {XM : SSet.{u + 1}} {qM : XM ⟶ (animatedAlgebras k : SSet.{u + 1}) ⊗ NFin.{u + 1}}
    (hqM : IsCoCartesianFibration qM) {j : moduleFamily k ⟶ XM} (hj : InfinityCat.IsEquivalence j)
    (hw : j ≫ qM = moduleFamilyProj k ≫ toAnimated k ▷ NFin.{u + 1}) (c : DescentCone k) :
    InfinityCat.IsEquivalence
      (coCartesianSectionsRestrict qM (c.cone.hom ▷ NFin.{u + 1}) c.inclusion.left) := by
  rcases c with ⟨n, F, hF⟩ | ⟨A, B, ⟨f, -, hf⟩, X, hX⟩
  · exact isEquivalence_restrict_of_isProductDiagram hT hqM hj hw hF
  · exact isEquivalence_restrict_of_flatDescent hT (isCoCartesianFibration_moduleFamilyProj k)
      hqM hj hw hflat f hf hX

end SatakeTheory.RankOne.DerivedGeometry

end
