import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Existence.Cells

/-!
# The objects of the space of composite algebras

The objects of the space of composite algebras are the algebras, as soon as these stay composite
when they are restricted and pushed forward.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial

universe u

namespace Canon.EnAlgebra

open MultiSimplex

variable {n : ℕ} {J : Type} [SmallCategory J] {F : J ⥤ (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}} {j : J}

/-- The maps into `([0], …, [0])` are the multi-simplices. -/
theorem forget_comp_intoZero :
    (Over.forget (MultiSimplex.zero n)).op ⋙ (EnAlgebra.intoZero n).op =
      𝟭 (Over (MultiSimplex.zero n))ᵒᵖ := by
  have hX : ∀ X : (Over (MultiSimplex.zero n))ᵒᵖ, X = op (Over.mk (toZero X.unop.left)) := by
    rintro ⟨⟨l, ⟨⟩, h⟩⟩
    obtain rfl : h = toZero l := funext fun i ↦ SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ (funext fun _ ↦ Subsingleton.elim (α := Fin 1) _ _))
    rfl
  refine CategoryTheory.Functor.ext (fun X ↦ (hX X).symm) fun X Y f ↦ ?_
  obtain ⟨⟨l, ⟨⟩, h⟩⟩ := X
  obtain rfl : h = toZero l := funext fun i ↦ SimplexCategory.Hom.ext _ _
    (OrderHom.ext _ _ (funext fun _ ↦ Subsingleton.elim (α := Fin 1) _ _))
  obtain ⟨⟨l', ⟨⟩, h'⟩⟩ := Y
  obtain rfl : h' = toZero l' := funext fun i ↦ SimplexCategory.Hom.ext _ _
    (OrderHom.ext _ _ (funext fun _ ↦ Subsingleton.elim (α := Fin 1) _ _))
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- An object is known by its algebra. -/
theorem ofObject_injective : Function.Injective (ofObject :
    ((moritaSpace F).obj (j, op (fun _ ↦ ⦋0⦌ : MultiSimplex (n + 1))) _⦋0⦌) →
      EnAlgebra (F.obj j)) := by
  intro x y h
  refine Subtype.ext (NerveSection.ext (funext fun m ↦ funext fun p ↦ ?_))
  have hp : (moritaVertex (fun _ ↦ ⦋0⦌ : MultiSimplex (n + 1)) ⦋0⦌ 0 0).app m
      ((nerveMap (EnAlgebra.intoZero n).op).app m
        ((nerveMap (Over.forget (MultiSimplex.zero n)).op).app m p.1)) = p := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · exact congrArg (fun G ↦ (show ComposableArrows _ _ from p.1) ⋙ G) forget_comp_intoZero
    · exact SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
        (OrderHom.ext _ _ (funext fun _ ↦ Subsingleton.elim (α := Fin 1) _ _)))
    · exact SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
        (OrderHom.ext _ _ (funext fun _ ↦ Subsingleton.elim (α := Fin 1) _ _)))
  refine eq_of_heq ((NerveSection.app_heq x.1 hp.symm).trans
    (HEq.trans ?_ (NerveSection.app_heq y.1 hp)))
  exact heq_of_eq (congrArg
    (fun A : EnAlgebra (F.obj j) ↦
      A.1.app (m := m) ((nerveMap (Over.forget (MultiSimplex.zero n)).op).app m p.1)) h)

/-- An algebra as a family over `([0], …, [0])`. -/
def toBimoduleFamily {G : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}} (A : EnAlgebra G) :
    BimoduleFamily G (fun _ ↦ ⦋0⦌ : MultiSimplex (n + 1)) :=
  ⟨A.1.pullback (moritaProjection _ ⦋0⦌), fun _ e _ he ↦
    A.2 (e ⋙ (Over.forget _).op) (isStronglyCocartesian_id _) he⟩

/-- If algebras stay composite, they are exactly the objects. -/
theorem bijective_ofObject
    (h : ∀ (A : EnAlgebra (F.obj j)) ⦃j' : J⦄ (f : j ⟶ j') ⦃v' : MultiSimplex (n + 1)⦄
      (g : v' ⟶ fun _ ↦ ⦋0⦌) i r,
        IsCompositeAlgebra ((A.toBimoduleFamily.toSection.transport (F.map f) g (𝟙 _)).atVertex i
            r)) :
    Function.Bijective (ofObject :
      ((moritaSpace F).obj (j, op (fun _ ↦ ⦋0⦌ : MultiSimplex (n + 1))) _⦋0⦌) →
        EnAlgebra (F.obj j)) :=
  ⟨ofObject_injective, fun A ↦
    ⟨⟨A.toBimoduleFamily.toSection, A.toBimoduleFamily.isMoritaFamily F (h A)⟩, rfl⟩⟩

end Canon.EnAlgebra
