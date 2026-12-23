import Canon.Other.Proofs.HigherCategory.Quasicategory.Basic

/-!
# Pointed objects of a pointed diagram of simplicial sets

A diagram of simplicial sets with a compatible family of vertices has a diagram of slices under
these vertices. For a diagram of quasicategories these are the quasicategories of objects under
the chosen ones; in particular the slices of a monoidal quasicategory under its unit are again
monoidal.
-/

open CategoryTheory CartesianMonoidalCategory Simplicial

universe u v w

namespace SSet

variable {J : Type w} [Category.{v} J] (D : J ⥤ SSet.{u}) (p : (Functor.const J).obj Δ[0] ⟶ D)

namespace CoconeSimplex

variable {D p}

/-- The end `0` of a cocone under a point of a diagram, moved along an arrow of the diagram. -/
theorem hom_zero_map {i j : J} {m : SimplexCategoryᵒᵖ} (s : CoconeSimplex (p.app i) m) (f : i ⟶ j) :
    ι₀ ≫ s.hom ≫ D.map f = fst _ _ ≫ p.app j := by
  rw [s.ι₀_comp_hom]
  exact congrArg (fst _ _ ≫ ·) ((p.naturality f).symm.trans (Category.id_comp _))

end CoconeSimplex

/-- The diagram of objects under the points: at `j` the slice `D(j)^{p_j/}`.


-/
noncomputable def pointedDiagram : J ⥤ SSet.{u} where
  obj j := coconeSpace_o (p.app j)
  map {i j} f :=
    { app := fun m ↦ ↾fun s ↦
        { apex := (D.map f).app m s.apex
          hom := s.hom ≫ D.map f
          hom_zero := s.hom_zero_map f
          hom_one := s.ι₁_comp_hom (D.map f) }
      naturality := fun m m' a ↦ ConcreteCategory.hom_ext _ _ fun s ↦
        CoconeSimplex.ext (by exact NatTrans.naturality_apply (D.map f) a s.apex)
          (Category.assoc _ _ _) }
  map_id j := NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun s ↦
    CoconeSimplex.ext (congrArg (fun k ↦ k.app m s.apex) (D.map_id j))
      ((congrArg (s.hom ≫ ·) (D.map_id j)).trans (Category.comp_id _)))
  map_comp f g := NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun s ↦
    CoconeSimplex.ext (congrArg (fun k ↦ k.app m s.apex) (D.map_comp f g))
      ((congrArg (s.hom ≫ ·) (D.map_comp f g)).trans (Category.assoc _ _ _).symm))

/-- The map forgetting the pointings: the cone point. -/
noncomputable def pointedDiagram.forget : pointedDiagram D p ⟶ D where
  app j := coconeSpace_o.apex (p.app j)

end SSet
