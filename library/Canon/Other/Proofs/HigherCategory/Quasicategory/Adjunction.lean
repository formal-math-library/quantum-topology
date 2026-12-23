import Canon.Other.Proofs.HigherCategory.Quasicategory.Sifted
import Mathlib.AlgebraicTopology.SimplicialSet.CompStruct
import Mathlib.AlgebraicTopology.SimplicialSet.HomotopyCat
import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy

/-!
# Adjunctions of quasicategories

An adjunction between quasicategories is one in the homotopy 2-category, whose 2-cells are the
morphisms of the homotopy categories of the simplicial sets of functors: the classes of `η : 𝟙 → g ∘ f`
and `ε : f ∘ g → 𝟙` satisfy both triangle equalities there.
-/

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial

universe u

namespace SSet

variable {X Y : SSet.{u}}

theorem δ_yonedaEquiv_curry {k : ℕ} (φ : X ⊗ Δ[k + 1] ⟶ Y) (i : Fin (k + 2)) :
    ((ihom X).obj Y).δ i (yonedaEquiv (curry φ)) =
      yonedaEquiv (curry (X ◁ stdSimplex.map (SimplexCategory.δ i) ≫ φ)) := by
  rw [curry_natural_left, ← stdSimplex.yonedaEquiv_δ_comp]
  rfl

/-- The edge of the simplicial set of functors given by a map out of a cylinder. -/
noncomputable def funEdge {f g : X ⟶ Y} (φ : X ⊗ Δ[1] ⟶ Y) (h₀ : ι₀ ≫ φ = f)
    (h₁ : ι₁ ≫ φ = g) : Edge (homVertex_o f) (homVertex_o g) :=
  Edge.mk (yonedaEquiv (curry φ))
    ((δ_yonedaEquiv_curry φ 1).trans
      (congrArg (fun ψ ↦ yonedaEquiv (curry ψ)) (by
        rw [← h₀]
        refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun p ↦ ?_
        refine congrArg (φ.app m) (Prod.ext rfl (stdSimplex.ext _ _ fun i ↦ ?_))
        show (1 : Fin 2).succAbove (stdSimplex.asOrderHom p.2 i) = 0
        rw [Subsingleton.elim (α := Fin 1) (stdSimplex.asOrderHom p.2 i) 0]
        rfl)))
    ((δ_yonedaEquiv_curry φ 0).trans
      (congrArg (fun ψ ↦ yonedaEquiv (curry ψ)) (by
        rw [← h₁]
        refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun p ↦ ?_
        refine congrArg (φ.app m) (Prod.ext rfl (stdSimplex.ext _ _ fun i ↦ ?_))
        show (0 : Fin 2).succAbove (stdSimplex.asOrderHom p.2 i) = 1
        rw [Subsingleton.elim (α := Fin 1) (stdSimplex.asOrderHom p.2 i) 0]
        rfl)))

/-- The class of a map out of a cylinder in the homotopy category of the simplicial set of
functors, that is the 2-cell of the homotopy 2-category which it represents. -/
noncomputable def cylinderClass {f g : X ⟶ Y} (φ : X ⊗ Δ[1] ⟶ Y) (h₀ : ι₀ ≫ φ = f)
    (h₁ : ι₁ ≫ φ = g) :
    Truncated.HomotopyCategory.mk (V := (truncation 2).obj ((ihom X).obj Y)) (homVertex_o f) ⟶
      Truncated.HomotopyCategory.mk (homVertex_o g) :=
  Truncated.HomotopyCategory.homMk (funEdge φ h₀ h₁).toTruncated

/-- The natural transformations represented by `η` and `ε` are the unit and counit of an
adjunction with left adjoint `f` and right adjoint `g`: in the homotopy categories of functors
`ηg` followed by `gε` is the identity of `g`, and `fη` followed by `εf` is the identity of `f`.


-/
structure IsAdjunction {f : X ⟶ Y} {g : Y ⟶ X} (η : Homotopy (𝟙 X) (f ≫ g))
    (ε : Homotopy (g ≫ f) (𝟙 Y)) : Prop where
  /-- The triangle equality at the left adjoint. -/
  left_triangle :
    cylinderClass (η.h ≫ f) (f := f) (g := f ≫ g ≫ f) (by simp) (by simp) ≫
      cylinderClass (f ▷ Δ[1] ≫ ε.h) (g := f) (by rw [← Category.assoc, ι₀_comp]; simp)
        (by rw [← Category.assoc, ι₁_comp]; simp) = 𝟙 _
  /-- The triangle equality at the right adjoint. -/
  right_triangle :
    cylinderClass (g ▷ Δ[1] ≫ η.h) (f := g) (g := g ≫ f ≫ g)
        (by rw [← Category.assoc, ι₀_comp]; simp) (by rw [← Category.assoc, ι₁_comp]; simp) ≫
      cylinderClass (ε.h ≫ g) (g := g) (by simp) (by simp) = 𝟙 _

end SSet
