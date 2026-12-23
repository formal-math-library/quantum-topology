import Canon.Other.Proofs.Lemmas.HigherCategory.Nerve.Cylinder
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.ColimitCylinder
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.FunctorHomotopy
import Canon.Other.Proofs.Lemmas.HigherCategory.EquivalenceEdge

/-!
# Homotopies of cylinders from natural transformations

A natural transformation of diagrams on a prism, all of whose components are sent to equivalences
and which is one arrow at the end `1`, gives an invertible homotopy of the cylinders moving the
cone point along the image of that arrow.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial

universe u

namespace Canon

variable {K D : Type} [SmallCategory K] [SmallCategory D]

/-- An arrow of a category as an edge of its nerve. -/
def nerveEdge {a b : D} (t : a ⟶ b) :
    SSet.Edge (X := SSet.uliftFunctor.{u, 0}.obj (nerve D)) ⟨ComposableArrows.mk₀ a⟩
      ⟨ComposableArrows.mk₀ b⟩ :=
  SSet.Edge.mk ⟨ComposableArrows.mk₁ t⟩ (ULift.ext _ _ (ComposableArrows.ext₀ rfl))
    (ULift.ext _ _ (ComposableArrows.ext₀ rfl))

/-- A natural transformation of diagrams on a prism sent componentwise to equivalences gives an
invertible homotopy of their cylinders, which moves a constant end along one arrow. -/
theorem exists_homotopy_nerveCylinder {T T' : Fin 2 × K ⥤ D} (θ : T ⟶ T') {X : SSet.{u}}
    (P : SSet.uliftFunctor.{u, 0}.obj (nerve D) ⟶ X)
    (hθ : ∀ x, SSet.IsEquivalenceEdge_o ((nerveEdge (θ.app x)).map P)) {a b : D} (t : a ⟶ b)
    (hT : Prod.sectR (1 : Fin 2) K ⋙ T = (Functor.const K).obj a)
    (hT' : Prod.sectR (1 : Fin 2) K ⋙ T' = (Functor.const K).obj b)
    (ht : ∀ x, HEq (θ.app (1, x)) t) :
    ∃ L : SSet.Homotopy (nerveCylinder K ≫ SSet.uliftFunctor.{u, 0}.map (nerveMap T) ≫ P)
        (nerveCylinder K ≫ SSet.uliftFunctor.{u, 0}.map (nerveMap T') ≫ P),
      L.IsInvertible ∧
        SSet.ι₁ ▷ Δ[1] ≫ L.h = snd _ _ ≫ SSet.yonedaEquiv.symm ((nerveEdge t).map P).edge := by
  let M := nerveCylinder.{u} K ▷ Δ[1] ≫ nerveCylinder (Fin 2 × K) ≫
    SSet.uliftFunctor.{u, 0}.map (nerveMap (Functor.uncurry.obj (ComposableArrows.mk₁ θ))) ≫ P
  have h₀ : SSet.ι₀ ≫ M = nerveCylinder K ≫ SSet.uliftFunctor.{u, 0}.map (nerveMap T) ≫ P := by
    rw [SSet.ι₀_comp_assoc, reassoc_of% ι₀_nerveCylinder_mk₁ θ]
  have h₁ : SSet.ι₁ ≫ M = nerveCylinder K ≫ SSet.uliftFunctor.{u, 0}.map (nerveMap T') ≫ P := by
    rw [SSet.ι₁_comp_assoc, reassoc_of% ι₁_nerveCylinder_mk₁ θ]
  refine ⟨SSet.Homotopy.ofCylinder M h₀ h₁, fun p ↦ ?_, ?_⟩
  · let y := (nerveCylinder.{u} K).app (op ⦋0⦌) p
    refine SSet.isEquivalenceEdge_of_edge_eq ?_
      (hθ ((show ComposableArrows _ 0 from y.down).obj 0))
    refine congrArg (P.app _) (ULift.ext _ _ ?_)
    refine ComposableArrows.ext₁ rfl rfl ?_
    show θ.app _ = 𝟙 _ ≫ (θ.app _ ≫ T'.map ((y.down.map' 0 0))) ≫ 𝟙 _
    simp only [Category.id_comp, Category.comp_id]
    exact (Category.comp_id _).symm.trans (congrArg (θ.app _ ≫ ·)
      ((congrArg T'.map (CategoryTheory.Functor.map_id _ _)).trans (T'.map_id _)).symm)
  · show SSet.ι₁ ▷ Δ[1] ≫ M = _
    rw [reassoc_of% ι₁_whiskerRight_nerveCylinder_mk₁ θ t hT hT' ht]
    exact congrArg (snd _ _ ≫ ·) (SSet.yonedaEquiv_symm_comp _ P)

end Canon
