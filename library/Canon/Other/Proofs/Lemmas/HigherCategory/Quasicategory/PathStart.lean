import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.InvertibleHomotopy
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.PathDiagram
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.SpecialHorn
import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations

/-!
# The starts of invertible paths

In a quasicategory invertible homotopies extend from their starting ends, so the starts of the
invertible paths of a map into one form a trivial fibration.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open SSet.modelCategoryQuillen

universe u

namespace SSet

variable {X Y A : SSet.{u}}

/-- The edge traced under a homotopy, read on the interval put first. -/
theorem cylinderEdge_braiding_comp {g g' : A ⟶ Y} (H : Homotopy g g') (c : A _⦋0⦌) :
    cylinderEdge ((β_ (Δ[1] : SSet.{u}) A).hom ≫ H.h) c = (H.track c).edge := by
  refine congrArg (H.h.app _) (Prod.ext rfl ?_)
  exact stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
    (funext fun k ↦ by fin_cases k <;> rfl)))

/-- The starts of the invertible paths of a map into a quasicategory form a trivial fibration. -/
theorem rlp_pathStart [Quasicategory Y] (f : X ⟶ Y) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (pathStart f) := by
  rw [rlp_monomorphisms]
  rintro _ _ _ ⟨m⟩
  refine ⟨fun {a b} sq ↦ ?_⟩
  obtain ⟨H, hH, hHw⟩ := exists_homotopy_pathSpace a
  let S : (Δ[m] : SSet.{u}).Subcomplex := ∂Δ[m]
  obtain ⟨L, hL₀, hLA, hL⟩ := exists_cylinder_extension hasEquivalenceHornFillers S (b ≫ f)
    ((β_ (Δ[1] : SSet.{u}) _).hom ≫ H.h)
    (fun c ↦ isEquivalenceEdge_of_edge_eq (cylinderEdge_braiding_comp H c).symm (hH c))
    (by
      have e₀ : atTime 0 (S : SSet.{u}) ≫ (β_ (Δ[1] : SSet.{u}) (S : SSet.{u})).hom = ι₀ :=
        CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
      rw [← Category.assoc, e₀, H.h₀, ← Category.assoc, sq.w, Category.assoc])
  let K : Homotopy (b ≫ f) (ι₁ ≫ (β_ (Δ[m] : SSet.{u}) _).hom ≫ L) :=
    { h := (β_ (Δ[m] : SSet.{u}) _).hom ≫ L
      rel := by ext _ ⟨⟨_, e⟩, _⟩; exact e.elim
      h₀ := by rw [← Category.assoc]; exact hL₀
      h₁ := rfl }
  have hK : K.IsInvertible := fun x ↦ by
    refine isEquivalenceEdge_of_edge_eq ?_ (hL x)
    exact (congrArg (fun t ↦ t.app (op ⦋1⦌) (stdSimplex.objEquiv.symm (𝟙 _),
      (Δ[m] : SSet.{u}).σ 0 x)) (SymmetricCategory.symmetry_assoc _ _ L).symm).trans
        (cylinderEdge_braiding_comp K x)
  obtain ⟨l, hl, -, hlp⟩ := exists_hom_pathSpace b K hK
  refine ⟨⟨⟨l, ?_, hl⟩⟩⟩
  refine hom_ext fun k ↦ ConcreteCategory.hom_ext _ _ fun w ↦ PathSimplex.ext ?_ ?_
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app hl k) w.1).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app sq.w k) w).symm
  · refine (hlp k w.1).trans (Eq.trans ?_ (hHw k w))
    have e : (yonedaEquiv.symm w.1 : stdSimplex.obj k.unop ⟶ Δ[m]) =
        yonedaEquiv.symm w ≫ S.ι := by
      rw [yonedaEquiv_symm_comp]
      rfl
    rw [e, comp_whiskerRight_assoc]
    refine congrArg (_ ≫ ·) ?_
    show S.ι ▷ Δ[1] ≫ (β_ (Δ[m] : SSet.{u}) _).hom ≫ L = H.h
    rw [BraidedCategory.braiding_naturality_left_assoc, hLA, SymmetricCategory.symmetry_assoc]

end SSet
