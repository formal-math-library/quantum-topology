import Canon.DerivedGeometry.DiscreteAlgebras
import Canon.DerivedGeometry.PrestackProduct
import Canon.Lemmas.InfinityCat.Corepresenting

/-!
# Points of products with affine prestacks

A diagram of points of a prestack `Y` over ordinary algebras and a point of a prestack `S` over an
ordinary algebra `R` give a diagram of points of the product, over the algebras of the diagram
under `R`.

## Main results

* `SatakeTheory.MainEquivalence.exists_productMap`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite Simplicial SSet InfinityCat DerivedGeometry
open DerivedGeometry.Prestack

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [CommRing k]

/-- **Points of products with affine prestacks**: a diagram of points of `Y` and a point of `S` over
`R` give points of the product, over the algebras of the diagram under `R`. -/
theorem exists_productMap {J : Type (u + 1)} [Category.{u} J] {α : J ⥤ CommAlgCat.{u} k}
    {S Y : Prestack k} (Φ : Over.mk (nerveMap α ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶ Y.obj)
    {x : S.points _⦋0⦌} {R : CommAlgCat.{u} k} (hR : S.proj.app _ x =
      (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (ComposableArrows.mk₀ R)) :
    ∃ Ψ : Over.mk (nerveMap (StructuredArrow.proj R α ⋙ α) ≫
        animatedAlgebras.ofAlgebraFunctor k) ⟶ (prod S Y).obj,
      Ψ.left ≫ Hom.points (prod.snd S Y) = nerveMap (StructuredArrow.proj R α) ≫ Φ.left ∧
        ∀ N : StructuredArrow R α, ∃ e : Edge x ((Hom.points (prod.fst S Y)).app _
            (Ψ.left.app _ (ComposableArrows.mk₀ N))),
          S.proj.app _ e.edge =
            (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋1⦌) (nerve.edgeMk N.hom).edge := by
  have hi : IsStronglyInitial (X := nerve (Under R)) (ComposableArrows.mk₀ (Under.mk (𝟙 R))) :=
    fun n σ hσ => nerve_boundary_extension_of_isInitial Under.mkIdInitial n σ hσ
  obtain ⟨f, hf, hx⟩ := leftFibrations.exists_map_of_isStronglyInitial S.property
    (nerveMap (Under.forget R) ≫ animatedAlgebras.ofAlgebraFunctor k) hi x
    (hR.trans (congrArg ((animatedAlgebras.ofAlgebraFunctor k).app _) (ComposableArrows.ext₀ rfl)))
  let F := nerveMap (StructuredArrow.toUnder R α) ≫ f
  let G := nerveMap (StructuredArrow.proj R α) ≫ Φ.left
  have hG : G ≫ Y.proj = nerveMap (StructuredArrow.proj R α ⋙ α) ≫
      animatedAlgebras.ofAlgebraFunctor k :=
    congrArg (nerveMap (StructuredArrow.proj R α) ≫ ·) (Over.w Φ)
  have hF : F ≫ S.proj = nerveMap (StructuredArrow.proj R α ⋙ α) ≫
      animatedAlgebras.ofAlgebraFunctor k :=
    congrArg (nerveMap (StructuredArrow.toUnder R α) ≫ ·) hf
  have h₁ : pullback.lift F G (hF.trans hG.symm) ≫ pullback.fst _ _ = F := pullback.lift_fst _ _ _
  have h₂ : pullback.lift F G (hF.trans hG.symm) ≫ pullback.snd _ _ = G := pullback.lift_snd _ _ _
  refine ⟨Over.homMk (pullback.lift F G (hF.trans hG.symm))
    ((congrArg (· ≫ Y.proj) h₂).trans hG), h₂, fun N => ?_⟩
  let g : Under.mk (𝟙 R) ⟶ (StructuredArrow.toUnder R α).obj N :=
    Under.homMk N.hom (Category.id_comp _)
  let e := (nerve.edgeMk g).map f
  refine ⟨Edge.mk e.edge (e.src_eq.trans hx) (e.tgt_eq.trans ?_), ?_⟩
  · have h : F.app (op ⦋0⦌) (ComposableArrows.mk₀ N) =
        f.app (op ⦋0⦌) (nerveEquiv.symm ((StructuredArrow.toUnder R α).obj N)) :=
      congrArg (f.app _) (ComposableArrows.ext₀ rfl)
    exact h.symm.trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app h₁ (op ⦋0⦌)) (ComposableArrows.mk₀ N)).symm
  · refine (ConcreteCategory.congr_hom (NatTrans.congr_app hf (op ⦋1⦌)) (nerve.edgeMk g).edge).trans
      (congrArg ((animatedAlgebras.ofAlgebraFunctor k).app _) ?_)
    exact ((nerve.edgeMk g).map (nerveMap (Under.forget R))).edge.ext₁ rfl rfl rfl

end SatakeTheory.MainEquivalence

end
