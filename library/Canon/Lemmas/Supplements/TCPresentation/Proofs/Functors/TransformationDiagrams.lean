/-
Diagrams of transformations.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.ConstantPart
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.CollagePoints.Members
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Membership.EquivalentAlgebras

/-!
# Diagrams of transformations

A transformation between diagrams has a diagram on the product with the edge.  The diagrams with the
same ends are those of transformations with the same source and target, and a transformation of
diagrams of families keeps the indices if its diagram lies over the same maps of pointed finite sets
as that of one which does.

## Main results

* `Supplements.exists_curry_eq_of_ends`: the diagrams with the ends of that of a transformation.
* `Supplements.curry_eval_of_curry`: the diagrams at the places of chains of modifications.
* `Supplements.keepsIndices_of_curry`: transformations that keep the indices.
-/

universe u v w w'

open CategoryTheory Simplicial SSet Published2.DuskinNerve
open MonoidalCategoryStruct (tensorObj whiskerRight)
open InfinityCat HigherCat HigherCat.Bridge
open ComparisonTheorems.TCPresentation ComparisonTheorems.TCPresentation.Diagrams

namespace Supplements

section Diagrams

variable {K : SSet.{u}} {B : Type v} [Bicategory.{w, w'} B] {X Y : Diagrams K B}

/-- The 1-cells of the diagram of a transformation. -/
theorem map_heq_of_curry {σ : X ⟶ Y} {H : Diagram (tensorObj K Δ[1]) B}
    (hH : curry H = arrowDiagram σ) (x : K _⦋0⦌) :
    H.obj (x, stdSimplex.obj₀Equiv.symm 0) = X.as.obj x ∧
      H.obj (x, stdSimplex.obj₀Equiv.symm 1) = Y.as.obj x ∧
        H.map (prodEdge (.id x) edge₁) ≍ σ.app x :=
  ⟨congrArg (fun W : Diagram Δ[1] (Diagrams K B) =>
      (W.obj (stdSimplex.obj₀Equiv.symm 0)).as.obj x) hH,
    congrArg (fun W : Diagram Δ[1] (Diagrams K B) =>
      (W.obj (stdSimplex.obj₀Equiv.symm 1)).as.obj x) hH,
    congr_arg_heq (fun W : Diagram Δ[1] (Diagrams K B) => (W.map edge₁).app x) hH⟩

/-- A diagram with the ends of that of a transformation is the diagram of one. -/
theorem exists_curry_eq_of_ends {σ' : X ⟶ Y} {H H' : Diagram (tensorObj K Δ[1]) B}
    (hH' : curry H' = arrowDiagram σ') (h₀ : H.comap ι₀ = H'.comap ι₀)
    (h₁ : H.comap ι₁ = H'.comap ι₁) :
    ∃ σ : X ⟶ Y, curry H = arrowDiagram σ ∧ ∀ {A : SSet.{u}} (g : A ⟶ K),
      H.comap (whiskerRight g Δ[1]) = H'.comap (whiskerRight g Δ[1]) →
        restrictMap g σ = restrictMap g σ' := by
  have e₀ : (curry H).obj (stdSimplex.obj₀Equiv.symm 0) = X :=
    congrArg Diagrams.mk ((comap_ι₀_eq H).symm.trans (h₀.trans ((comap_ι₀_eq H').trans
      (congrArg (fun W => (W.obj (stdSimplex.obj₀Equiv.symm 0)).as) hH'))))
  have e₁ : (curry H).obj (stdSimplex.obj₀Equiv.symm 1) = Y :=
    congrArg Diagrams.mk ((comap_ι₁_eq H).symm.trans (h₁.trans ((comap_ι₁_eq H').trans
      (congrArg (fun W => (W.obj (stdSimplex.obj₀Equiv.symm 1)).as) hH'))))
  obtain ⟨σ, hσ⟩ := exists_arrowDiagram_eq e₀ e₁
  refine ⟨σ, hσ, fun g hg => ?_⟩
  have key : arrowDiagram.{u} (restrictMap g σ) = arrowDiagram (restrictMap g σ') := by
    rw [← restrictDiagram_arrowDiagram, ← restrictDiagram_arrowDiagram, ← hσ, ← hH',
      ← curry_comap_whiskerRight, ← curry_comap_whiskerRight, hg]
  exact eq_of_heq (congr_arg_heq (fun Z : Diagram (Δ[1] : SSet.{u}) _ => Z.map edge₁) key)

/-- The diagram at a place of the diagram of a chain of modifications. -/
theorem curry_eval_of_curry {l : SimplexCategory} {F : Fin (l.len + 1) ⥤ (X ⟶ Y)}
    {H : Diagram (tensorObj K Δ[1]) (Chains B l)}
    (hH : curry H = arrowDiagram (Chains.ofChain F)) (i : Fin (l.len + 1)) :
    curry (Chains.eval i H) = arrowDiagram (F.obj i) :=
  (congrArg (Chains.evalDiagram i) hH).trans (Chains.evalDiagram_arrowDiagram (Chains.ofChain F) i)

end Diagrams

variable {k : Type w} [Field k]

/-- Equal 1-cells lie over the same map of pointed finite sets. -/
theorem mk₁_baseMap_eq_of_heq {x y x' y' : RexOp.{w} k} {f : x ⟶ y} {f' : x' ⟶ y'} (hx : x = x')
    (hy : y = y') (h : f ≍ f') : ComposableArrows.mk₁ (baseMap (RexOp.proj k) f) =
      ComposableArrows.mk₁ (baseMap (RexOp.proj k) f') := by
  subst hx hy h
  rfl

/-- A transformation keeps the indices if its diagram lies over the same maps of pointed finite sets
as that of one that keeps them. -/
theorem keepsIndices_of_curry {K : SSet.{w + 2}} {X X' : Diagrams K (RexOp.{w} k)} {σ σ' : X ⟶ X'}
    {H H' : Diagram (tensorObj K Δ[1]) (RexOp.{w} k)} (hH : curry H = arrowDiagram σ)
    (hH' : curry H' = arrowDiagram σ')
    (h : ∀ x, ComposableArrows.mk₁ (baseMap (RexOp.proj k) (H.map (prodEdge (.id x) edge₁))) =
      ComposableArrows.mk₁ (baseMap (RexOp.proj k) (H'.map (prodEdge (.id x) edge₁))))
    (hσ' : KeepsIndices σ') : KeepsIndices σ := by
  intro x i
  obtain ⟨h₁, h₂, h₃⟩ := map_heq_of_curry hH x
  obtain ⟨h₁', h₂', h₃'⟩ := map_heq_of_curry hH' x
  exact (map_val_eq_of_mk₁_eq ((mk₁_baseMap_eq_of_heq h₁ h₂ h₃).symm.trans
    ((h x).trans (mk₁_baseMap_eq_of_heq h₁' h₂' h₃'))) rfl).trans (hσ' x i)

end Supplements
