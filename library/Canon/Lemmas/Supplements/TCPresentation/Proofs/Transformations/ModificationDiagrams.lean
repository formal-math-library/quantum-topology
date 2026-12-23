/-
Diagrams of modifications.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.ConstantPart

/-!
# Diagrams of modifications

A modification between transformations is a chain of length one, and it has a diagram on the product
with the edge.  It is determined by this diagram, and the diagrams with the same ends are those of
modifications with the same source and target.

## Main results

* `Supplements.eq_of_arrowDiagram_ofChain`: chains of modifications with equal diagrams.
* `Supplements.exists_curry_eq_mk₁`: the diagrams with the ends of that of a modification.
-/

universe u v w w'

open CategoryTheory Simplicial SSet Bicategory Published2.DuskinNerve Opposite
open MonoidalCategoryStruct (tensorObj whiskerRight)

namespace Supplements

open ComparisonTheorems.TCPresentation ComparisonTheorems.TCPresentation.Chains
open Diagrams (restrictFunctor)

variable {K : SSet.{u}} {B : Type v} [Bicategory.{w, w'} B]

/-- A 1-cell is determined by its diagram. -/
theorem arrowDiagram_injective {x y : B} :
    Function.Injective (arrowDiagram.{u} : (x ⟶ y) → Diagram (Δ[1] : SSet.{u}) B) := fun _ _ h =>
  eq_of_heq (congr_arg_heq (fun Z : Diagram (Δ[1] : SSet.{u}) B => Z.map edge₁) h)

section

variable {l : SimplexCategory} {X Y : Diagrams K B} {F F' : Fin (l.len + 1) ⥤ (X ⟶ Y)}

/-- A chain of modifications is determined by its diagram. -/
theorem eq_of_arrowDiagram_ofChain (h : arrowDiagram.{u} (ofChain F) = arrowDiagram (ofChain F')) :
    F = F' :=
  congrArg toChain (arrowDiagram_injective h)

variable {H H' : Diagram (tensorObj K Δ[1]) (Chains B l)} (hH : curry H = arrowDiagram (ofChain F))
  (hH' : curry H' = arrowDiagram (ofChain F'))

include hH hH'

/-- Chains of modifications whose diagrams have the same diagram at a place have the same
transformation there. -/
theorem obj_eq_of_eval {i : Fin (l.len + 1)} (h : eval i H = eval i H') : F.obj i = F'.obj i :=
  arrowDiagram_injective ((evalDiagram_arrowDiagram (ofChain F) i).symm.trans
    ((congrArg (evalDiagram i) hH.symm).trans ((congrArg curry h).trans
      ((congrArg (evalDiagram i) hH').trans (evalDiagram_arrowDiagram (ofChain F') i)))))

/-- Chains of modifications whose diagrams agree over a part of the shape agree there. -/
theorem comp_restrictFunctor_eq {A : SSet.{u}} {g : A ⟶ K}
    (h : H.comap (whiskerRight g Δ[1]) = H'.comap (whiskerRight g Δ[1])) :
    F ⋙ restrictFunctor g X Y = F' ⋙ restrictFunctor g X Y :=
  eq_of_arrowDiagram_ofChain ((restrictDiagram_arrowDiagram g (ofChain F)).symm.trans
    ((congrArg (restrictDiagram g) hH.symm).trans ((curry_comap_whiskerRight g H).symm.trans
      ((congrArg curry h).trans ((curry_comap_whiskerRight g H').trans
        ((congrArg (restrictDiagram g) hH').trans
          (restrictDiagram_arrowDiagram g (ofChain F'))))))))

end

/-- The images of two arrows are equal if those of their chains are. -/
theorem map_eq_of_mk₁_comp_eq {C D : Type*} [Category C] [Category D] {r : C ⥤ D} {x y : C}
    {f g : x ⟶ y} (h : ComposableArrows.mk₁ f ⋙ r = ComposableArrows.mk₁ g ⋙ r) :
    r.map f = r.map g :=
  eq_of_heq (congr_arg_heq (fun F : ComposableArrows D 1 => F.map' 0 1) h)

/-- A diagram of chains of length one with the ends of that of a modification is one. -/
theorem exists_curry_eq_mk₁ {X Y : Diagrams K B} {σ τ : X ⟶ Y} {u : σ ⟶ τ}
    {H H' : Diagram (tensorObj K Δ[1]) (Chains B ⦋1⦌)}
    (hH' : curry H' = arrowDiagram (ofChain (ComposableArrows.mk₁ u)))
    (h : ∀ i, eval i H = eval i H') (h₀ : H.comap ι₀ = H'.comap ι₀)
    (h₁ : H.comap ι₁ = H'.comap ι₁) :
    ∃ γ : σ ⟶ τ, curry H = arrowDiagram (ofChain (ComposableArrows.mk₁ γ)) ∧
      ∀ {A : SSet.{u}} (g : A ⟶ K),
        H.comap (whiskerRight g Δ[1]) = H'.comap (whiskerRight g Δ[1]) →
          (restrictFunctor g X Y).map γ = (restrictFunctor g X Y).map u := by
  obtain ⟨F, hF⟩ := exists_curry_eq_ofChain (h₀.trans (comap_ι₀_of_curry hH'))
    (h₁.trans (comap_ι₁_of_curry hH'))
  obtain ⟨σ', τ', γ, rfl⟩ := ComposableArrows.mk₁_surjective F
  obtain rfl : σ' = σ := obj_eq_of_eval hF hH' (h 0)
  obtain rfl : τ' = τ := obj_eq_of_eval hF hH' (h 1)
  exact ⟨γ, hF, fun g hg => map_eq_of_mk₁_comp_eq (comp_restrictFunctor_eq hF hH' hg)⟩

end Supplements
