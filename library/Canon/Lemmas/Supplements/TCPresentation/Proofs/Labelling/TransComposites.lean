/-
Composites of transformations of diagrams of categories.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.CatDiagram

/-!
# Composites of transformations of diagrams of categories

Composition with transformations of diagrams of categories on the left and on the right is
functorial in these, and the two commute.

## Main definitions

* `Supplements.compIsoMk`: isomorphisms of composites.
* `Supplements.precompComp`, `Supplements.postcompComp`: composition with composites.
* `Supplements.precompPostcomp`: the two compositions commute.
* `Supplements.precompIso`, `Supplements.postcompIso`: composition with isomorphic
  transformations.
-/

universe a v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

noncomputable section

open CategoryTheory Simplicial SSet
open ComparisonTheorems.TCPresentation ComparisonTheorems.TCPresentation.CatTrans

namespace Supplements

variable {K : SSet.{a}} {A : CatDiagram.{a, v₁, u₁} K} {A' : CatDiagram.{a, v₂, u₂} K}
  {T : CatDiagram.{a, v₃, u₃} K} {T' : CatDiagram.{a, v₄, u₄} K}

/-- Isomorphisms of the composites of functors that are compatible with the isomorphisms of the
edges form an isomorphism of the composites of transformations. -/
def compIsoMk {σ : CatTrans A A'} {τ : CatTrans A' T'} {σ' : CatTrans A T} {τ' : CatTrans T T'}
    (m : ∀ x, σ.app x ⋙ τ.app x ≅ σ'.app x ⋙ τ'.app x)
    (h : ∀ {x y : K _⦋0⦌} (e : Edge x y) (c : A.obj x),
      (T'.map e).map ((m x).hom.app c) ≫ (τ'.naturality e).hom.app ((σ'.app x).obj c) ≫
          (τ'.app y).map ((σ'.naturality e).hom.app c) =
        ((τ.naturality e).hom.app ((σ.app x).obj c) ≫ (τ.app y).map ((σ.naturality e).hom.app c)) ≫
          (m y).hom.app ((A.map e).obj c)) : σ.comp τ ≅ σ'.comp τ' :=
  isoMk m fun e c => by
    rw [compNaturality_hom_app, compNaturality_hom_app]
    exact h e c

/-- Composition on the left with a composite. -/
def precompComp (σ : CatTrans A A') (τ : CatTrans A' T) :
    (precomp τ ⋙ precomp σ : CatTrans T T' ⥤ CatTrans A T') ≅ precomp (σ.comp τ) :=
  NatIso.ofComponents (fun υ => (compAssoc σ τ υ).symm) fun m => hom_ext fun x c => by
    simp [precomp, compAssoc, isoMk]

/-- Composition on the right with a composite. -/
def postcompComp (σ : CatTrans A' T) (τ : CatTrans T T') :
    (postcomp σ ⋙ postcomp τ : CatTrans A A' ⥤ CatTrans A T') ≅ postcomp (σ.comp τ) :=
  NatIso.ofComponents (fun υ => compAssoc υ σ τ) fun m => hom_ext fun x c => by
    simp [postcomp, compAssoc, isoMk]

/-- Composition on the left commutes with composition on the right. -/
def precompPostcomp (σ : CatTrans A A') (τ : CatTrans T T') :
    (precomp σ ⋙ postcomp τ : CatTrans A' T ⥤ CatTrans A T') ≅ postcomp τ ⋙ precomp σ :=
  NatIso.ofComponents (fun υ => compAssoc σ υ τ) fun m => hom_ext fun x c => by
    simp [precomp, postcomp, compAssoc, isoMk]

/-- Composition on the left with isomorphic transformations. -/
def precompIso {σ τ : CatTrans A A'} (e : σ ≅ τ) :
    (precomp σ : CatTrans A' T ⥤ CatTrans A T) ≅ precomp τ :=
  NatIso.ofComponents (fun υ => (postcomp υ).mapIso e) fun m => hom_ext fun x c => by
    simp [precomp, postcomp]

/-- Composition on the right with isomorphic transformations. -/
def postcompIso {σ τ : CatTrans A' T} (e : σ ≅ τ) :
    (postcomp σ : CatTrans A A' ⥤ CatTrans A T) ≅ postcomp τ :=
  NatIso.ofComponents (fun υ => (precomp υ).mapIso e) fun m => hom_ext fun x c => by
    simp [precomp, postcomp]

end Supplements
