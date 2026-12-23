/-
The part of the shape over which a transformation of diagrams is an identity.
-/
import Canon.Lemmas.Supplements.TCPresentation.Proofs.Transformations.DisjointParts

/-!
# The part of the shape over which a transformation is an identity

A transformation of diagrams is a diagram on the cylinder.  This can be chosen constant over all the
parts of the shape over which the transformation is an identity.

## Main definitions and results

* `PrTensor.AlgebraPoints.identityPart`: the largest part over which a transformation is an
  identity.
* `PrTensor.AlgebraPoints.exists_curry_eq_of_identity`: the diagram on the cylinder.
-/

universe v w w'

open CategoryTheory Simplicial SSet Bicategory Published2.DuskinNerve Opposite
open MonoidalCategoryStruct (tensorObj whiskerRight)
open CartesianMonoidalCategory (fst)
open ComparisonTheorems.TCPresentation ComparisonTheorems.TCPresentation.Diagrams Supplements

namespace PrTensor.AlgebraPoints

variable {B : Type v} [Bicategory.{w, w'} B] {K : SSet.{max v w w'}} {X Y : Diagrams K B}
  {σ : X ⟶ Y}

/-- A transformation that is an identity over a part of the shape is one over smaller parts. -/
theorem exists_restrictMap_comp_eq {A A' : SSet.{max v w w'}} {g : A ⟶ K}
    (h : ∃ h, restrictMap g σ = eqToHom h) (f : A' ⟶ A) :
    ∃ h, restrictMap (f ≫ g) σ = eqToHom h := by
  obtain ⟨h, hσ⟩ := h
  have key {X Y : Diagrams A B} (h : X = Y) :
      restrictMap f (eqToHom h) = eqToHom (congrArg (restrictObj f) h) := by
    subst h
    rfl
  exact ⟨congrArg (restrictObj f) h, (congrArg (restrictMap f) hσ).trans (key h)⟩

variable (σ) in
/-- The largest part of the shape over which a transformation is an identity. -/
def identityPart : K.Subcomplex where
  obj p := {s | ∃ h, restrictMap (yonedaEquiv.symm s) σ = eqToHom h}
  map f s hs := by
    have h := exists_restrictMap_comp_eq hs (stdSimplex.map f.unop)
    rwa [SSet.yonedaEquiv_symm_naturality_left] at h

/-- A transformation is an identity over the largest part over which it is one. -/
theorem exists_restrictMap_identityPart_eq :
    ∃ h, restrictMap (identityPart σ).ι σ = eqToHom h := by
  have h₀ : restrictObj (identityPart σ).ι X = restrictObj (identityPart σ).ι Y := by
    refine congrArg Diagrams.mk (Diagram.homEquiv.injective ?_)
    rw [homEquiv_comap, homEquiv_comap]
    ext p ⟨s, h, -⟩
    exact congrArg (fun W => W.as) h
  refine ⟨h₀, eq_of_heq (HEq.trans ?_ (eqToHom_heq_id _).symm)⟩
  refine trans_heq rfl h₀.symm (fun ⟨x, h, hx⟩ => ?_) fun {x y} e => ?_
  · have key {y : K _⦋0⦌} (hy : y = x) (h : σ.app y ≍ 𝟙 (X.as.obj y)) :
        σ.app x ≍ 𝟙 (X.as.obj x) := hy ▸ h
    exact key (SSet.yonedaEquiv_symm_app_id x) (app_heq_id hx (SSet.yonedaEquiv (𝟙 _)))
  · obtain ⟨⟨e, h, he⟩, rfl, rfl⟩ := e
    have key {x y : K _⦋0⦌} (E : Edge x y) (hE : E.edge = e)
        (h' : σ.naturality E ≍ Trans.naturality (𝟙 X) E) :
        σ.naturality (Edge.mk' e) ≍ Trans.naturality (𝟙 X) (Edge.mk' e) := by
      subst hE
      obtain ⟨e, rfl, rfl⟩ := E
      exact h'
    exact key ((Edge.mk' (SSet.yonedaEquiv (𝟙 _))).map (SSet.yonedaEquiv.symm e))
      (SSet.yonedaEquiv_symm_app_id e) (naturality_heq_id he _)

/-- A transformation is a diagram on the cylinder that is constant over all the parts over which the
transformation is an identity. -/
theorem exists_curry_eq_of_identity (σ : X ⟶ Y) :
    ∃ Z : Diagram (tensorObj K Δ[1]) B, curry Z = arrowDiagram σ ∧
      ∀ {A : SSet.{max v w w'}} (g : A ⟶ K), (∃ h, restrictMap g σ = eqToHom h) →
        Z.comap (whiskerRight g Δ[1]) = (X.as.comap g).comap (fst A Δ[1]) := by
  obtain ⟨h, hσ⟩ := exists_restrictMap_identityPart_eq (σ := σ)
  obtain ⟨Z, hZ, hZ'⟩ := exists_curry_eq_arrowDiagram (identityPart σ).ι h hσ
  refine ⟨Z, hZ, fun {A} g hg => ?_⟩
  have hr : Subcomplex.range g ≤ identityPart σ := by
    rintro p _ ⟨a, rfl⟩
    have := exists_restrictMap_comp_eq hg (yonedaEquiv.symm a)
    rwa [yonedaEquiv_symm_comp] at this
  rw [← Subcomplex.lift_ι g hr]
  exact congrArg (Diagram.comap (whiskerRight (Subcomplex.lift g hr) Δ[1])) hZ'

end PrTensor.AlgebraPoints
