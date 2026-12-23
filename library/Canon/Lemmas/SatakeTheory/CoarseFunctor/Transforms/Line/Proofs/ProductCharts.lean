import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.ProductCharts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.PointImages
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.SchemeCharts

/-!
# Charts of products with a scheme

A point of a prestack that lifts along thickenings and an open affine part of a scheme give a point
of the product that does so.

## Main results

* `SatakeTheory.Transforms.IsProduct.hasInfinitesimalLifting_openPart`
-/

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack Opposite
open AlgebraicGeometry (Spec IsOpenImmersion algSpec)

namespace SatakeTheory.Transforms

variable {k : Type u} [Field k] {E X : ClassicalPrestack k} {Q : Over (Spec (.of k))}
  {s : E.toBasedCategory ⥤ᵇ X.toBasedCategory}
  {t : E.toBasedCategory ⥤ᵇ (schemePoints Q).toBasedCategory}

/-- **Products of a point with an open part of a scheme** lift along thickenings if the point
does. -/
theorem IsProduct.hasInfinitesimalLifting_openPart (hE : IsProduct s t) {w : X.obj}
    (hw : X.HasInfinitesimalLifting w) {U B : CommAlgCat.{u} k}
    (j : (algSpec (.of k)).obj (op U) ⟶ Q) [IsOpenImmersion j.left] {φ : X.p.obj w ⟶ B} {ψ : U ⟶ B}
    (h : Function.Bijective (Algebra.TensorProduct.productMap ψ.hom φ.hom))
    {F : (affinePoints B).toBasedCategory ⥤ᵇ E.toBasedCategory}
    (hs : F.comp s = (affineMap φ).comp (pointPrestack w))
    (ht : F.comp t = (affineMap ψ).comp (schemeMap j)) :
    E.HasInfinitesimalLifting (F.obj (universalPoint B)) := by
  obtain ⟨m, hm⟩ := exists_hom_pointPrestack w ((affineMap φ).obj (universalPoint B))
  have h1 : (pointPrestack w).obj ((affineMap φ).obj (universalPoint B)) =
      s.obj (F.obj (universalPoint B)) :=
    congrArg (fun G => G.obj (universalPoint B)) hs.symm
  have h2 : (schemeMap j).obj ((affineMap ψ).obj (universalPoint B)) =
      t.obj (F.obj (universalPoint B)) :=
    congrArg (fun G => G.obj (universalPoint B)) ht.symm
  let y : (schemePoints Q).obj := ⟨U, j⟩
  let n : y ⟶ (schemeMap j).obj ((affineMap ψ).obj (universalPoint B)) :=
    CategoryOfElements.homMk _ _ ψ (congrArg (· ≫ j) (Category.id_comp _).symm)
  refine hE.hasInfinitesimalLifting hw (hasInfinitesimalLifting_of_isOpenImmersion j)
    (m := m ≫ eqToHom h1) (n := n ≫ eqToHom h2) ?_
  let i : B ≅ E.p.obj (F.obj (universalPoint B)) := eqToIso (F.w_obj (universalPoint B)).symm
  have h3 : imageMap t (n ≫ eqToHom h2) = ψ ≫ i.hom := by
    rw [imageMap, Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans]
    rfl
  have h4 : imageMap s (m ≫ eqToHom h1) = φ ≫ i.hom := by
    have h5 := hm.trans (universalHom_affineMap φ)
    rw [imageMap, Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans]
    exact ((Category.assoc _ _ _).trans (congrArg (X.p.map m ≫ ·)
      (eqToHom_trans _ (F.w_obj (universalPoint B)).symm))).symm.trans (congrArg (· ≫ i.hom) h5)
  have h5 : Algebra.TensorProduct.productMap (ψ ≫ i.hom).hom (φ ≫ i.hom).hom =
      i.hom.hom.comp (Algebra.TensorProduct.productMap ψ.hom φ.hom) :=
    Algebra.TensorProduct.ext (by ext; simp) (by ext; simp)
  rw [h3, h4]
  exact h5 ▸ (CommAlgCat.algEquivOfIso i).bijective.comp h

end SatakeTheory.Transforms
