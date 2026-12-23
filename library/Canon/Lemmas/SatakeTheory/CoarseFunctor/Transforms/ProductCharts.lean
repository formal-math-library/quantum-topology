import Canon.Lemmas.LanglandsSatake.ExteriorProduct.ProductCoordinates
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.ProductLifting

/-!
# Smooth charts of products of prestacks

Charts of two prestacks in groupoids that are smooth, have coordinates and lift along thickenings
have a product, which is such a chart of the product and is smooth over both factors.

## Main results

* `SatakeTheory.Transforms.IsProduct.exists_chart`
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack TensorProduct

namespace SatakeTheory.Transforms

/-- Smoothness and coordinates of a tensor product of algebras. -/
theorem exists_coordinates_of_bijective {k B₁ B₂ A : Type u} [CommRing k] [CommRing B₁]
    [Algebra k B₁] [CommRing B₂] [Algebra k B₂] [CommRing A] [Algebra k A] [Algebra.Smooth k B₁]
    [Algebra.Smooth k B₂] {φ₁ : B₁ →ₐ[k] A} {φ₂ : B₂ →ₐ[k] A}
    (h : Function.Bijective (Algebra.TensorProduct.productMap φ₁ φ₂)) {m n : ℕ}
    (c₁ : CoordinateSystem k B₁ (Fin m)) (c₂ : CoordinateSystem k B₂ (Fin n)) :
    φ₁.toRingHom.Smooth ∧ φ₂.toRingHom.Smooth ∧ Algebra.Smooth k A ∧
      Nonempty (CoordinateSystem k A (Fin (m + n))) := by
  let _ := φ₁.toRingHom.toAlgebra
  let _ := φ₂.toRingHom.toAlgebra
  have : IsScalarTower k B₁ A := IsScalarTower.of_algebraMap_eq fun c => (φ₁.commutes c).symm
  have : IsScalarTower k B₂ A := IsScalarTower.of_algebraMap_eq fun c => (φ₂.commutes c).symm
  let e : B₁ ⊗[k] B₂ ≃ₐ[B₁] A := AlgEquiv.ofBijective
    { (Algebra.TensorProduct.productMap φ₁ φ₂).toRingHom with
      commutes' := fun b => Algebra.TensorProduct.productMap_left_apply φ₁ φ₂ b } h
  have : Algebra.IsPushout k B₁ B₂ A :=
    ⟨.of_equiv e.toLinearEquiv fun b => Algebra.TensorProduct.productMap_right_apply φ₁ φ₂ b⟩
  have h₁ : Algebra.Smooth B₁ A := .of_equiv (Algebra.IsPushout.equiv k B₁ B₂ A)
  have := Algebra.IsPushout.symm this
  have h₂ : Algebra.Smooth B₂ A := .of_equiv (Algebra.IsPushout.equiv k B₂ B₁ A)
  exact ⟨h₁, h₂, .comp k B₁ A, ⟨(LanglandsSatake.exists_productCoordinates c₁ c₂).choose⟩⟩

namespace IsProduct

variable {k : Type u} [CommRing k] {E X Y : ClassicalPrestack k}
  {s : E.toBasedCategory ⥤ᵇ X.toBasedCategory} {t : E.toBasedCategory ⥤ᵇ Y.toBasedCategory}
  (h : IsProduct s t) {x : X.obj} {y : Y.obj} (hx : X.HasInfinitesimalLifting x)
  (hy : Y.HasInfinitesimalLifting y)

include h hx hy

/-- Products of points that lift along thickenings do so. -/
theorem hasInfinitesimalLifting {e : E.obj} {m : x ⟶ s.obj e} {n : y ⟶ t.obj e}
    (he : Function.Bijective
      (Algebra.TensorProduct.productMap (imageMap t n).hom (imageMap s m).hom)) :
    E.HasInfinitesimalLifting e := by
  intro t' t₀ p hp hp' f
  obtain ⟨b, hb⟩ := hy (t.map p) ((isThickening_map_iff t p).2 ⟨hp, hp'⟩).1
    ((isThickening_map_iff t p).2 ⟨hp, hp'⟩).2 (n ≫ t.map f)
  obtain ⟨g, hg, -⟩ := h.hasLiftingOver he hx p ⟨hp, hp'⟩ f b hb
  exact ⟨g, hg⟩

/-- **Charts of products** through a point, smooth over both factors. -/
theorem exists_chart [Algebra.Smooth k (X.p.obj x)] [Algebra.Smooth k (Y.p.obj y)] {m n : ℕ}
    (c : CoordinateSystem k (X.p.obj x) (Fin m)) (d : CoordinateSystem k (Y.p.obj y) (Fin n))
    {e : E.obj} (f : x ⟶ s.obj e) (g : y ⟶ t.obj e) :
    ∃ (w : E.obj) (a : x ⟶ s.obj w) (b : y ⟶ t.obj w) (φ : w ⟶ e), a ≫ s.map φ = f ∧
      b ≫ t.map φ = g ∧ (imageMap s a).hom.toRingHom.Smooth ∧
        (imageMap t b).hom.toRingHom.Smooth ∧ E.HasInfinitesimalLifting w ∧
          Algebra.Smooth k (E.p.obj w) ∧
            Nonempty (CoordinateSystem k (E.p.obj w) (Fin (n + m))) := by
  obtain ⟨w, a, b, hw⟩ := h.exists_tensorPoint x y
  obtain ⟨φ, ⟨hf, hg⟩, -⟩ := h.existsUnique_of_tensorPoint hw f g
  obtain ⟨hb, ha, hs, hc⟩ := exists_coordinates_of_bijective hw d c
  exact ⟨w, a, b, φ, hf, hg, ha, hb, h.hasInfinitesimalLifting hx hy hw, hs, hc⟩

end IsProduct

end SatakeTheory.Transforms

end
