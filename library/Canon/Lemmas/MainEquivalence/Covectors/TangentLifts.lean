import Canon.Lemmas.MainEquivalence.Covectors.Basic

/-!
# Tangent vectors along a factor of a product

## Main results

* `SatakeTheory.MainEquivalence.exists_tangentVector_along`: tangent vectors of a factor of a product
  lift to schemes that are smooth over the product, and vanish on the other factor.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack
open scoped TensorProduct

namespace SatakeTheory.MainEquivalence

/-- **Tangent vectors of a factor of a product** are tangent vectors of schemes smooth over it. -/
theorem exists_tangentVector_along {k : Type u} [CommRing k] {W : ClassicalPrestack k}
    {w x : W.obj} (u : w ⟶ x) {B R : CommAlgCat.{u} k} {r : B ⟶ W.p.obj w} {s : R ⟶ W.p.obj w}
    (h : (Algebra.TensorProduct.productMap r.hom s.hom).toRingHom.FormallySmooth)
    {z : R ⟶ W.p.obj x} (hz : s ≫ W.p.map u = z) (D : tangentVectors z.hom) :
    ∃ E : tangentVectors (W.p.map u).hom,
      (∀ b, E.1 (r.hom b) = 0) ∧ ∀ a, E.1 (s.hom a) = D.1 a := by
  subst hz
  let q := (W.p.map u).hom
  let D₀ : B ⊗[k] R →ₗ[k] W.p.obj x :=
    LinearMap.mul' k _ ∘ₗ TensorProduct.map (q.comp r.hom).toLinearMap D.1
  have hD₀ (b : B) (a : R) : D₀ (b ⊗ₜ a) = q (r.hom b) * D.1 a := rfl
  have hD (a a' : R) : D.1 (a * a') = q (s.hom a) * D.1 a' + q (s.hom a') * D.1 a := D.2 a a'
  obtain ⟨E, hE, hED⟩ := exists_tangentVector_comp_eq h q (D := D₀) fun a a' => by
    induction a with
    | zero => simp
    | add a b ha hb => simp only [add_mul, map_add, ha, hb]; ring
    | tmul b a =>
      induction a' with
      | zero => simp
      | add a' b' ha hb => simp only [mul_add, map_add, ha, hb]; ring
      | tmul b' a' =>
        simp only [Algebra.TensorProduct.tmul_mul_tmul, hD₀, hD, AlgHom.comp_apply,
          Algebra.TensorProduct.productMap_apply_tmul, map_mul]
        ring
  have hE' (b : B) (a : R) : E (r.hom b * s.hom a) = q (r.hom b) * D.1 a :=
    (congrArg E (Algebra.TensorProduct.productMap_apply_tmul _ _ b a)).symm.trans
      (LinearMap.congr_fun hED (b ⊗ₜ a))
  have h1 : D.1 1 = 0 := by simpa using hD 1 1
  refine ⟨⟨E, hE⟩, fun b => ?_, fun a => ?_⟩
  · simpa [h1] using hE' b 1
  · simpa using hE' 1 a

end SatakeTheory.MainEquivalence

end
