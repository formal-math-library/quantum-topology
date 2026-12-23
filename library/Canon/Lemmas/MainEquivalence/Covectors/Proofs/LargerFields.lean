import Canon.Lemmas.MainEquivalence.Covectors.Proofs.ChartIndependence

/-!
# Covectors of crystals over larger fields

An algebra acts on a crystal. A covector at a point with values in a field belongs to the crystal
over some larger field, to which the algebra maps, if and only if on a smooth chart it is the image
of a point of the characteristic variety.

## Main results

* `SatakeTheory.CoarseFunctor.Joint.exists_isCharacteristic_iff`
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack TensorProduct
open DerivedGeometry.Prestack (isStableCategory_qcoh)

namespace SatakeTheory.CoarseFunctor.Joint

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : ClassicalPrestack k} {A : Type u} [CommRing A] [Algebra k A] [IsNoetherianRing A]
  {F : StableHomotopy (isStableCategory_qcoh X.deRham)} (α : A →ₐ[k] End F)
  (hX : ∀ ⦃a b : X.obj⦄, Algebra.Smooth k (X.p.obj a) → Algebra.Smooth k (X.p.obj b) →
    X.HasInfinitesimalLifting a → X.HasInfinitesimalLifting b → HaveSmoothCoproduct a b)
  {x w : X.obj} [Algebra.Smooth k (X.p.obj w)] (hw : X.HasInfinitesimalLifting w)
  (hc : ∀ b : X.obj, ∃ (v : X.obj) (m : w ⟶ v) (n : b ⟶ v),
    ∀ ⦃y : X.obj⦄ (f : w ⟶ y) (g : b ⟶ y), ∃! t : v ⟶ y, m ≫ t = f ∧ n ≫ t = g) {n : ℕ}
  (c : CoordinateSystem k (X.p.obj w) (Fin n)) (g : w ⟶ x) (ξ : Covector x)

include hX hw hc in
/-- **Covectors over larger fields on a chart.** -/
theorem exists_isCharacteristic_iff :
    (∃ (y : X.obj) (u : x ⟶ y) (ξ' : Covector y) (_ : IsDomain (X.p.obj y))
      (χ : A →ₐ[k] X.p.obj y), IsField (X.p.obj y) ∧ ξ.IsMap u ξ' ∧ IsCharacteristic α χ ξ') ↔
    ∃ (K : Type u) (_ : Field K) (_ : Algebra k K) (f : X.p.obj x →ₐ[k] K) (χ : A →ₐ[k] K) (i : ℤ),
      c.IsCharacteristic (chartAction α w i) (Algebra.TensorProduct.productMap χ
        (f.comp (X.p.map g).hom)).toRingHom fun l => f (ξ.coordinates c g l) := by
  constructor
  · rintro ⟨y, u, ξ', _, χ, hy, hu, h⟩
    obtain ⟨i, hi⟩ := (isCharacteristic_iff α χ hX hy hw c (g ≫ u) ξ').1 h
    refine ⟨X.p.obj y, hy.toField, inferInstance, (X.p.map u).hom, χ, i, ?_⟩
    rw [funext (hu.coordinates c g), Functor.map_comp] at hi
    exact hi
  · rintro ⟨K, _, _, f, χ, i, h⟩
    obtain ⟨y, u, e, hu⟩ := X.exists_lift_iso x (CommAlgCat.ofHom f)
    let e' : K ≃ₐ[k] X.p.obj y := CommAlgCat.algEquivOfIso e
    have hy : IsField (X.p.obj y) := e'.symm.toMulEquiv.isField (Field.toIsField K)
    have : IsDomain (X.p.obj y) := hy.isDomain
    obtain ⟨ξ', hξ, -⟩ := Covector.existsUnique_isMap hw hc (hX inferInstance inferInstance hw hw)
      ξ g u
    refine ⟨y, u, ξ', this, e'.toAlgHom.comp χ, hy, hξ, w, inferInstance, n, c, g ≫ u, i, hw, ?_⟩
    have h1 (a) : (X.p.map u).hom a = e' (f a) := by rw [hu]; rfl
    have h2 : Algebra.TensorProduct.productMap (e'.toAlgHom.comp χ) (X.p.map (g ≫ u)).hom =
        e'.toAlgHom.comp (Algebra.TensorProduct.productMap χ (f.comp (X.p.map g).hom)) :=
      Algebra.TensorProduct.ext' fun a r => by
        simp [Functor.map_comp, h1]
    rw [h2, funext (hξ.coordinates c g)]
    simp only [h1]
    exact h.comp_ringHom e'.toRingEquiv.toRingHom

end SatakeTheory.CoarseFunctor.Joint

end
