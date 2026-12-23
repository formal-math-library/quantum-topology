import Canon.Lemmas.MainEquivalence.Covectors.Descent
import Canon.Lemmas.MainEquivalence.Covectors.InverseImage
import Canon.Lemmas.MainEquivalence.Covectors.ModuleRules
import Canon.Lemmas.MainEquivalence.Covectors.Proofs.Crystals

/-!
# Covectors of crystals do not depend on the chart

The modules over the operators of a crystal on smooth charts are inverse images of each other, with
the action of an algebra on the crystal. So a covector of the prestack belongs to the characteristic
variety on one chart if and only if it does on every chart, and covectors on a chart come from the
prestack.

## Main results

* `SatakeTheory.CoarseFunctor.Joint.isCharacteristic_iff`: independence of the chart.
* `SatakeTheory.CoarseFunctor.Joint.exists_covector_of_isCharacteristic`: covectors on a chart.
* `SatakeTheory.CoarseFunctor.Joint.IsCharacteristic.of_map`: covectors over larger fields.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack TensorProduct
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open DerivedGeometry.SmoothCrystals (inverseImage isCharacteristic_action_inverseImage_iff)

namespace SatakeTheory.CoarseFunctor.Joint

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : ClassicalPrestack k} {A : Type u} [CommRing A] [Algebra k A] [IsNoetherianRing A]
  {F : StableHomotopy (isStableCategory_qcoh X.deRham)} (α : A →ₐ[k] End F)
  {x : X.obj} [IsDomain (X.p.obj x)] (χ : A →ₐ[k] X.p.obj x)

/-- Membership in the characteristic variety of a crystal on charts is local for smooth maps. -/
theorem isSmoothLocal_chartAction (i : ℤ) : IsSmoothLocal (x := x) fun w _ c g η =>
    ∃ _ : Algebra.Smooth k (X.p.obj w), c.IsCharacteristic (chartAction α w i)
      (Algebra.TensorProduct.productMap χ (X.p.map g).hom).toRingHom η := by
  intro w v n m c d j g ζ hw hj
  have hv : Algebra.Smooth k (X.p.obj v) := smooth_of_smooth_map hj
  let := (X.p.map j).hom.toRingHom.toAlgebra
  have : IsScalarTower k (X.p.obj w) (X.p.obj v) :=
    IsScalarTower.of_algebraMap_eq fun c => ((X.p.map j).hom.commutes c).symm
  have : Algebra.Smooth (X.p.obj w) (X.p.obj v) := hj
  have : IsNoetherianRing (A ⊗[k] X.p.obj v) := Algebra.FiniteType.isNoetherianRing A _
  obtain ⟨e⟩ := nonempty_chartModule_iso j hj
  let q := (Algebra.TensorProduct.productMap χ (X.p.map g).hom).toRingHom
  have h1 := CoordinateSystem.isCharacteristic_iff_of_iso (e.app (F⟦i⟧)) (c := d) (q := q) (η := ζ)
    (β := ((inverseImage k (X.p.obj w) (X.p.obj v)).mapEndAlgHom _).comp (chartAction α w i))
    (β' := chartAction α v i) fun a => e.hom.naturality ((shiftFunctor _ i).map (α a))
  have h2 : (Algebra.TensorProduct.productMap χ (X.p.map g).hom).comp (Algebra.TensorProduct.map
      (AlgHom.id k A) (IsScalarTower.toAlgHom k (X.p.obj w) (X.p.obj v))) =
        Algebra.TensorProduct.productMap χ (X.p.map (j ≫ g)).hom :=
    Algebra.TensorProduct.ext' fun a r => by
      rw [Functor.map_comp]
      rfl
  have h3 : q.comp (Algebra.TensorProduct.map (AlgHom.id k A)
      (IsScalarTower.toAlgHom k (X.p.obj w) (X.p.obj v))).toRingHom =
        (Algebra.TensorProduct.productMap χ (X.p.map (j ≫ g)).hom).toRingHom :=
    congrArg AlgHom.toRingHom h2
  have h4 (s : X.p.obj v) : q (1 ⊗ₜ s) = (X.p.map g).hom s := by
    change χ 1 * (X.p.map g).hom s = _
    rw [map_one, one_mul]
  rw [isCharacteristic_action_inverseImage_iff c d (chartAction α w i) _ (fun _ => rfl) q ζ,
    h3] at h1
  simp only [h4] at h1
  exact ⟨fun ⟨_, h⟩ => (h1.2 h).imp fun η h => ⟨h.1, hw, h.2⟩,
    fun ⟨η, h, _, h5⟩ => ⟨hv, h1.1 ⟨η, h, h5⟩⟩⟩

variable (hX : ∀ ⦃a b : X.obj⦄, Algebra.Smooth k (X.p.obj a) → Algebra.Smooth k (X.p.obj b) →
    X.HasInfinitesimalLifting a → X.HasInfinitesimalLifting b → HaveSmoothCoproduct a b)
  (hx : IsField (X.p.obj x)) {w : X.obj} [Algebra.Smooth k (X.p.obj w)]
  (hw : X.HasInfinitesimalLifting w) {n : ℕ} (c : CoordinateSystem k (X.p.obj w) (Fin n))
  (g : w ⟶ x)

include hX hx hw

/-- **Independence of the chart**: a covector belongs to a crystal if and only if it belongs to its
characteristic variety on a given smooth chart. -/
theorem isCharacteristic_iff (ξ : Covector x) :
    IsCharacteristic α χ ξ ↔ ∃ i : ℤ, c.IsCharacteristic (chartAction α w i)
      (Algebra.TensorProduct.productMap χ (X.p.map g).hom).toRingHom (ξ.coordinates c g) := by
  refine ⟨fun ⟨v, _, m, d, j, i, hv, h⟩ => ⟨i, ?_⟩,
    fun ⟨i, h⟩ => ⟨w, inferInstance, n, c, g, i, hw, h⟩⟩
  obtain ⟨_, h1⟩ := ((isSmoothLocal_chartAction α χ i).coordinates_iff d c ξ hx
    (hX inferInstance inferInstance hv hw) j g).1 ⟨_, h⟩
  exact h1

/-- **Covectors on a chart descend**: a covector in the characteristic variety of a crystal on a
smooth chart comes from one of the prestack. -/
theorem exists_covector_of_isCharacteristic
    (hc : ∀ b : X.obj, ∃ (v : X.obj) (m : w ⟶ v) (n : b ⟶ v),
      ∀ ⦃y : X.obj⦄ (f : w ⟶ y) (g : b ⟶ y), ∃! t : v ⟶ y, m ≫ t = f ∧ n ≫ t = g)
    {i : ℤ} {η : Fin n → X.p.obj x} (hη : c.IsCharacteristic (chartAction α w i)
      (Algebra.TensorProduct.productMap χ (X.p.map g).hom).toRingHom η) :
    ∃ ξ : Covector x, ξ.coordinates c g = η ∧ IsCharacteristic α χ ξ := by
  obtain ⟨ξ, rfl⟩ := (isSmoothLocal_chartAction α χ i).exists_covector c hx hw hc
    (hX inferInstance inferInstance hw hw) ⟨inferInstance, hη⟩
  exact ⟨ξ, rfl, w, inferInstance, n, c, g, i, hw, hη⟩

include c g in
omit hx in
/-- **Extensions of points**: a covector at a point of a smooth chart belongs to a crystal if its
image under an injective map to a point with values in a field does. -/
theorem IsCharacteristic.of_map {y : X.obj} [IsDomain (X.p.obj y)] (hy : IsField (X.p.obj y))
    {j : x ⟶ y} (hj : Function.Injective (X.p.map j).hom) {ξ : Covector x} {ξ' : Covector y}
    (hξ : ξ.IsMap j ξ') (h : IsCharacteristic α ((X.p.map j).hom.comp χ) ξ') :
    IsCharacteristic α χ ξ := by
  obtain ⟨i, h1⟩ := (isCharacteristic_iff α _ hX hy hw c (g ≫ j) ξ').1 h
  have h2 : Algebra.TensorProduct.productMap ((X.p.map j).hom.comp χ) (X.p.map (g ≫ j)).hom =
      (X.p.map j).hom.comp (Algebra.TensorProduct.productMap χ (X.p.map g).hom) :=
    Algebra.TensorProduct.ext' fun a r => by simp [Functor.map_comp]
  rw [h2, funext (hξ.coordinates c g)] at h1
  exact ⟨w, inferInstance, n, c, g, i, hw,
    (CoordinateSystem.isCharacteristic_comp_iff (φ := (X.p.map j).hom.toRingHom) hj).1 h1⟩

end SatakeTheory.CoarseFunctor.Joint

end
