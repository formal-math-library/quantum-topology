import Canon.Lemmas.MainEquivalence.Covectors.BaseChange

/-!
# Covectors with coordinates in a subring

A covector at a point with values in a larger ring whose coordinates on a smooth chart lie in a
subring comes from a covector over the subring.

## Main results

* `DerivedGeometry.ClassicalPrestack.Covector.exists_isMap_of_coordinates`
-/

noncomputable section

universe u

open CategoryTheory

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] {X : ClassicalPrestack k} {w x y : X.obj} {n : ℕ}
  (c : CoordinateSystem k (X.p.obj w) (Fin n)) {g : w ⟶ x} {u : x ⟶ y}

/-- The value of a covector with coordinates in a subring. -/
theorem Covector.toFun_tangentPush {ξ : Covector y} {η : Fin n → X.p.obj x}
    (h : ∀ l, ξ.coordinates c (g ≫ u) l = (X.p.map u).hom (η l))
    (D : tangentVectors (X.p.map g).hom) : ξ.toFun (g ≫ u) (tangentPush u rfl D) =
      (X.p.map u).hom (∑ l, D.1 (c.coord l) * η l) := by
  conv_lhs => rw [c.eq_sum_tangentVector (X.p.map (g ≫ u)).hom (tangentPush u rfl D)]
  simp only [map_sum, map_mul, map_smul, smul_eq_mul, tangentPush_apply, ← h]
  rfl

/-- **Covectors with coordinates in a subring** come from it. -/
theorem Covector.exists_isMap_of_coordinates (hw : X.HasInfinitesimalLifting w)
    (hc : ∀ b : X.obj, ∃ (v : X.obj) (m : w ⟶ v) (n : b ⟶ v),
      ∀ ⦃y : X.obj⦄ (f : w ⟶ y) (g : b ⟶ y), ∃! t : v ⟶ y, m ≫ t = f ∧ n ≫ t = g)
    (hu : Function.Injective (X.p.map u).hom) (ξ' : Covector y) {η : Fin n → X.p.obj x}
    (h : ∀ l, ξ'.coordinates c (g ≫ u) l = (X.p.map u).hom (η l)) :
    ∃ ξ : Covector x, ξ.IsMap u ξ' := by
  let φ : tangentVectors (X.p.map g).hom →ₗ[X.p.obj x] X.p.obj x :=
    { toFun := fun D => ∑ l, D.1 (c.coord l) * η l
      map_add' := fun D E => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun a D => by simp [Finset.mul_sum, mul_assoc] }
  have h1 {t : X.obj} (p : t ⟶ x) (f : w ⟶ t) (hf : f ≫ p = g)
      (E : tangentVectors (X.p.map p).hom) : (X.p.map u).hom (φ (tangentMap f p hf E)) =
        ξ'.toFun (p ≫ u) (tangentPush u rfl E) := by
    refine (Covector.toFun_tangentPush c h _).symm.trans ?_
    exact ξ'.toFun_tangentMap f (p ≫ u) (by rw [← Category.assoc, hf]) (tangentPush u rfl E)
  obtain ⟨ξ, hξ⟩ := exists_covector_of_functional hw hc (φ := φ) fun t p f f' hf hf' E =>
    hu ((h1 p f hf E).trans (h1 p f' hf' E).symm)
  refine ⟨ξ, fun w' g' E => ?_⟩
  obtain ⟨v, m, n, t, hm, rfl, -, hs⟩ := exists_tangentMap_eq hw hc g g'
  obtain ⟨F, rfl⟩ := hs E
  rw [ξ.toFun_tangentMap, ← ξ.toFun_tangentMap m t hm, hξ, h1 t m hm]
  exact ξ'.toFun_tangentMap n (t ≫ u) (Category.assoc _ _ _).symm (tangentPush u rfl F)

end DerivedGeometry.ClassicalPrestack
