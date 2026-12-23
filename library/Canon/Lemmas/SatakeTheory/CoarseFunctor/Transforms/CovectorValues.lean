import Canon.Lemmas.DerivedGeometry.Covectors.Descent
import Canon.Lemmas.DerivedGeometry.Covectors.Pullback
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.RelativeLifting

/-!
# Covectors are determined by their values on a chart

Along a smooth map of points tangent vectors lift, so the coordinates of a covector on a chart of a
prestack determine it.

## Main results

* `DerivedGeometry.ClassicalPrestack.Covector.eq_of_coordinates_eq`.
* `DerivedGeometry.ClassicalPrestack.Covector.coordinates_pullback`: pullbacks.
-/

noncomputable section

universe u

open CategoryTheory

namespace DerivedGeometry.ClassicalPrestack

namespace Covector

variable {k : Type u} [CommRing k] {X : ClassicalPrestack k} {w x : X.obj}

/-- The value of a covector in coordinates. -/
theorem toFun_eq_sum_coord (ξ : Covector x) {n : ℕ}
    (c : CoordinateSystem k (X.p.obj w) (Fin n)) (g : w ⟶ x) (D : tangentVectors (X.p.map g).hom) :
    ξ.toFun g D = ∑ l, D.1 (c.coord l) * ξ.coordinates c g l := by
  conv_lhs => rw [c.eq_sum_tangentVector (X.p.map g).hom D]
  simp [coordinates]

/-- The values of a covector on a chart determine it. -/
theorem eq_of_toFun_eq (hw : X.HasInfinitesimalLifting w)
    (hc : ∀ b : X.obj, ∃ (v : X.obj) (m : w ⟶ v) (n : b ⟶ v),
      ∀ ⦃y : X.obj⦄ (f : w ⟶ y) (g : b ⟶ y), ∃! t : v ⟶ y, m ≫ t = f ∧ n ≫ t = g)
    {ξ ξ' : Covector x} {g : w ⟶ x} (h : ξ.toFun g = ξ'.toFun g) : ξ = ξ' := by
  suffices H : ξ.toFun = ξ'.toFun by
    cases ξ
    cases ξ'
    congr
  funext w' g'
  refine LinearMap.ext fun ⟨D, hD⟩ => ?_
  obtain ⟨v, i, j, hv⟩ := hc w'
  obtain ⟨t, ⟨rfl, rfl⟩, -⟩ := hv g g'
  obtain ⟨E, hE, rfl⟩ := exists_tangentVector_comp_eq (formallySmooth_of_coproduct hw i j
    fun _ f g => hv f g) (X.p.map t).hom (D := D) (by rwa [Functor.map_comp] at hD)
  have key (ζ : Covector x) : ζ.toFun (j ≫ t) ⟨_, comp_mem_tangentVectors j t hE⟩ =
      ζ.toFun (i ≫ t) ⟨_, comp_mem_tangentVectors i t hE⟩ :=
    (ζ.map_comp j t ⟨E, hE⟩).trans (ζ.map_comp i t ⟨E, hE⟩).symm
  exact (key ξ).trans ((congrFun (congrArg DFunLike.coe h) _).trans (key ξ').symm)

/-- **The coordinates of a covector on a chart** determine it. -/
theorem eq_of_coordinates_eq (hw : X.HasInfinitesimalLifting w)
    (hc : ∀ b : X.obj, ∃ (v : X.obj) (m : w ⟶ v) (n : b ⟶ v),
      ∀ ⦃y : X.obj⦄ (f : w ⟶ y) (g : b ⟶ y), ∃! t : v ⟶ y, m ≫ t = f ∧ n ≫ t = g)
    {ξ ξ' : Covector x} {g : w ⟶ x} {n : ℕ} (c : CoordinateSystem k (X.p.obj w) (Fin n))
    (h : ξ.coordinates c g = ξ'.coordinates c g) : ξ = ξ' :=
  eq_of_toFun_eq hw hc (LinearMap.ext fun D => by
    rw [toFun_eq_sum_coord ξ c, toFun_eq_sum_coord ξ' c, h])

/-- **The coordinates of the pullback of a covector**. -/
theorem coordinates_pullback {Y : ClassicalPrestack k} (f : X.toBasedCategory ⥤ᵇ Y.toBasedCategory)
    {b : Y.obj} (m : b ⟶ f.obj w) {n n' : ℕ} (c : CoordinateSystem k (Y.p.obj b) (Fin n))
    (c' : CoordinateSystem k (X.p.obj w) (Fin n')) {g : w ⟶ x} (η : Covector (f.obj x))
    (i : Fin n') : (η.pullback f).coordinates c' g i =
      ∑ l, (X.p.map g).hom (c'.deriv i ((imageMap f m).hom (c.coord l))) *
        algebraIso f x (η.coordinates c (m ≫ f.map g) l) := by
  let D := pushTangent f g (c'.tangentVector (X.p.map g).hom i)
  refine (congrArg (algebraIso f x) ((η.map_comp m (f.map g) D).symm.trans
    (η.toFun_eq_sum_coord c (m ≫ f.map g)
      ⟨_, comp_mem_tangentVectors m (f.map g) D.2⟩))).trans ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun l _ => (map_mul _ _ _).trans (congrArg (· * _) ?_)
  exact (algebraIso f x).apply_symm_apply _

end Covector

end DerivedGeometry.ClassicalPrestack

end
