import Canon.Lemmas.MainEquivalence.Covectors.Linear

/-!
# Charts with as many coordinates as there are covectors

A point with values in the ground field may be a point of several charts.  If all functionals on the
tangent vectors of one of them are covectors of the prestack, then the same holds for every chart
with as many coordinates.

## Main results

* `MainEquivalence.exists_covector_of_coordinates`: the covectors on another chart.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack

namespace MainEquivalence

variable {k : Type u} [Field k] {X : ClassicalPrestack k} {w w' x y : X.obj} {n : ℕ}

/-- A functional is determined by its values on the coordinate fields. -/
theorem functional_ext (c : CoordinateSystem k (X.p.obj w) (Fin n)) (g : w ⟶ x)
    {φ ψ : tangentVectors (X.p.map g).hom →ₗ[X.p.obj x] X.p.obj x}
    (h : ∀ l, φ (c.tangentVector (X.p.map g).hom l) = ψ (c.tangentVector (X.p.map g).hom l)) :
    φ = ψ :=
  LinearMap.ext fun D ↦ by
    rw [c.eq_sum_tangentVector _ D, map_sum, map_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [map_smul, map_smul, h]

/-- The functional with given values on the coordinate fields. -/
theorem exists_functional_eq (c : CoordinateSystem k (X.p.obj w) (Fin n)) (g : w ⟶ x)
    (η : Fin n → X.p.obj x) : ∃ φ : tangentVectors (X.p.map g).hom →ₗ[X.p.obj x] X.p.obj x,
      ∀ l, φ (c.tangentVector (X.p.map g).hom l) = η l := by
  classical
  refine ⟨{ toFun := fun D ↦ ∑ l, D.1 (c.coord l) * η l
            map_add' := fun D E ↦ by simp [add_mul, Finset.sum_add_distrib]
            map_smul' := fun a D ↦ by simp [Finset.mul_sum, mul_assoc] }, fun l ↦ ?_⟩
  simp [CoordinateSystem.tangentVector, apply_ite (X.p.map g).hom]

variable [Algebra.Smooth k (X.p.obj w)] (hw : X.HasInfinitesimalLifting w)
  (hc : ∀ b : X.obj, ∃ (v : X.obj) (m : w ⟶ v) (n : b ⟶ v),
    ∀ ⦃y : X.obj⦄ (f : w ⟶ y) (g : b ⟶ y), ∃! t : v ⟶ y, m ≫ t = f ∧ n ≫ t = g)
  (hs : HaveSmoothCoproduct w w) (hw' : X.HasInfinitesimalLifting w')
  (hc' : ∀ b : X.obj, ∃ (v : X.obj) (m : w' ⟶ v) (n : b ⟶ v),
    ∀ ⦃y : X.obj⦄ (f : w' ⟶ y) (g : b ⟶ y), ∃! t : v ⟶ y, m ≫ t = f ∧ n ≫ t = g)

include hw hc hs hw' hc'

/-- **The covectors on another chart** with as many coordinates. -/
theorem exists_covector_of_coordinates (c : CoordinateSystem k (X.p.obj w) (Fin n))
    (c' : CoordinateSystem k (X.p.obj w') (Fin n)) {g : w ⟶ x}
    (h : ∀ φ, ∃ ξ : Covector x, ξ.toFun g = φ) (u : x ⟶ y)
    (hx : Function.Surjective (algebraMap k (X.p.obj y))) (g' : w' ⟶ y)
    (φ : tangentVectors (X.p.map g').hom →ₗ[X.p.obj y] X.p.obj y) :
    ∃ ξ : Covector y, ξ.toFun g' = φ := by
  have hsurj (η : Fin n → X.p.obj y) : ∃ ξ : Covector y, ξ.coordinates c (g ≫ u) = η := by
    choose a ha using fun l ↦ hx (η l)
    obtain ⟨ψ, hψ⟩ := exists_functional_eq c g fun l ↦ algebraMap k _ (a l)
    obtain ⟨ξ, rfl⟩ := h ψ
    obtain ⟨ξ', hξ, -⟩ := ξ.existsUnique_isMap hw hc hs g u
    refine ⟨ξ', funext fun l ↦ ?_⟩
    rw [hξ.coordinates, Covector.coordinates, hψ, ← ha]
    exact (X.p.map u).hom.commutes _
  choose s hs using hsurj
  have hinj {ξ ξ' : Covector y} (h : ξ.coordinates c (g ≫ u) = ξ'.coordinates c (g ≫ u)) :
      ξ = ξ' :=
    Covector.ext_of_chart hw hc (g ≫ u) (functional_ext c _ (congrFun h))
  let T : (Fin n → X.p.obj y) →ₗ[X.p.obj y] (Fin n → X.p.obj y) :=
    { toFun := fun η ↦ (s η).coordinates c' g'
      map_add' := fun η θ ↦ by
        rw [show s (η + θ) = s η + s θ from hinj (by
          rw [hs]
          exact (congrArg₂ (· + ·) (hs η) (hs θ)).symm)]
        rfl
      map_smul' := fun a η ↦ by
        rw [show s (a • η) = a • s η from hinj (by
          rw [hs, Covector.coordinates_smul, hs])]
        rfl }
  have hT : Function.Injective (T.restrictScalars k) := fun η θ h ↦ by
    have h1 : s η = s θ := Covector.ext_of_chart hw' hc' g' (functional_ext c' _ (congrFun h))
    rw [← hs η, h1, hs]
  have : Module.Finite k (X.p.obj y) :=
    Module.Finite.of_surjective (Algebra.linearMap k (X.p.obj y)) hx
  obtain ⟨η, hη⟩ := (LinearMap.injective_iff_surjective.1 hT)
    fun l ↦ φ (c'.tangentVector (X.p.map g').hom l)
  exact ⟨s η, functional_ext c' _ (congrFun hη)⟩

end MainEquivalence
