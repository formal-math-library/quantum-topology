import Canon.Lemmas.LanglandsStatement.Whittaker.InfinitesimalLifting
import Canon.Lemmas.MainEquivalence.Covectors.TangentVectors

/-!
# Covectors of prestacks

A covector of a prestack in groupoids at a point is a linear functional on the tangent vectors of
all points which map to it, compatible with maps of points. In coordinates it is given by numbers,
which change by the Jacobian.

## Main definitions

* `DerivedGeometry.ClassicalPrestack.Covector`: the covectors at a point.
* `DerivedGeometry.ClassicalPrestack.Covector.coordinates`: their values on coordinate fields.

## Main results

* `DerivedGeometry.ClassicalPrestack.Covector.coordinates_comp`: change of coordinates.
-/

noncomputable section

universe u

open CategoryTheory

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] {X : ClassicalPrestack k}

theorem comp_mem_tangentVectors {w w' x : X.obj} (m : w ⟶ w') (g : w' ⟶ x)
    {D : X.p.obj w' →ₗ[k] X.p.obj x} (hD : D ∈ tangentVectors (X.p.map g).hom) :
    D ∘ₗ (X.p.map m).hom.toLinearMap ∈ tangentVectors (X.p.map (m ≫ g)).hom :=
  DerivedGeometry.comp_mem_tangentVectors _ hD fun a => by rw [Functor.map_comp]; rfl

/-- A covector at a point: a linear functional on the tangent vectors of the points which map to
it, compatible with maps of points. -/
structure Covector (x : X.obj) where
  /-- The value on a tangent vector of a point which maps to `x`. -/
  toFun : ∀ ⦃w : X.obj⦄ (g : w ⟶ x), tangentVectors (X.p.map g).hom →ₗ[X.p.obj x] X.p.obj x
  map_comp : ∀ ⦃w w' : X.obj⦄ (m : w ⟶ w') (g : w' ⟶ x) (D : tangentVectors (X.p.map g).hom),
    toFun (m ≫ g) ⟨_, comp_mem_tangentVectors m g D.2⟩ = toFun g D

namespace Covector

variable {w w' x : X.obj} (ξ : Covector x) {n n' : ℕ}
  (c : CoordinateSystem k (X.p.obj w) (Fin n)) (c' : CoordinateSystem k (X.p.obj w') (Fin n'))

/-- The values of a covector on the coordinate fields of a point. -/
def coordinates (g : w ⟶ x) (l : Fin n) : X.p.obj x :=
  ξ.toFun g (c.tangentVector (X.p.map g).hom l)

/-- **Change of coordinates** by the Jacobian. -/
theorem coordinates_comp (m : w ⟶ w') (g : w' ⟶ x) (i : Fin n') :
    ξ.coordinates c' g i = ∑ l, (X.p.map g).hom (c'.deriv i ((X.p.map m).hom (c.coord l))) *
      ξ.coordinates c (m ≫ g) l := by
  rw [coordinates, ← ξ.map_comp m, c.eq_sum_tangentVector (X.p.map (m ≫ g)).hom ⟨_, _⟩, map_sum]
  exact Finset.sum_congr rfl fun l _ => map_smul _ _ _

end Covector

section SmoothMaps

variable {w w' x : X.obj} {n n' : ℕ} (c : CoordinateSystem k (X.p.obj w) (Fin n))
  (c' : CoordinateSystem k (X.p.obj w') (Fin n')) {m : w ⟶ w'} {g : w' ⟶ x}

/-- The Jacobian of a smooth map is injective on covectors. -/
theorem eq_of_jacobian (hm : (X.p.map m).hom.toRingHom.FormallySmooth) {η η' : Fin n → X.p.obj x}
    (h : ∀ i, ∑ l, (X.p.map g).hom (c'.deriv i ((X.p.map m).hom (c.coord l))) * η l =
      ∑ l, (X.p.map g).hom (c'.deriv i ((X.p.map m).hom (c.coord l))) * η' l) : η = η' := by
  classical
  funext l₀
  let D := c.tangentVector ((X.p.map g).hom.comp (X.p.map m).hom) l₀
  obtain ⟨E, hE, hED⟩ := exists_tangentVector_comp_eq hm (X.p.map g).hom D.2
  have h1 (θ : Fin n → X.p.obj x) : θ l₀ = ∑ i, E (c'.coord i) *
      ∑ l, (X.p.map g).hom (c'.deriv i ((X.p.map m).hom (c.coord l))) * θ l := by
    have h2 (l) : (if l₀ = l then 1 else 0) = ∑ i, E (c'.coord i) *
        (X.p.map g).hom (c'.deriv i ((X.p.map m).hom (c.coord l))) := by
      have h3 : D.1 (c.coord l) = if l₀ = l then 1 else 0 := by
        simp [D, CoordinateSystem.tangentVector, apply_ite (X.p.map g).hom,
          apply_ite (X.p.map m).hom]
      have h4 := congrArg (fun F : tangentVectors (X.p.map g).hom =>
        F.1 ((X.p.map m).hom (c.coord l))) (c'.eq_sum_tangentVector (X.p.map g).hom ⟨E, hE⟩)
      rw [← h3, ← hED]
      refine h4.trans ?_
      simp [LinearMap.sum_apply, CoordinateSystem.tangentVector]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [← mul_assoc, ← Finset.sum_mul, ← h2]
    simp
  rw [h1 η, h1 η', Finset.sum_congr rfl fun i _ => congrArg _ (h i)]

end SmoothMaps

end DerivedGeometry.ClassicalPrestack
