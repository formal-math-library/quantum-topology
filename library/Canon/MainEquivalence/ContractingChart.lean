import Canon.Lemmas.LanglandsStatement.Whittaker.InfinitesimalLifting
import Mathlib.Algebra.Polynomial.Laurent

/-!
# Contracting charts

An open part of a prestack in groupoids may be enlarged by a closed part that looks, on smooth
charts, like the zero section of a vector bundle whose coordinates are contracted by the
multiplicative group.

## Main definitions

* `DerivedGeometry.ClassicalPrestack.IsOpenPart`: open parts of a prestack.
* `DerivedGeometry.ClassicalPrestack.unionPart`: unions of open parts.
* `DerivedGeometry.ClassicalPrestack.IsQuasiCompactPart`: those reached by finitely many charts.
* `DerivedGeometry.ClassicalPrestack.ContractingChart`: smooth charts with contracted coordinates.
* `DerivedGeometry.ClassicalPrestack.IsContractingStep`: an open part is another one and the zero
  sections of contracting charts.
-/

noncomputable section

universe u

open CategoryTheory LaurentPolynomial

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] (X : ClassicalPrestack k)

/-- A class of points is an *open part* of a prestack if maps of points keep it and it is given, on
each point over an algebra of finite type, by the complement of the zeros of an ideal. -/
structure IsOpenPart (U : ObjectProperty X.obj) : Prop where
  of_hom {x y : X.obj} (f : x ⟶ y) (hx : U x) : U y
  exists_ideal (x : X.obj) [Algebra.FiniteType k (X.p.obj x)] :
    ∃ I : Ideal (X.p.obj x), ∀ (y : X.obj) (f : x ⟶ y), U y ↔ I.map (X.p.map f).hom = ⊤

/-- The union of open parts: the points over fields under a point of it lie in one of them. -/
def unionPart {ι : Type*} (U : ι → ObjectProperty X.obj) : ObjectProperty X.obj :=
  fun x ↦ ∀ (y : X.obj) (_ : x ⟶ y), IsField (X.p.obj y) → ∃ i, U i y

/-- A class of points is *quasi-compact* if finitely many smooth charts in it, over smooth
algebras, reach all its points over the ground ring. -/
def IsQuasiCompactPart (U : ObjectProperty X.obj) : Prop :=
  ∃ (m : ℕ) (a : Fin m → X.obj), (∀ i, Algebra.Smooth k (X.p.obj (a i)) ∧
    X.HasInfinitesimalLifting (a i) ∧ U (a i)) ∧
    ∀ x : X.obj, Function.Bijective (algebraMap k (X.p.obj x)) → U x → ∃ i, Nonempty (a i ⟶ x)

/-- A smooth chart whose algebra is a polynomial ring, with positive weights of the variables, such
that the chart does not change if the variables are scaled. -/
structure ContractingChart where
  /-- The coefficients of the polynomials. -/
  base : Type u
  [commRing : CommRing base]
  [algebra : Algebra k base]
  [smooth : Algebra.Smooth k base]
  /-- The number of variables. -/
  n : ℕ
  /-- The weights of the variables. -/
  weight : Fin n → ℕ
  weight_pos : ∀ i, 0 < weight i
  /-- The chart. -/
  point : X.obj
  /-- The coordinates on the chart. -/
  coordinates : X.p.obj point ≃ₐ[k] MvPolynomial (Fin n) base
  hasInfinitesimalLifting : X.HasInfinitesimalLifting point
  exists_scaling : ∃ (y : X.obj) (e : X.p.obj y ≃ₐ[k] (MvPolynomial (Fin n) base)[T;T⁻¹])
    (f g : point ⟶ y), ∀ a,
      e ((X.p.map f).hom a) = C (coordinates a) ∧
      e ((X.p.map g).hom a) =
        MvPolynomial.aeval (fun i ↦ C (MvPolynomial.X i) * T (weight i : ℤ)) (coordinates a)

variable {X}

/-- The ideal of the zero section of a contracting chart. -/
def ContractingChart.zeroIdeal (c : X.ContractingChart) : Ideal (X.p.obj c.point) :=
  let _ := c.commRing
  let _ := c.algebra
  Ideal.span (Set.range fun i ↦ c.coordinates.symm (MvPolynomial.X i))

/-- An open part `U'` is the union of an open part `U` and of zero sections: each point of `U'` over
the ground ring that does not lie in `U` lies on the zero section of a contracting chart in `U'`,
and elsewhere this chart lies in `U`. -/
structure IsContractingStep (U U' : ObjectProperty X.obj) : Prop where
  le : U ≤ U'
  exists_chart (x : X.obj) (hx : Function.Bijective (algebraMap k (X.p.obj x))) (h' : U' x)
    (h : ¬ U x) : ∃ c : X.ContractingChart, U' c.point ∧ Nonempty (c.point ⟶ x) ∧
      ∀ (y : X.obj) (f : c.point ⟶ y), U y ↔ c.zeroIdeal.map (X.p.map f).hom = ⊤

end DerivedGeometry.ClassicalPrestack

end
