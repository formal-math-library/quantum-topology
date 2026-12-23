import Canon.Lemmas.LanglandsSpectral.HK.SquareRootLocalIso
import Canon.Lemmas.LanglandsSpectral.HK.SquareRootPush
import Canon.Lemmas.LanglandsStatement.Whittaker.InfinitesimalLifting
import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.FreeModule.Basic

/-!
# Common extensions of points of prestacks

Two points over a point with values in a field have a common extension, with values in a field. This
also holds for square roots of a line over such points.

## Main results

* `DerivedGeometry.ClassicalPrestack.exists_common_isField`: common extensions of points.
* `LanglandsStatement.SquareRootPoint.exists_common_isField`: common extensions of square roots.
-/

universe u

open CategoryTheory TensorProduct

noncomputable section

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] {X : ClassicalPrestack k}

/-- Every point maps to one with values in a field, along any map of its algebra to a nontrivial
one. -/
theorem exists_isField (a : X.obj) {R : Type u} [CommRing R] [Algebra k R] [Nontrivial R]
    (q : X.p.obj a →ₐ[k] R) : ∃ (z : X.obj) (f : a ⟶ z) (r : R →ₐ[k] X.p.obj z),
      IsField (X.p.obj z) ∧ (X.p.map f).hom = r.comp q := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal R
  let := Ideal.Quotient.field m
  obtain ⟨z, f, e, hf⟩ := X.exists_lift_iso a (CommAlgCat.ofHom ((Ideal.Quotient.mkₐ k m).comp q))
  refine ⟨z, f, (CommAlgCat.algEquivOfIso e).toAlgHom.comp (Ideal.Quotient.mkₐ k m),
    (CommAlgCat.algEquivOfIso e).symm.toMulEquiv.isField (Field.toIsField (R ⧸ m)), ?_⟩
  rw [hf]
  rfl

/-- **Common extensions**: two maps from a point with values in a field to points with values in
nontrivial algebras are completed to a square by a point with values in a field. -/
theorem exists_common_isField {x a b : X.obj} (hx : IsField (X.p.obj x)) (u : x ⟶ a) (v : x ⟶ b)
    [Nontrivial (X.p.obj a)] [Nontrivial (X.p.obj b)] :
    ∃ (z : X.obj) (f : a ⟶ z) (g : b ⟶ z), IsField (X.p.obj z) ∧ u ≫ f = v ≫ g := by
  let := (X.p.map u).hom.toRingHom.toAlgebra
  let := (X.p.map v).hom.toRingHom.toAlgebra
  have : IsScalarTower k (X.p.obj x) (X.p.obj a) :=
    .of_algebraMap_eq fun r => ((X.p.map u).hom.commutes r).symm
  have : IsScalarTower k (X.p.obj x) (X.p.obj b) :=
    .of_algebraMap_eq fun r => ((X.p.map v).hom.commutes r).symm
  have : Module.Free (X.p.obj x) (X.p.obj a) :=
    let := hx.toField
    Module.Free.of_divisionRing _ _
  have : Nontrivial (X.p.obj a ⊗[X.p.obj x] X.p.obj b) :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_flat_left _ _ _
      (by let := hx.toField; exact (X.p.map v).hom.toRingHom.injective)
  obtain ⟨z, f, r, hz, hf⟩ := X.exists_isField a ((Algebra.TensorProduct.includeLeft
    (R := X.p.obj x) (S := k) (A := X.p.obj a) (B := X.p.obj b)))
  obtain ⟨g, -, hg⟩ := X.exists_factor v (u ≫ f) (CommAlgCat.ofHom (r.comp
    ((Algebra.TensorProduct.includeRight (R := X.p.obj x) (A := X.p.obj a)
      (B := X.p.obj b)).restrictScalars k))) (by
    ext c
    rw [Functor.map_comp]
    change (X.p.map f).hom ((X.p.map u).hom c) = r (1 ⊗ₜ (X.p.map v).hom c)
    rw [hf]
    exact congrArg r ((Algebra.TensorProduct.algebraMap_apply c).symm.trans
      (Algebra.TensorProduct.algebraMap_apply' c)))
  exact ⟨z, f, g, hz, hg.symm⟩

end DerivedGeometry.ClassicalPrestack

open DerivedGeometry LanglandsSpectral

namespace LanglandsStatement.SquareRootPoint

variable {k : Type u} [CommRing k] {X : ClassicalPrestack k} {L : StackLine X}

/-- **Common extensions of square roots**: two square roots of a line over a point with values in a
field become isomorphic over a larger field. -/
theorem exists_common_isField (h2 : IsUnit (2 : k)) {x : X.obj} (hx : IsField (X.p.obj x))
    {P Q : SquareRootPoint L} (u : x ⟶ P.point) (v : x ⟶ Q.point) [Nontrivial (X.p.obj P.point)]
    [Nontrivial (X.p.obj Q.point)] : ∃ (R : SquareRootPoint L) (f : P ⟶ R) (g : Q ⟶ R),
      IsField (X.p.obj R.point) ∧ u ≫ f.point = v ≫ g.point := by
  obtain ⟨z, f, g, hz, h⟩ := ClassicalPrestack.exists_common_isField hx u v
  obtain ⟨N, hN, sq, hs, m, rfl⟩ := exists_squareRootPoint_push P f
  obtain ⟨N', hN', sq', hs', m', rfl⟩ := exists_squareRootPoint_push Q g
  have := hz.nontrivial
  obtain ⟨q⟩ : Nonempty (PrimeSpectrum (X.p.obj z)) := inferInstance
  obtain ⟨S, μ, n, hn, -, q', -⟩ := exists_etale_hom_squareRootPoint h2 (P := ⟨z, N, hN, sq, hs⟩)
    (Q := ⟨z, N', hN', sq', hs'⟩) (𝟙 z) q
  have : Nontrivial ((squareRootGerbe L).p.obj S) := q'.nontrivial
  obtain ⟨R, r, -, hR, -⟩ := ClassicalPrestack.exists_isField (X := squareRootGerbe L) S
    (AlgHom.id k _)
  change SquareRootPoint L at R
  change S ⟶ R at r
  refine ⟨R, m ≫ n ≫ r, m' ≫ μ ≫ r, hR, ?_⟩
  change u ≫ m.point ≫ n.point ≫ r.point = v ≫ m'.point ≫ μ.point ≫ r.point
  have h1 : n.point = μ.point := hn.trans (Category.id_comp _)
  rw [h1, ← Category.assoc, h, Category.assoc]

end LanglandsStatement.SquareRootPoint

end
