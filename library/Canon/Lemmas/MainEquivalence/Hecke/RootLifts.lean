import Canon.Lemmas.LanglandsSpectral.HK.SquareRootHom
import Canon.Lemmas.MainEquivalence.Hecke.PolynomialRoots

/-!
# Maps of square roots over polynomial rings

Over polynomial rings with coefficients in an algebraically closed field, lines are trivial and
units are squares. So maps between points with square roots of a line lift to the square roots.

## Main results

* `LanglandsStatement.exists_squareRootHom`
-/

noncomputable section

universe u

open CategoryTheory TensorProduct DerivedGeometry SatakeTheory.MainEquivalence

namespace LanglandsStatement

/-- **Maps of points lift to square roots over polynomial rings.** -/
theorem exists_squareRootHom {k : Type u} [CommRing k] {X : ClassicalPrestack k} {L : StackLine X}
    {P Q : SquareRootPoint L} (m : P.point ⟶ Q.point) {K σ τ : Type*} [Field K] [IsAlgClosed K]
    (e : X.p.obj P.point ≃+* MvPolynomial σ K) (e' : X.p.obj Q.point ≃+* MvPolynomial τ K) :
    ∃ n : P ⟶ Q, n.point = m := by
  have := subsingleton_pic_of_ringEquiv e
  have := subsingleton_pic_of_ringEquiv e'
  have := L.invertible Q.point
  obtain ⟨a⟩ : Nonempty (P.root ≃ₗ[X.p.obj P.point] X.p.obj P.point) :=
    Module.Invertible.free_iff_linearEquiv.1 inferInstance
  obtain ⟨b⟩ : Nonempty (Q.root ≃ₗ[X.p.obj Q.point] X.p.obj Q.point) :=
    Module.Invertible.free_iff_linearEquiv.1 inferInstance
  obtain ⟨t, ht⟩ := exists_map_square_eq (σ := (X.p.map m).hom.toRingHom)
    (fun c => isSquare_of_isUnit_of_ringEquiv e') a b P.square_surjective Q.square_surjective
    (χ := { L.map m with map_smul' := L.map_smul m }) (L.span_range_map m)
  obtain ⟨n, hn, -⟩ := LanglandsSpectral.exists_squareRootPoint_hom m t.toAddMonoidHom
    t.map_smulₛₗ fun x y => (ht x y).symm
  exact ⟨n, hn⟩

end LanglandsStatement

end
