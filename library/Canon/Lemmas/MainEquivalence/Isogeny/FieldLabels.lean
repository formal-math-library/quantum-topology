import Canon.Lemmas.ClassicalLanglands.BasicLineBundle.PointTranslate
import Canon.Lemmas.ClassicalLanglands.CurveBridge.CanonicalRoot
import Canon.Lemmas.LanglandsStatement.Whittaker.InfinitesimalLifting
import Canon.Lemmas.SatakeTheory.OpenWindow.MovingClass
import Canon.Lemmas.ClassicalLanglands.CurveBridge.ThetaCount

/-!
# Labels over fields

The canonical bundle of a smooth projective curve has a square root.  A point of the
Beilinson–Drinfeld Grassmannian of one point over a field has its label in an affine open with a
coordinate, and extends to an algebraically closed field.

## Main results

* `MainEquivalence.nonempty_canonicalSquareRoot`: square roots of the canonical bundle.
* `MainEquivalence.exists_isLabelIn`: the label of a point over a field.
* `MainEquivalence.exists_extension_isAlgClosed`: extensions of points over fields.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands DerivedGeometry LanglandsStatement
  SatakeTheory
open SatakeTheory.OpenWindow (IsLabelIn)

namespace MainEquivalence

variable {k : Type u} [Field k]

/-- **The canonical bundle of a curve has a square root.** -/
theorem nonempty_canonicalSquareRoot [IsAlgClosed k] [CharZero k]
    (X : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve X.hom] :
    Nonempty (CanonicalSquareRoot X.hom) := by
  have := CurveBridge.isIntegral X.hom
  obtain ⟨L, h, ⟨e⟩⟩ := CurveBridge.exists_canonicalRoot X.hom
  exact ⟨⟨⟨_, h.isInvertible⟩, e⟩⟩

/-- **The label of a point over a field** lies in an affine open with a coordinate. -/
theorem exists_isLabelIn {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
    {A : RootedGrassmannianPoint k H X 0} (hA : IsField A.point.chain.algebra) :
    ∃ (V : X.left.Opens) (s : Γ(X.left, V)), IsAffineOpen V ∧ IsCoordinate X.hom s ∧
      IsLabelIn V A := by
  have := hA.nontrivial
  have : Subsingleton (PrimeSpectrum A.point.chain.algebra) := by
    let := hA.toField
    infer_instance
  obtain ⟨p⟩ : Nonempty (PrimeSpectrum A.point.chain.algebra) := inferInstance
  obtain ⟨i, hi⟩ : ∃ i : FactorisationOperation.Label A.point.chain.operation, ∀ j, j = i := by
    rw [A.operation_eq]
    exact ⟨(0 : Fin 1), fun j => Subsingleton.elim (α := Fin 1) j 0⟩
  obtain ⟨V, hx, hV, s, hs⟩ := exists_isCoordinate X.hom ((A.point.chain.points i).left p)
  refine ⟨V, s, hV, hs, fun j (q : PrimeSpectrum A.point.chain.algebra) _ => ?_⟩
  obtain rfl := hi j
  exact Subsingleton.elim p q ▸ hx

/-- **Points over fields extend** to algebraically closed fields. -/
theorem exists_extension_isAlgClosed {P : ClassicalPrestack k} {a : P.obj}
    (ha : IsField (P.p.obj a)) : ∃ (K : Type u) (_ : Field K) (_ : Algebra k K) (_ : IsAlgClosed K)
      (b : P.obj), Nonempty (a ⟶ b) ∧ Nonempty (P.p.obj b ≅ CommAlgCat.of k K) := by
  let := ha.toField
  obtain ⟨b, m, e, -⟩ := P.exists_lift_iso a (CommAlgCat.ofHom
    (IsScalarTower.toAlgHom k (P.p.obj a) (AlgebraicClosure (P.p.obj a))))
  exact ⟨_, _, _, inferInstance, b, ⟨m⟩, ⟨e.symm⟩⟩

end MainEquivalence

end
