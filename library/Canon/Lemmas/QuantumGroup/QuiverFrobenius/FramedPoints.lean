import Canon.Lemmas.QuantumGroup.QuiverFrobenius.Hom
import Canon.QuantumGroup.QuantumQuiver.Framed
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Points of the space of framed representations of a quiver

The coordinate ring of the space of framed representations of a quiver represents the families of
matrices on the arrows of the double.  That of the quantised locus represents those for which both
factors of the multiplicative moment map are invertible, for every arrow.

## Main results

* `QuantumGroup.QuiverCoordinateRing.existsUnique_map_gen`
* `QuantumGroup.FramedCoordinateRing.existsUnique_map_gen_iff`
-/

universe u v

namespace QuantumGroup

open SourceTargetQuiver QuiverFrobenius

variable {k : Type*} [CommRing k] {Q : SourceTargetQuiver.{u, v}} {d : Q.I₀ → ℕ} {B : Type*}
  [CommRing B] [Algebra k B]

/-- **The universal family of matrices.**  The homomorphisms from the coordinate ring of the space
of framed representations to a commutative algebra are the families of matrices over it, by the
images of the coordinate functions. -/
theorem QuiverCoordinateRing.existsUnique_map_gen (X : Q.MatrixFamily d B) :
    ∃! φ : QuiverCoordinateRing k Q d →ₐ[k] B, ∀ a, (gen k Q d a).map φ = X a := by
  let x (e : Q.Entry d) : B := X e.1 e.2.1 e.2.2
  refine ⟨(MvPolynomial.aeval x : MvPolynomial (Q.Entry d) k →ₐ[k] B),
    fun a => Matrix.ext fun i j => MvPolynomial.aeval_X x ⟨a, i, j⟩, fun φ h => ?_⟩
  exact MvPolynomial.algHom_ext (A := B) fun ⟨a, i, j⟩ =>
    (congrFun₂ (h a) i j).trans (MvPolynomial.aeval_X x ⟨a, i, j⟩).symm

variable [DecidableEq Q.I₀] [Fintype Q.I₁]

/-- **The universal family over the quantised locus.**  The homomorphisms from its coordinate ring
to a commutative algebra are the families of matrices over it for which both factors of the
multiplicative moment map are invertible, for every arrow. -/
theorem FramedCoordinateRing.existsUnique_map_gen_iff (X : Q.MatrixFamily d B) :
    (∃! φ : FramedCoordinateRing k Q d →ₐ[k] B, ∀ a, (gen k Q d a).map φ = X a) ↔
      ∀ e, IsUnit (sourceFactor (1 : k) X e) ∧ IsUnit (targetFactor (1 : k) X e) := by
  let P := MvPolynomial (Q.Entry d) k
  let L := Localization.Away (framedDeterminant k Q d)
  let G : Q.MatrixFamily d P := QuiverCoordinateRing.gen k Q d
  obtain ⟨f, hf, hf'⟩ : ∃! f : P →ₐ[k] B, ∀ a, (G a).map f = X a :=
    QuiverCoordinateRing.existsUnique_map_gen X
  have h : IsUnit (f (framedDeterminant k Q d)) ↔
      ∀ e, IsUnit (sourceFactor (1 : k) X e) ∧ IsUnit (targetFactor (1 : k) X e) := by
    have hs e : f (sourceFactor (1 : k) G e).det = (sourceFactor (1 : k) X e).det :=
      (AlgHom.map_det f _).trans (congrArg Matrix.det ((map_sourceFactor f 1 G e).trans
        (by rw [funext hf])))
    have ht e : f (targetFactor (1 : k) G e).det = (targetFactor (1 : k) X e).det :=
      (AlgHom.map_det f _).trans (congrArg Matrix.det ((map_targetFactor f 1 G e).trans
        (by rw [funext hf])))
    simp only [Matrix.isUnit_iff_isUnit_det, ← IsUnit.mul_iff, ← hs, ← ht, ← map_mul]
    exact (iff_of_eq (congrArg IsUnit (map_prod f _ _))).trans IsUnit.prod_univ_iff
  have hφ (φ : L →ₐ[k] B) : (∀ a, (gen k Q d a).map φ = X a) ↔
      φ.comp (IsScalarTower.toAlgHom k P L) = f :=
    ⟨fun h => hf' _ h, fun h a => (congrArg (fun g : P →ₐ[k] B => (G a).map g) h).trans (hf a)⟩
  refine (existsUnique_congr hφ).trans (.trans ?_ h)
  refine ⟨fun ⟨φ, h, _⟩ => ?_, fun hu => ?_⟩
  · exact h ▸ (IsLocalization.Away.algebraMap_isUnit (S := L) (framedDeterminant k Q d)).map φ
  · exact ⟨IsLocalization.Away.liftAlgHom (S := L) (framedDeterminant k Q d) (f := f) hu,
      AlgHom.ext fun x => IsLocalization.Away.lift_eq (S := L) _ hu x, fun φ h =>
      Localization.algHom_ext _ (h.trans (AlgHom.ext fun x =>
        (IsLocalization.Away.lift_eq (S := L) _ hu x).symm))⟩

end QuantumGroup
