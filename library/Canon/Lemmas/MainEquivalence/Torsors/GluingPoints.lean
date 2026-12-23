import Canon.Lemmas.MainEquivalence.VacuumCharacter.OrbitFunctions
import Canon.MainEquivalence.MovedFrame

/-!
# Words of root elements over the overlap of two charts

Bundles with a given torus bundle are glued over the overlap of two charts of a curve by products of
root elements and a point of the torus.  The universal point of an orbit at a point of the curve has
such a form, too, with a function on the overlap in place of the uniformiser.

## Main definitions

* `HopfAlgebra.CellDatum.gluingPoint`: the points that glue bundles.
* `HopfAlgebra.CellDatum.unitPoint`: the universal point of an orbit.
* `HopfAlgebra.CellDatum.orbitFunction`: the functions that belong to its coordinates.
-/

noncomputable section

universe u

open TensorProduct
open Multiplicative (ofAdd)

namespace HopfAlgebra.CellDatum

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {ι : Type u}
  {Λ : Type u} [AddCommGroup Λ] (D : CellDatum k H ι Λ (Λ →+ ℤ)) (b : D.P.Base)

/-- The product of the root elements of multiples of functions, times a point of the torus: the
point by which `LanglandsStatement.TorusFrame.gluing` glues bundles. -/
def gluingPoint {A R : Type u} [CommRing A] [Algebra k A] [CommRing R] [Algebra k R]
    (γ : Multiplicative Λ →* A) {n : ℕ} (i : Fin n → ι) (f : Fin n → A) (x : Fin n → R) :
    Points k H (R ⊗[k] A) :=
  (List.ofFn fun j ↦ D.x (i j) (x j ⊗ₜ[k] f j)).prod *
    D.tor ((Algebra.TensorProduct.includeRight : A →ₐ[k] R ⊗[k] A).toMonoidHom.comp γ)

/-- **The universal point of an orbit** with a unit in place of the uniformiser. -/
def unitPoint {m : ι → ℤ} {κ : Λ →+ ℤ} {B T : Type u} [CommRing B] [Algebra k B] [CommRing T]
    [Algebra k T] (α : MvPolynomial (D.OrbitIndex b m κ) B →ₐ[k] T) (s : Tˣ) : Points k H T :=
  (D.lpos.map fun i ↦ D.x i (D.unitParameter b α s (· = 0) i)).prod *
    (D.lpos.map fun i ↦ D.x i (D.unitParameter b α s (· ≠ 0) i)).prod *
      D.tor (SatakeTheory.MainEquivalence.movePoint 1 s κ)

/-- The function on the overlap of a coordinate of an orbit. -/
def orbitFunction {A : Type u} [CommRing A] {m : ι → ℤ} {κ : Λ →+ ℤ} (γ : Multiplicative Λ →* A)
    (τ : Aˣ) (p : D.OrbitIndex b m κ) : A :=
  γ (ofAdd (D.P.root p.1.1)) * (τ ^ ((p.2 : ℤ) - m p.1.1) : Aˣ)

/-- Gluings are natural. -/
theorem map_gluingPoint {A R R' : Type u} [CommRing A] [Algebra k A] [CommRing R] [Algebra k R]
    [CommRing R'] [Algebra k R'] (φ : R →ₐ[k] R') (γ : Multiplicative Λ →* A) {n : ℕ}
    (i : Fin n → ι) (f : Fin n → A) (x : Fin n → R) :
    pointsMap k H (Algebra.TensorProduct.map φ (AlgHom.id k A)) (D.gluingPoint γ i f x) =
      D.gluingPoint γ i f (φ ∘ x) := by
  rw [gluingPoint, gluingPoint, map_mul, map_list_prod, List.map_ofFn, D.map_tor]
  refine congrArg₂ (· * ·) (congrArg (fun g => (List.ofFn g).prod) (funext fun j => ?_))
    (congrArg _ (MonoidHom.ext fun z => ?_))
  · exact (D.map_x _ _ _).trans (congrArg _ (Algebra.TensorProduct.map_tmul _ _ _ _))
  · exact (Algebra.TensorProduct.map_tmul _ _ _ _).trans (by simp)

end HopfAlgebra.CellDatum

end
