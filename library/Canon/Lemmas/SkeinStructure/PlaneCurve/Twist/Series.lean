/-
The series of symmetric functions of a Weierstrass polynomial.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Omega
import Canon.Lemmas.SymmetricFunction.SchurBasis
import Mathlib.LinearAlgebra.Quotient.Pi
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.Polynomial.ScaleRoots

/-!
# The series of a Weierstrass polynomial

A monic `f ∈ ℂ[[x]][y]` of degree `n` gives the algebra `R = ℂ[[x]][y]/(f)`.  An ideal `I` of
colength `l` contains `x ^ l`, so it is a subspace of `R / x ^ (l + 1)`, whose basis is
`x ^ j y ^ i`, invariant under `x` and `y`; the space `I / x I` carries the action of `y` and
the coefficient of `y ^ (n - 1)` at `x = 0`.  The series has in degree `l` the sum of the
symmetric functions of these pairs.

## Main definitions

* `SkeinStructure.PlaneCurve.idealSubspaces`: the ideals of colength `l`.
* `SkeinStructure.PlaneCurve.orbitSeries`, `SkeinStructure.PlaneCurve.symSeries`: the series.
* `SkeinStructure.PlaneCurve.typeSeries`, `SkeinStructure.PlaneCurve.shrinkSeries`.
* `SkeinStructure.PlaneCurve.twistPoly`: `x ^ n f (x, y / x)`.
* `SkeinStructure.PlaneCurve.schurSeries`, `SkeinStructure.PlaneCurve.unknotEval`.
-/

open Set Module Polynomial
open SymmetricFunction (complete)

noncomputable section

namespace SkeinStructure.PlaneCurve

/-- Multiplication by `x` in the coordinates `x ^ j y ^ i`, `j < L`. -/
def mulX (L n : ℕ) : End ℂ (Fin L × Fin n → ℂ) :=
  LinearMap.pi fun p => if h : 0 < (p.1 : ℕ) then
    LinearMap.proj (⟨p.1 - 1, by have := p.1.isLt; omega⟩, p.2) else 0

/-- Multiplication by `y` modulo a monic `f` of degree `n`, in the same coordinates. -/
def mulY (f : Polynomial (PowerSeries ℂ)) (L n : ℕ) : End ℂ (Fin L × Fin n → ℂ) :=
  LinearMap.pi fun p =>
    (if h : 0 < (p.2 : ℕ) then LinearMap.proj (p.1, ⟨p.2 - 1, by have := p.2.isLt; omega⟩)
      else 0) -
      ∑ k : Fin L, if k ≤ p.1 then PowerSeries.coeff ((p.1 : ℕ) - k) (f.coeff p.2) •
        LinearMap.proj (k, (⟨n - 1, by have := p.2.isLt; omega⟩ : Fin n)) else 0

/-- The coefficient of `y ^ (n - 1)` at `x = 0`. -/
def topCoeff (L n : ℕ) : Dual ℂ (Fin L × Fin n → ℂ) :=
  if h : 0 < L ∧ 0 < n then LinearMap.proj (⟨0, h.1⟩, ⟨n - 1, by omega⟩) else 0

/-- The ideals of colength `l`, as subspaces modulo `x ^ (l + 1)`. -/
def idealSubspaces (f : Polynomial (PowerSeries ℂ)) (l : ℕ) :
    Set (Submodule ℂ (Fin (l + 1) × Fin f.natDegree → ℂ)) :=
  {W | W ≤ W.comap (mulX (l + 1) f.natDegree) ∧ W ≤ W.comap (mulY f (l + 1) f.natDegree) ∧
    finrank ℂ W + l = (l + 1) * f.natDegree}

/-- The subspace `x W` inside `W`. -/
def shifted (L n : ℕ) (W : Submodule ℂ (Fin L × Fin n → ℂ)) : Submodule ℂ W :=
  (W.map (mulX L n)).comap W.subtype

open scoped Classical in
/-- The value of `φ` on the ideal `W`: on the operator of `y` and the covector of the top
coefficient on `W / x W`, in a basis of this space. -/
def idealValue {A : Type*} [Zero A] (φ : ∀ d : ℕ, End ℂ (Fin d → ℂ) → Dual ℂ (Fin d → ℂ) → A)
    (f : Polynomial (PowerSeries ℂ)) (L : ℕ)
    (W : Submodule ℂ (Fin L × Fin f.natDegree → ℂ)) : A :=
  if h : (∀ v ∈ W, mulY f L f.natDegree v ∈ W) ∧
      shifted L f.natDegree W ≤
        LinearMap.ker ((topCoeff L f.natDegree).comp W.subtype) then
    if h' : shifted L f.natDegree W ≤
        (shifted L f.natDegree W).comap ((mulY f L f.natDegree).restrict h.1) then
      let e := (Module.finBasis ℂ (W ⧸ shifted L f.natDegree W)).equivFun
      φ _ (e.toLinearMap ∘ₗ Submodule.mapQ _ _ ((mulY f L f.natDegree).restrict h.1) h' ∘ₗ
          e.symm.toLinearMap)
        (((shifted L f.natDegree W).liftQ ((topCoeff L f.natDegree).comp W.subtype) h.2) ∘ₗ
          e.symm.toLinearMap)
    else 0
  else 0

/-- The sum over the ideals, colength by colength, of a function of the pairs `(I / x I, η)`. -/
def orbitSeries {A : Type*} [AddCommGroup A]
    (φ : ∀ d : ℕ, End ℂ (Fin d → ℂ) → Dual ℂ (Fin d → ℂ) → A)
    (f : Polynomial (PowerSeries ℂ)) : PowerSeries A :=
  PowerSeries.mk fun l => subspaceSum (idealSubspaces f l) (idealValue φ f (l + 1))

/-- The series of symmetric functions of a Weierstrass polynomial. -/
def symSeries (f : Polynomial (PowerSeries ℂ)) : PowerSeries (MvPolynomial ℕ ℤ) :=
  orbitSeries (fun _ a η => omega a η) f

/-- The series of the complete functions of the Jordan types of `y` on `I / x I`. -/
def typeSeries (f : Polynomial (PowerSeries ℂ)) : PowerSeries (MvPolynomial ℕ ℤ) :=
  orbitSeries (fun _ a _ => blockProd (fun k => complete ℤ k) a) f

/-- The substitution `X ↦ (1 - Q) X`: `h_k` goes to the sum of `h_(k - j) (-Q) ^ j e_j`. -/
def shrink : MvPolynomial ℕ ℤ →+* PowerSeries (MvPolynomial ℕ ℤ) :=
  MvPolynomial.eval₂Hom (Int.castRingHom _) fun m =>
    ∑ j ∈ Finset.range (m + 2), PowerSeries.C (complete ℤ ((m : ℤ) + 1 - j) * elementary j) *
      (-PowerSeries.X) ^ j

/-- The substitution `X ↦ (1 - Q) X` in a series. -/
def shrinkSeries (G : PowerSeries (MvPolynomial ℕ ℤ)) : PowerSeries (MvPolynomial ℕ ℤ) :=
  PowerSeries.mk fun l => ∑ j ∈ Finset.range (l + 1),
    PowerSeries.coeff (l - j) (shrink (PowerSeries.coeff j G))

/-- The polynomial `x ^ n f (x, y / x)`, with the roots multiplied by `x`. -/
def twistPoly (f : Polynomial (PowerSeries ℂ)) : Polynomial (PowerSeries ℂ) :=
  f.scaleRoots PowerSeries.X

/-- The coefficient of one Schur function, degree by degree. -/
def schurSeries (μ : YoungDiagram) (G : PowerSeries (MvPolynomial ℕ ℤ)) : PowerSeries ℤ :=
  PowerSeries.mk fun l => (SymmetricFunction.schurBasis ℤ).repr (PowerSeries.coeff l G) μ

/-- The specialisation at the alphabet `(1 - A) / (1 - Q)`, taking `h_k` to the product of
`(1 - A Q ^ i) / (1 - Q ^ (i + 1))` over `i < k`. -/
def unknotEval : MvPolynomial ℕ ℤ →+* PowerSeries (Polynomial ℤ) :=
  MvPolynomial.eval₂Hom (Int.castRingHom _) fun m =>
    ∏ i ∈ Finset.range (m + 1),
      (1 - PowerSeries.C Polynomial.X * PowerSeries.X ^ i) *
        PowerSeries.invOfUnit (1 - PowerSeries.X ^ (i + 1)) 1

/-- The specialised series, `PowerSeries.X` standing for `Q`. -/
def evalSeries (G : PowerSeries (MvPolynomial ℕ ℤ)) : PowerSeries (Polynomial ℤ) :=
  PowerSeries.mk fun l => ∑ j ∈ Finset.range (l + 1),
    PowerSeries.coeff (l - j) (unknotEval (PowerSeries.coeff j G))

end SkeinStructure.PlaneCurve

end
