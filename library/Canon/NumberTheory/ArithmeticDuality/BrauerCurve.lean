import Canon.Algebra.Central.Brauer
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.FieldTheory.SeparableDegree
import Mathlib.RingTheory.DedekindDomain.AdicValuation

universe u

open CategoryTheory

noncomputable section

namespace AlgebraicGeometry.Scheme

/-- The *Brauer group* `Br(Y)` of a curve `Y` with function field `F = k(Y)`: the kernel of
`Br(F) → ∏_{v ∈ Y⁰} Br(F_v)` (the source's kernel of `Br(F) → ⊕_{v ∈ Y⁰} Br(F_v)` in its
setting, where every class is split at almost all `v`), i.e. the classes of central simple
`F`-algebras `A` with `F_v ⊗_F A` split for every closed point `v`, `F_v` the completion of `F` at
the discrete valuation of `𝒪_{Y,v}`. Defined for integral `Y` all of whose local rings at closed
points are discrete valuation rings (hypothesis `hY`); in the source `Y` is a curve over a
quasi-finite field.
The set is the Brauer group of `Y` (`H²_ét(Y, 𝔾_m)` for regular `Y`) only when `Br(κ(v)) = 0` at
every closed point `v`, e.g. over a quasi-finite field. Otherwise it is the strictly smaller set of
classes split at every completion: on `𝔸¹_ℝ` the constant class `(−1,−1)` lies in `Br(𝔸¹_ℝ)` but
is not split by `ℝ((t))` at `v = (t)`.
See more: milne-adt, §A, unnumbered, prose before Proposition A.12.
Catalogue: nt-def-brauer-group-of-a-curve. -/
def curveBrauerGroup (Y : Scheme.{u}) [IsIntegral Y]
    (hY : ∀ v : Y, IsClosed ({v} : Set Y) → IsDiscreteValuationRing (Y.presheaf.stalk v)) :
    Set (BrauerGroup.{u, u} Y.functionField) :=
  ⋂ (v : Y) (hv : IsClosed ({v} : Set Y)),
    letI := hY v hv
    BrauerGroup.relative Y.functionField
      ((⟨IsLocalRing.maximalIdeal _, inferInstance, IsDiscreteValuationRing.not_a_field _⟩ :
        IsDedekindDomain.HeightOneSpectrum (Y.presheaf.stalk v)).adicCompletion Y.functionField)

variable {X Y : Scheme.{u}}

/-- The *separable degree* of a morphism `f : X ⟶ Y` at `x ∈ X`: the separable degree
`[κ(x) : κ(f x)]_s` of the residue field extension, `0` if it is not finite. At the generic point
of a curve `C` and for a nonconstant morphism `α : C ⟶ C'` of curves, it is the separable degree
of `k(C) / α^* k(C')`, the number of points in a general fibre of `C(k) → C'(k)` when `k` is
algebraically closed.
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), §10.
See more: Poonen, Lectures on rational points on curves (2006), Definition 2.1.4.
Catalogue: nt-def-degree-of-a-morphism-of-curves. -/
def Hom.residueSepDegree (f : X ⟶ Y) (x : X) : ℕ :=
  letI := (f.residueFieldMap x).hom.toAlgebra
  Field.finSepDegree (Y.residueField (f x)) (X.residueField x)

/-- A morphism `α : X ⟶ Y` of irreducible schemes (curves, in the usual setting) is *separable* if it
is nonconstant, i.e. maps the generic point of `X` to that of `Y`, and the function field
extension `k(X) / α^* k(Y)`, read as `κ(η_X) / κ(α η_X)`, is separable.
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), §10.
See more: Poonen, Lectures on rational points on curves, Definition 2.1.4; Debarre, Rational curves on
algebraic varieties (GAeL), Definition 2.1.
Catalogue: nt-def-degree-of-a-morphism-of-curves. -/
def Hom.IsGenericallySeparable [IrreducibleSpace X] [IrreducibleSpace Y] (f : X ⟶ Y) : Prop :=
  f (genericPoint X) = genericPoint Y ∧
    letI := (f.residueFieldMap (genericPoint X)).hom.toAlgebra
    Algebra.IsSeparable (Y.residueField (f (genericPoint X))) (X.residueField (genericPoint X))

/-- A morphism `α : X ⟶ Y` of irreducible schemes (curves, in the usual setting) is *purely
inseparable* if it is nonconstant, i.e. maps the generic point of `X` to that of `Y`, and the
function field extension `k(X) / α^* k(Y)`, read as `κ(η_X) / κ(α η_X)`, is purely inseparable.
The Frobenius morphism of a curve in characteristic `p` is the basic example.
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), §10.
See more: Poonen, Lectures on rational points on curves, Definition 2.1.4; Debarre, Rational curves on
algebraic varieties (GAeL), Definition 2.1.
Catalogue: nt-def-degree-of-a-morphism-of-curves. -/
def Hom.IsGenericallyPurelyInseparable [IrreducibleSpace X] [IrreducibleSpace Y] (f : X ⟶ Y) :
    Prop :=
  f (genericPoint X) = genericPoint Y ∧
    letI := (f.residueFieldMap (genericPoint X)).hom.toAlgebra
    IsPurelyInseparable (Y.residueField (f (genericPoint X))) (X.residueField (genericPoint X))

end AlgebraicGeometry.Scheme
