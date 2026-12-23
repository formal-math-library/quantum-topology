import Canon.NumberTheory.FunctionField.LocalField
import Canon.NumberTheory.GlobalField.Adele
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Group.AddChar
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.GroupTheory.DoubleCoset
import Mathlib.GroupTheory.Index
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.Trace.Defs

universe u

open CategoryTheory IsLocalRing

noncomputable section

namespace FunctionField

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- The normalised absolute value on `K_x`: `|a|_x = [aO_x : aO_x ∩ O_x] / [O_x : O_x ∩ aO_x]`,
the factor by which multiplication by `a` scales a Haar measure; it is `q_x^{-n}` on `π_x^n O_x^×`
and `0` at `a = 0` or when `k_x` is infinite (an infinite index counts `0`).
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §2.2.1, equation (2.1).
Catalogue: rt-con-idelic-norm-character. -/
def Place.normalizedAbs (x : Place k F) (a : x.Completion) : ℚ :=
  (x.integers.toAddSubgroup.relIndex (x.integers.toAddSubgroup.map (AddMonoidHom.mulLeft a)) : ℚ) /
    ((x.integers.toAddSubgroup.map (AddMonoidHom.mulLeft a)).relIndex x.integers.toAddSubgroup : ℚ)

variable (k F) in
/-- The idelic norm `|a| = ∏_x |a_x|_x` of an idele `a ∈ A^×`, so that `|π_x| = q_x^{-1}`; rational
valued (compose with `ℚ → k` for a coefficient field `k` of characteristic zero).
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §2.2.1, equation (2.1).
Catalogue: rt-con-idelic-norm-character. -/
def idelicNorm (a : (AdeleRing k F)ˣ) : ℚ :=
  ∏ᶠ x : Place k F, x.normalizedAbs ((a : AdeleRing k F) x)

end FunctionField

namespace AlgebraicGeometry.Scheme

/-- A geometric point `x̄ : Spec Ω → X` in Deligne's sense: `Ω` an algebraically closed field (in
the universe of `X`). The separably closed variant is `Scheme.GeometricPoint`.
See more: Deligne, La conjecture de Weil II, (0.3).
Catalogue: rt-def-geometric-point. -/
structure AlgClosedGeometricPoint (X : Scheme.{u}) : Type (u + 1) where
  /-- The algebraically closed field `Ω = k(x̄)`. -/
  field : Type u
  /-- The field structure on `Ω`. -/
  [instField : Field field]
  /-- `Ω` is algebraically closed. -/
  [isAlgClosed : IsAlgClosed field]
  /-- The morphism `x̄ : Spec Ω → X`. -/
  hom : Spec (.of field) ⟶ X

attribute [instance] AlgClosedGeometricPoint.instField AlgClosedGeometricPoint.isAlgClosed

namespace AlgClosedGeometricPoint

variable {X : Scheme.{u}}

/-- `x̄` is localised at `x ∈ X`: `x` is the image of `x̄`.
See more: Deligne, La conjecture de Weil II, (0.3).
Catalogue: rt-def-geometric-point. -/
def IsLocalizedAt (g : X.AlgClosedGeometricPoint) (x : X) : Prop :=
  (SpecToEquivOfField g.field X g.hom).1 = x

/-- `x̄` is algebraic: `k(x̄)` is algebraic (equivalently integral) over the residue field `k(x)`
of its image, through the embedding `k(x) → k(x̄)` induced by `x̄`.
See more: Deligne, La conjecture de Weil II, (0.3).
Catalogue: rt-def-geometric-point. -/
def IsAlgebraic (g : X.AlgClosedGeometricPoint) : Prop :=
  (SpecToEquivOfField g.field X g.hom).2.hom.IsIntegral

/-- The algebraic geometric point attached to `x̄`: replace `k(x̄)` by the algebraic closure of
`k(x)` inside `k(x̄)`.
See more: Deligne, La conjecture de Weil II, (0.3).
Catalogue: rt-def-geometric-point. -/
def toAlgebraic (g : X.AlgClosedGeometricPoint) : X.AlgClosedGeometricPoint :=
  letI := (SpecToEquivOfField g.field X g.hom).2.hom.toAlgebra
  { field := algebraicClosure (X.residueField (SpecToEquivOfField g.field X g.hom).1) g.field
    isAlgClosed := IsAlgClosure.isAlgClosed (X.residueField (SpecToEquivOfField g.field X g.hom).1)
    hom := (SpecToEquivOfField _ X).symm ⟨(SpecToEquivOfField g.field X g.hom).1,
      CommRingCat.ofHom (algebraMap (X.residueField (SpecToEquivOfField g.field X g.hom).1)
        (algebraicClosure (X.residueField (SpecToEquivOfField g.field X g.hom).1) g.field))⟩ }

end AlgClosedGeometricPoint

/-- The (geometric) Frobenius relative to a point `z : Spec k → X` with `k` finite, lying over `y`:
`f_z = f_y^n`, `n = [k : k(y)]`, where `f_y ∈ Gal(k(y)‾/k(y))` is the inverse of `a ↦ a^{|k(y)|}`.
See more: Deligne, La conjecture de Weil II, (1.1.8), p. 151.
Catalogue: rt-def-frobenius-relative-point-z-lying-closed-point-y. -/
def frobeniusRelative {X : Scheme.{u}} {k : Type u} [Field k] [Finite k]
    (z : Spec (.of k) ⟶ X) :
    AlgebraicClosure (X.residueField (SpecToEquivOfField k X z).1) ≃ₐ[X.residueField
      (SpecToEquivOfField k X z).1]
      AlgebraicClosure (X.residueField (SpecToEquivOfField k X z).1) :=
  letI : Algebra (X.residueField _) k := (SpecToEquivOfField k X z).2.hom.toAlgebra
  haveI : Finite (X.residueField _) :=
    Finite.of_injective _ (SpecToEquivOfField k X z).2.hom.injective
  letI := Fintype.ofFinite (X.residueField (SpecToEquivOfField k X z).1)
  (FiniteField.frobeniusAlgEquivOfAlgebraic _ _)⁻¹ ^
    Module.finrank (X.residueField (SpecToEquivOfField k X z).1) k

end AlgebraicGeometry.Scheme

namespace CategoryTheory.Functor

variable {F : Type u} [Field F] (G : CommAlgCat.{u} F ⥤ GrpCat.{u}) (A : Type u) [CommRing A]
  [Algebra F A]

/-- The subgroup `G(F) ⊂ G(A)` of a group functor `G` on `F`-algebras: the image of `G(F → A)`.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §2.2.1, unnumbered.
Catalogue: rt-con-adelic-quotient-g-g. -/
def principalSubgroup : Subgroup (G.obj (CommAlgCat.of F A)) :=
  (G.map (CommAlgCat.ofHom (Algebra.ofId F A))).hom.range

/-- The adelic quotient `[G] = G(F)\G(A)`: right cosets `G(F) g`, for `A` the adeles of `F`.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §2.2.1, unnumbered.
Catalogue: rt-con-adelic-quotient-g-g. -/
def adelicQuotient : Type u :=
  _root_.Quotient (QuotientGroup.rightRel (G.principalSubgroup A))

variable {k : Type u} [Field k] (H : CommAlgCat.{u} k ⥤ GrpCat.{u}) {K O : Type u} [CommRing K]
  [Algebra k K] [CommRing O] [Algebra k O] [Algebra k A]

/-- The automorphic space `G(A)/G(K)` (left cosets `g G(K)`, acted on by left translations by
`G(A)`), for `ι : K → A` the diagonal embedding of the function field in its adeles.
See more: Gaitsgory, Recent progress in geometric Langlands theory, §2.1.1, unnumbered.
Catalogue: rt-def-automorphic-space-g-g. -/
def automorphicSpace (ι : K →ₐ[k] A) : Type u :=
  H.obj (CommAlgCat.of k A) ⧸ (H.map (CommAlgCat.ofHom ι)).hom.range

/-- The unramified automorphic space `G(O)\G(A)/G(K)` (as a set of double cosets), for
`j : O → A` the inclusion of the integral adeles.
See more: Gaitsgory, Recent progress in geometric Langlands theory, §2.1.1, unnumbered.
Catalogue: rt-def-automorphic-space-g-g. -/
def unramifiedAutomorphicSpace (j : O →ₐ[k] A) (ι : K →ₐ[k] A) : Type u :=
  DoubleCoset.Quotient ((H.map (CommAlgCat.ofHom j)).hom.range : Set (H.obj (CommAlgCat.of k A)))
    ((H.map (CommAlgCat.ofHom ι)).hom.range)

end CategoryTheory.Functor

namespace LaurentSeries

variable {𝔽 κ R : Type*} [Field 𝔽] [Field κ] [Algebra 𝔽 κ] [Module.Finite 𝔽 κ] [CommMonoid R]

/-- The additive character `ψ_{ω}(a) = ψ̄(Tr_{κ/𝔽}(Res(a ω)))` of `κ((t))` attached to the
differential `ω = g dt` and a character `ψ̄` of `𝔽`; `Res` is the coefficient of `t^{-1}`.
See more: Laumon, Transformation de Fourier, constantes d'équations fonctionnelles et conjecture
de Weil, Remarque (3.1.3.6).
Catalogue: rt-def-additive-character-associated-differential. -/
def residueAddChar (ψ : AddChar 𝔽 R) (g : LaurentSeries κ) : AddChar (LaurentSeries κ) R :=
  ψ.compAddMonoidHom ((Algebra.trace 𝔽 κ).toAddMonoidHom.comp
    ((HahnSeries.coeff.addMonoidHom (-1 : ℤ)).comp (AddMonoidHom.mulRight g)))

end LaurentSeries

end
