import Canon.NumberTheory.EllipticCurve.Endomorphism
import Canon.AlgebraicGeometry.Curve.Correspondence.Jacobian

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj

noncomputable section

namespace AlgebraicGeometry

variable {k : Type u} [Field k]

namespace Scheme.JacobianModel

variable {X : Scheme.{u}} [X.Over (Spec (.of k))] [CompactSpace X] [IsIntegral X]
  [IsLocallyNoetherian X] (M : Scheme.JacobianModel k X)

/-- `ρ : End(J) → End(Tgt_0(J))`, `α ↦ dα`.
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p. 115.
See more: Poonen, Lectures on rational points on curves (2006), §4.1.6, items (1) and (3).
Catalogue: nt-con-tangent-space-representation-of-end-j. -/
abbrev tangentRep (α : M.J ⟶ M.J) [IsMonHom α] : tangentSpace M.J →* tangentSpace M.J :=
  AlgebraicGeometry.tangentRep α

/-- `ρ_ℓ : End(J) → End(T_ℓ J)`, `T_ℓ J = lim_n J[ℓⁿ](k̄)`.
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p. 115.
See more: Poonen, Lectures on rational points on curves (2006), §4.1.6, items (1) and (3).
Catalogue: nt-con-tate-module-of-an-abelian-variety. -/
abbrev tateRep [IsCommMonObj M.J] (ℓ : ℕ) (α : M.J ⟶ M.J) [IsMonHom α] :
    tateModule M.J ℓ →* tateModule M.J ℓ :=
  AlgebraicGeometry.tateRep ℓ α

end Scheme.JacobianModel

/-- `ρ_B : End(J) → End(H_1(J(ℂ), ℤ))` for the Jacobian of a complex curve.
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p. 116.
See more: Ribet and Stein, Modular Forms, Hecke Operators, and Modular Abelian Varieties (2003),
§9.2.1; §8.3.
Catalogue: nt-con-betti-singular-homology-representation-of-end-j. -/
abbrev Scheme.JacobianModel.bettiRep {X : Scheme.{0}} [X.Over (Spec (.of ℂ))] [CompactSpace X]
    [IsIntegral X] [IsLocallyNoetherian X] (M : Scheme.JacobianModel ℂ X) (α : M.J ⟶ M.J) :
    bettiHomology M.J ⟶ bettiHomology M.J :=
  AlgebraicGeometry.bettiRep α

/-- `aj_* : H_1(X(ℂ), ℤ) → H_1(J(ℂ), ℤ)`, induced by the Abel–Jacobi map `aj : X → J`; through it
`ρ_B` on `H_1(J(ℂ), ℤ)` is the usual representation on `H_1(C, ℤ)` (`aj_*` is an isomorphism).
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p. 116.
See more: Darmon, Diamond and Taylor, Fermat's Last Theorem; McMullen, Riemann Surfaces (Math 213b
course notes).
Catalogue: nt-con-betti-singular-homology-representation-of-end-j. -/
def Scheme.JacobianModel.abelJacobiHomology {X : Scheme.{0}} [X.Over (Spec (.of ℂ))]
    [CompactSpace X] [IsIntegral X] [IsLocallyNoetherian X] (M : Scheme.JacobianModel ℂ X) :
    bettiHomology (X.asOver (Spec (.of ℂ))) ⟶ bettiHomology M.J :=
  ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).map
    (TopCat.ofHom (AnalyticPoints.map M.abelJacobi))

end AlgebraicGeometry
