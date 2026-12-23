/-
Decorated cobordisms of coloured ribbon graphs in cobordisms with empty incoming base.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Dual.Drawing.Graph
import Canon.Lemmas.ShortProofs.SurgeryHQFT.Bridge.Proofs.Ribbons

/-!
# The decorated cobordism of a coloured ribbon graph

A cobordism with empty incoming base and a ribbon graph of thickened pieces coloured by a
monoidal category gives a decorated cobordism from the empty surface, for every Lagrangian
subspace of the outgoing base and every weight.

## Main definitions

* `ShortProofs.SurgeryHQFT.GraphColours.decorated`: into the outgoing base.
* `ShortProofs.SurgeryHQFT.GraphColours.closed`: into the empty surface, when both bases are empty.
-/

open Set CategoryTheory MonoidalCategory FieldTheoryResults.SurgeryHQFT RibbonGraphB DGGPR
open AlgebraicTopology DefectTQFT DefectTQFT.SurgeryHQFT HQFT

noncomputable section

universe v' v u

namespace ShortProofs.SurgeryHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {V : XCobordism.{0} X x 2}
  {Γ : RibbonGraph V.toCobordism} {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [RightRigidCategory A] (γ : GraphColours Γ A)

/-- The decorated cobordism of a coloured graph for the outlet `O`. -/
def GraphColours.toDecorated {F : BordismB.ClosedOrientedManifold 2} (O : Outlet V F)
    (L : Submodule ℝ (singularCohomologyB ℝ F.carrier ℝ 1)) (hL : F.IsLagrangianB L) (n : ℤ) :
    DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface A) (DecoratedSurface.ofExtended ⟨F, L, hL⟩) :=
  ⟨O.bordism, (γ.ribbons O L hL).exists_cobordismGraph.choose, n⟩

/-- The figure of the decorated cobordism is that of the coloured graph. -/
theorem GraphColours.figure_toDecorated {F : BordismB.ClosedOrientedManifold 2} (O : Outlet V F)
    (L : Submodule ℝ (singularCohomologyB ℝ F.carrier ℝ 1)) (hL : F.IsLagrangianB L) (n : ℤ) :
    (γ.toDecorated O L hL n).graph.figure = γ.figure :=
  (γ.ribbons O L hL).exists_cobordismGraph.choose_spec.1.trans (γ.figure_ribbons O L hL)

/-- The points of the graph of the decorated cobordism are those of the graph. -/
theorem GraphColours.support_toDecorated {F : BordismB.ClosedOrientedManifold 2} (O : Outlet V F)
    (L : Submodule ℝ (singularCohomologyB ℝ F.carrier ℝ 1)) (hL : F.IsLagrangianB L) (n : ℤ) :
    (γ.toDecorated O L hL n).graph.support = Γ.support :=
  (γ.ribbons O L hL).exists_cobordismGraph.choose_spec.2.trans (γ.points_ribbons O L hL)

variable [IsEmpty V.base₀.M]

/-- The decorated cobordism from the empty surface to the outgoing base with the Lagrangian
subspace `L`, of weight `n`. -/
def GraphColours.decorated (L : Submodule ℝ (singularCohomologyB ℝ V.base₁.M ℝ 1))
    (hL : (toClosedSurface V.xBase₁).IsLagrangianB L) (n : ℤ) :
    DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface A)
      (DecoratedSurface.ofExtended ⟨toClosedSurface V.xBase₁, L, hL⟩) :=
  γ.toDecorated (baseOutlet V) L hL n

/-- A coloured graph in a cobordism between empty bases as a decorated cobordism of the empty
surface to itself, of weight `n`. -/
def GraphColours.closed [IsEmpty V.base₁.M] (n : ℤ) :
    DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface A) DecoratedSurface.empty :=
  γ.toDecorated (emptyOutlet V) BordismB.ExtendedSurface.empty.lagrangian
    BordismB.ExtendedSurface.empty.isLagrangian n

/-- Its figure is that of the coloured graph. -/
theorem GraphColours.figure_closed [IsEmpty V.base₁.M] (n : ℤ) :
    (γ.closed n).graph.figure = γ.figure :=
  γ.figure_toDecorated _ _ _ n

end ShortProofs.SurgeryHQFT

end
