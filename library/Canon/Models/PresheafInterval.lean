/-
The arrow from the empty space to the point, as a functor on the interval and on its opposite.
-/
import Canon.Lemmas.InfinityCat.PresheafValues
import Canon.Models.FinalPoint.Empty

/-!
# Two functors on the interval with values in spaces

The arrow `∅ ⟶ Δ⁰` of the ∞-category `S = SSet.kanComplexNerve` of spaces is a functor on the
interval `Δ¹` (`SSet.emptyToPointArrow`), with value the empty Kan complex at the vertex `0`
and the point at the vertex `1`. Carried along the reversal `(Δ¹)ᵒᵖ ≅ Δ¹` it is a functor on
`(Δ¹)ᵒᵖ` (`SSet.pointOverZero`), with value the point at the vertex `0` and the empty Kan
complex at the vertex `1`. The two tell covariant functors on `Δ¹` from presheaves on `Δ¹`.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Limits

noncomputable section

namespace SSet

/-- The arrow `∅ ⟶ Δ⁰` of `S`, as a functor on the interval `Δ¹`: its value at the vertex `0`
is the empty Kan complex and its value at the vertex `1` is the point. -/
def emptyToPointArrow : ((ihom (Δ[1] : SSet.{u + 1})).obj kanComplexNerve.{u}) _⦋0⦌ :=
  diagramVertex (yonedaEquiv.symm (edgeToPt emptyV.{u}))

/-- The value of the arrow `∅ ⟶ Δ⁰` at the vertex `0` has no vertex. -/
theorem isEmpty_kanValueAt_emptyToPointArrow_zero :
    IsEmpty ((kanValueAt emptyToPointArrow.{u} (stdSimplex.obj₀Equiv.symm 0)) _⦋0⦌) := by
  rw [emptyToPointArrow, kanValueAt_diagramVertex]
  exact inferInstanceAs (IsEmpty PEmpty)

/-- The value of the arrow `∅ ⟶ Δ⁰` at the vertex `1` has a vertex. -/
theorem nonempty_kanValueAt_emptyToPointArrow_one :
    Nonempty ((kanValueAt emptyToPointArrow.{u} (stdSimplex.obj₀Equiv.symm 1)) _⦋0⦌) := by
  rw [emptyToPointArrow, kanValueAt_diagramVertex]
  exact ⟨(stdSimplex.obj₀Equiv.symm 0 : (Δ[0] : SSet.{u}) _⦋0⦌)⟩

/-- The functor on `(Δ¹)ᵒᵖ` with value the point at the vertex `0` and the empty Kan complex at
the vertex `1`, its restriction map along the edge `0 ⟶ 1` being the map `∅ ⟶ Δ⁰`: on objects,
the presheaf on `Δ¹` represented by the vertex `0`, since `Δ¹` has one edge `0 ⟶ 0` and no edge
`1 ⟶ 0`. -/
def pointOverZero : ((ihom (Δ[1] : SSet.{u + 1}).op).obj kanComplexNerve.{u}) _⦋0⦌ :=
  diagramVertex ((stdSimplexOpIso.{u + 1} 1).hom ≫ yonedaEquiv.symm (edgeToPt emptyV.{u}))

/-- The value of `pointOverZero` at the vertex `0` has a vertex. -/
theorem nonempty_kanValueAt_pointOverZero_zero :
    Nonempty ((kanValueAt pointOverZero.{u}
      (opObjEquiv.symm (stdSimplex.obj₀Equiv.symm 0))) _⦋0⦌) := by
  rw [pointOverZero, kanValueAt_diagramVertex]
  change Nonempty ((((yonedaEquiv.symm (edgeToPt emptyV.{u})).app _
    ((stdSimplexOpIso.{u + 1} 1).hom.app _
      (opObjEquiv.symm (stdSimplex.obj₀Equiv.symm 0)))).obj ⟨⟨0⟩⟩).obj _⦋0⦌)
  rw [stdSimplexOpIso_hom_vertex]
  exact ⟨(stdSimplex.obj₀Equiv.symm 0 : (Δ[0] : SSet.{u}) _⦋0⦌)⟩

/-- The value of `pointOverZero` at the vertex `1` has no vertex. -/
theorem isEmpty_kanValueAt_pointOverZero_one :
    IsEmpty ((kanValueAt pointOverZero.{u}
      (opObjEquiv.symm (stdSimplex.obj₀Equiv.symm 1))) _⦋0⦌) := by
  rw [pointOverZero, kanValueAt_diagramVertex]
  change IsEmpty ((((yonedaEquiv.symm (edgeToPt emptyV.{u})).app _
    ((stdSimplexOpIso.{u + 1} 1).hom.app _
      (opObjEquiv.symm (stdSimplex.obj₀Equiv.symm 1)))).obj ⟨⟨0⟩⟩).obj _⦋0⦌)
  rw [stdSimplexOpIso_hom_vertex]
  exact inferInstanceAs (IsEmpty PEmpty)

end SSet
