import Canon.Models.FinalPoint.Vertex

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Limits
  SimplicialCategory

noncomputable section

namespace SSet

/-- The degenerate edge `id_{Δ⁰}`, a vertex of `S^{Δ¹}`. -/
def idPt : ((ihom Δ[1]).obj Spc.{u}) _⦋0⦌ :=
  diagramVertex (const pt.{u} : Δ[1] ⟶ Spc.{u})

/-- A map `⦋0⦌ ⟶ ⦋0⦌` is the identity. -/
theorem simplex_zero_hom_eq_id (f : ⦋0⦌ ⟶ ⦋0⦌) : f = 𝟙 _ :=
  SimplexCategory.isTerminalZero.hom_ext _ _

/-- Both ends of `id_{Δ⁰}` are `Δ⁰`: `evalAt ∘ diagramVertex ∘ const = pt`. -/
theorem evalAt_idPt (k : Δ[1] _⦋0⦌) : (evalAt Spc.{u} k).app _ idPt.{u} = pt.{u} := by
  unfold idPt diagramVertex
  rw [← yonedaEquiv_comp]
  unfold evalAt
  rw [curry_evAt, lift_fst_assoc, comp_const, yonedaEquiv_const]

end SSet
