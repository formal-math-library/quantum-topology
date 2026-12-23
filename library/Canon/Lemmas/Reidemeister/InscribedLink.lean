/-
The Gauss data of a link with regular vertical projection are read off its inscribed polygons.
-/
import Canon.Lemmas.Diagram.PlaneCrossings
import Canon.Lemmas.Reidemeister.Inscribed

/-!
# Gauss data of the polygons inscribed in a link

A parametrized link in `ℝ³` whose vertical projection is a plane diagram has a projection in
general position in the sense of `Reidemeister.IsGeneric`
(`Reidemeister.isGeneric_of_isProjectionOf`).  Hence signed Gauss data read off the link are read
off the polygons inscribed in it on every fine grid with a suitable offset
(`Reidemeister.GaussReadOff.exists_interp_link`).
-/

open scoped Manifold
open Diagram (planeDet vertProj)

namespace Reidemeister

variable {n : ℕ}

/-- The curves of a plane diagram are in general position. -/
theorem isGeneric_planeDiagram (D : Diagram.PlaneDiagram n) :
    IsGeneric (2 * Real.pi) fun i => D i where
  period_pos := by positivity
  contDiff i := (D.contDiff i).of_le (by exact_mod_cast le_top)
  periodic := D.periodic
  deriv_ne_zero := D.deriv_ne_zero
  transversal i j s t h := Diagram.planeDet_ne_zero_of_linearIndependent (D.transversal h.1 h.2)
  no_triple _ _ _ _ _ _ h h' := D.no_triple h h'

/-- The vertical projection of a link that projects to a plane diagram is in general
position. -/
theorem isGeneric_of_isProjectionOf {D : Diagram.PlaneDiagram n}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hD : D.IsProjectionOf L) : IsGeneric (2 * Real.pi) fun i t => vertProj (L i t) := by
  have e : (fun i t => vertProj (L i t)) = fun i => D i := by
    funext i t
    exact (hD.1 i t).symm
  rw [e]
  exact isGeneric_planeDiagram D

/-- **Gauss data of the polygons inscribed in a link.**  Let signed Gauss data with finitely many
crossings be read off a link in `ℝ³` whose vertical projection is a plane diagram.  For every
large `m` there are an offset `a₀` and `δ > 0` such that for every offset `a` within `δ` of `a₀`
the same data are read off the polygons inscribed in the link on the grid `a + (2π / m) ℤ`,
through passages that lie on the same circles as those of the link and at no grid parameter. -/
theorem GaussReadOff.exists_interp_link {D : Diagram.PlaneDiagram n}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hD : D.IsProjectionOf L) {C : Type*} [Finite C] {pt : C → Bool → Fin n × ℝ}
    {sgn : C → Bool} {nxt : C × Bool → C × Bool} {loops : ℕ}
    (h : GaussReadOff (fun _ => 2 * Real.pi) (fun i => L i) pt sgn nxt loops) :
    ∃ N : ℕ, ∀ m : ℕ, N ≤ m → ∃ a₀ δ : ℝ, 0 < δ ∧ ∀ a, |a - a₀| ≤ δ →
      ∃ pt' : C → Bool → Fin n × ℝ,
        GaussReadOff (fun _ => 2 * Real.pi) (fun i => interp (2 * Real.pi / m) a (L i)) pt' sgn
          nxt loops ∧
        (∀ c b, (pt' c b).1 = (pt c b).1) ∧
        (∀ c b (k : ℤ), (pt' c b).2 ≠ a + k * (2 * Real.pi / m)) :=
  h.exists_interp_offset (fun i => (L.contDiff i).of_le (by exact_mod_cast le_top)) L.periodic
    (isGeneric_of_isProjectionOf hD)

end Reidemeister
