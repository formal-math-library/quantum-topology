import Canon.RepresentationTheory.Categorification.KLR.KlrParabolic

noncomputable section

namespace KlrOneVertexZero

open QuiverHecke SimpleGraph

/-- The graph with one vertex and no edge.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §1,
pdf p. 2 (a graph without loops and multiple edges).
-/
abbrev G₁ : SimpleGraph (Fin 1) := ⊥

/-- The hull on no strands over `ℚ`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
Proposition 3.3 (proof), pdf p. 36 (`R(∅)`).
-/
abbrev R0 : Type := G₁.KlrHull ℚ (0 : Fin 1 →₀ ℕ).degree

/-- On no strands every generator has degree `0`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.5,
pdf p. 25 (degrees).
-/
theorem klrDegree_zero (g : Gen (Fin 1) (0 : Fin 1 →₀ ℕ).degree) : G₁.klrDegree g = 0 := by
  cases g with
  | idem i => rfl
  | dot a _ => exact a.elim0
  | cross c _ => exact c.elim0

/-- `R(∅)` lies in degree `0`: its part of degree `e ≠ 0` is zero.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.5,
pdf p. 25 (degrees).
-/
theorem klrGradedPart_eq_bot {e : ℤ} (he : e ≠ 0) :
    G₁.klrGradedPart ℚ (0 : Fin 1 →₀ ℕ).degree e = ⊥ := by
  refine (Submodule.span_eq_bot).2 ?_
  rintro x ⟨l, hl, rfl⟩
  exfalso
  refine he (hl.symm.trans (List.sum_eq_zero fun y hy => ?_))
  obtain ⟨g, -, rfl⟩ := List.mem_map.1 hy
  exact klrDegree_zero g

end KlrOneVertexZero
