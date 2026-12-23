/-
The Euler characteristic of the hat knot Floer homology of a grid diagram and the Alexander–Conway
polynomial of its link.
-/
import Canon.Lemmas.Burau.Rep
import Canon.Lemmas.Diagram.PresentsComponents
import Canon.Lemmas.Grid.BraidWordParity
import Canon.Lemmas.Grid.ConwayBraidWord
import Canon.Lemmas.Grid.StateSumAlexander
import Canon.Lemmas.KnotFloer.EulerAlgebra
import Canon.Lemmas.KnotFloer.EulerCharacteristic

/-!
# The Euler characteristic of combinatorial hat knot Floer homology

Let the grid diagram `G` present the oriented link `L` with `l ≥ 1` components.  The groups
`HFK-hat_d(L, i)` that `G` gives (`KnotFloer.hatHomology`) have the graded Euler characteristic
`∑ (-1) ^ (d + (l - 1) / 2) * rank HFK-hat_d(L, i) * T ^ i`, the sum being over the integers `i` and
the numbers `d` in `(l - 1) / 2 + ℤ`.  It is `(T^(-1/2) - T^(1/2)) ^ (l - 1) * Δ_L(T)`, where `Δ_L`
is the Alexander–Conway polynomial of the link.

## Main statement

* `Supplements.KnotFloer.mapDomain_gradedEulerChar_hatHomology`: this formula, for every oriented
  link with at least one component, every grid diagram and every planar diagram of it.
-/

open scoped Manifold

open LaurentPolynomial KnotFloer

namespace Supplements.KnotFloer

/-- **The Euler characteristic of hat knot Floer homology.**  Let the grid diagram `G` and the
oriented planar diagram `(D, o)` present the same oriented link `L` with `l ≥ 1` components.  The
graded Euler characteristic of the groups `HFK-hat_d(L, i)` of `G`, in which the group of Maslov
grading `d = e - (l - 1) / 2` counts with the sign `(-1) ^ e`, is
`(T^(-1/2) - T^(1/2)) ^ (l - 1) * Δ_L(T)`, written in the variable `t = T^(1/2)`: all exponents of
the left side are doubled. -/
theorem mapDomain_gradedEulerChar_hatHomology {l n : ℕ} (hl : 1 ≤ l)
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l} {G : Grid.Diagram n}
    (hG : G.Presents L) (S : Grid.SignAssignment n)
    (u : {u : G.Component → Fin n // ∀ c, G.comp (u c) = c}) {D : Diagram.PD} {o : D.Orientation}
    (hD : D.IsDiagramOfSphere o L) :
    AddMonoidAlgebra.mapDomain (fun i : ℤ => 2 * i) (Module.gradedEulerChar ℤ fun e i : ℤ =>
        hatHomology G S u ((e : ℚ) - ((l : ℚ) - 1) / 2) i) =
      (T (-1) - T 1 : ℤ[T;T⁻¹]) ^ (l - 1) * LinkPoly.symmetrizedAlexander D o := by
  have hcard : Fintype.card G.Component = l := hG.card_eq
  have hln : l ≤ n := by
    have := Fintype.card_le_of_surjective G.comp G.comp_surjective
    rwa [Fintype.card_fin, hcard] at this
  have hn : 0 < n := by omega
  have hm : 0 < G.braidStrands := G.braidStrands_pos hn
  have : NeZero G.braidStrands := ⟨hm.ne'⟩
  obtain ⟨-, -, hχ⟩ := gradedEulerChar_hatHomology_mul_stateSum G S u hn
  have hZ := G.mapDomain_stateSum hn
  rw [hcard] at hχ hZ
  refine mapDomain_eq_pow_mul_aeval hl hln hm hχ hZ ?_ ?_
  · rw [G.conway_eq_conwayPolynomial_braidWord L hG D o hD, Burau.aeval_conwayPolynomial,
      Burau.alexander_eq]
  · obtain ⟨start, L₀, hL₀, -⟩ := hG
    exact G.even_braidStrands_sub_exponentSum_sub L₀ start hL₀ hm

end Supplements.KnotFloer
