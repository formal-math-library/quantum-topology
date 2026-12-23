/-
The diagrams of four framed links that differ in a ball.
-/
import Canon.Lemmas.Skein.Kauffman.QuadrupleCodes

/-!
# Kauffman quadruples of framed links and of diagrams

Four framed links of `ℝ³` that are equal outside a ball, in which they are the two crossings and the
two smoothings, have diagrams that are equal outside one crossing.

## Main result

* `Skein.KauffmanSphere.exists_pd_isKauffmanQuadruple`: the four diagrams.
-/

noncomputable section

namespace Skein.KauffmanSphere

open Diagram
open scoped Manifold

/-- **Kauffman quadruples of links have diagrams that form a Kauffman quadruple.**  Here the four
framed links of `ℝ³` are equal outside a ball, in which they are a crossing, the opposite crossing
and the two smoothings, and a diagram of a framed link is one of the cores of its bands. -/
theorem exists_pd_isKauffmanQuadruple
    {Lp Lm L0 Li : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    (h : IsKauffmanQuadruple (Manifold.Orientation.euclidean 3) Lp Lm L0 Li) :
    ∃ Dp Dm D D' : PD, PD.IsKauffmanQuadruple Dp Dm D D' ∧ IsCode Lp Dp ∧ IsCode Lm Dm ∧
      (IsCode L0 D ∧ IsCode Li D' ∨ IsCode L0 D' ∧ IsCode Li D) := by
  obtain ⟨P, c, β, hp, hm, h0, hi, -⟩ := exists_isCode_of_isKauffmanQuadruple h
  refine ⟨P, P.crossingChange c, P.resolve c false, P.resolve c true, ⟨c, rfl, rfl, rfl⟩, hp, hm,
    ?_⟩
  cases β
  exacts [.inl ⟨h0, hi⟩, .inr ⟨h0, hi⟩]

end Skein.KauffmanSphere
