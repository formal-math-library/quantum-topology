/-
A bracket of the surgery ribbon drawn by the closure of a full turn.
-/
import Canon.SurgeredRibbon.Bracket
import Canon.Lemmas.SurgeredRibbon.Recolour
import Canon.Lemmas.RibbonGraph.SpaceDrawing

/-!
# The bracket of the closure of a full turn

`RibbonGraphB.ESRG.Rep.exists_isBracket_closure_twist`: the empty graph with the surgery ribbon
drawn by the closure of a vertical band with one full turn has a bracket, the sum over the
labels of the traces of their twists, weighted by their dimensions divided by `X`.  It is used
in counter-proofs, which need a ribbon diagram with surgery ribbons that has a bracket.
-/

open CategoryTheory MonoidalCategory Set TensorCat

universe w v u

namespace RibbonGraphB

namespace ESRG.Rep

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C]

/-- For every colour `V₀` and every set `P` of colours there are a closed ribbon `Λ`, drawn by
the closure of a vertical band of colour `V₀` with one full turn, and a ribbon diagram with
surgery ribbons `R`, with colours in `P` and an empty graph, whose bracket for the direction of
`Λ` has the value `∑_{a ∈ L} (dim a / X) tr θ_a`. -/
theorem exists_isBracket_closure_twist {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsRibbon θ)
    (L : Finset C) {X : k} (hX : X ≠ 0)
    (hX2 : X ^ 2 = ∑ a ∈ L, ribbonScalarDim k θ a ^ 2) (V₀ : C) (P : Set C) :
    ∃ (Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty)
      (R : ESRG.Rep P (Boundary.empty : Boundary C) Boundary.empty),
      Λ.figure = (RibbonDiagramB.twist (FreeMonoidalCategory.of (V₀, true)) :
        RibbonDiagramB C _ _).closure.figure ∧
      R.graph = Diagram.void Boundary.empty_pts Boundary.empty_pts ∧
      IsBracket (S := FreeMonoidalCategory.unit) (T := FreeMonoidalCategory.unit) k θ L X R Λ
        (∑ a ∈ L, (ribbonScalarDim k θ a / X) • ribbonTrace θ (θ.hom.app a)) := by
  obtain ⟨Λ, R, hΛ, hg, -, hΛR⟩ := exists_closure
    (RibbonDiagramB.twist (FreeMonoidalCategory.of (V₀, true)) : RibbonDiagramB C _ _)
    (RibbonDiagramB.figure_twist_snd _) (RibbonDiagramB.isDrawn_twist _) P
  have := RibbonDiagramB.subsingleton_ribbons_of_figure_eq_closure _
    (RibbonDiagramB.figure_twist_snd _) (RibbonDiagramB.horizontal_figure_twist _) Λ hΛ
  obtain ⟨r₀⟩ := RibbonDiagramB.nonempty_ribbons_of_figure_eq_closure _ Λ hΛ
  refine ⟨Λ, R, hΛ, hg, hθ, hX, hX2, hΛR, fun c => ribbonTrace θ (θ.hom.app (c r₀)),
    fun c hc => ?_, ?_⟩
  · obtain ⟨r₁, l, E, hl, hE, hq⟩ := exists_labelling_closure
      (fun U : C => RibbonDiagramB.twist (FreeMonoidalCategory.of (U, true)))
      (fun _ => RibbonDiagramB.figure_twist_snd _)
      (fun _ => RibbonDiagramB.horizontal_figure_twist _)
      (fun U X => RibbonDiagramB.paint_figure_twist U X true)
      (fun _ => RibbonDiagramB.isDrawn_twist _) hΛ R hg hΛR c
      (fun r => Finset.mem_coe.2 (Fintype.mem_piFinset.1 hc r))
    have hE' : E.figure = (RibbonDiagramB.twist (FreeMonoidalCategory.of (c r₀, true)) :
        RibbonDiagramB C _ _).closure.figure := by
      rw [hE, Subsingleton.elim r₁ r₀]
    exact ⟨l, hl, (RibbonDiagramB.twist (FreeMonoidalCategory.of (c r₀, true))).closure, E, hE',
      hq.symm, RibbonDiagramB.eval_closure_eq_ribbonTrace θ _⟩
  · exact (sum_piFinset_prod_smul_of_subsingleton r₀ L (fun a => ribbonScalarDim k θ a / X)
      fun c => ribbonTrace θ (θ.hom.app (c r₀))).symm

end ESRG.Rep

end RibbonGraphB
