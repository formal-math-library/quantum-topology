/-
Recoloured ribbon graphs and Kirby colours, with downward bands for the colours.
-/
import Canon.Lemmas.CGP.RenormalizedGraph
import Canon.Lemmas.RefinedNotions.DownwardGraphs.Deformations

/-!
# Recoloured ribbon graphs with their bands reversed

Recolouring some bands of a ribbon graph commutes with reversing all its bands.  So the renormalised
invariant with Kirby colours in which downward bands stand for their colours is that of the reversed
graph in which upward bands do.

## Main results

* `RefinedNotions.isDownwardRecolouring_iff`: recoloured graphs.
* `RefinedNotions.isDownwardKirbyColouredValue_iff`: Kirby colours.
-/

open CategoryTheory Set RibbonGraphB CGP CGP.ReversedRibbons QuantumGroup UnrolledSl2

noncomputable section

namespace RefinedNotions

/-- The points of a figure with opposite directions. -/
theorem mem_image_neg_iff {C : Type*} {A : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C)}
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} :
    z ∈ (fun z => (z.1, -z.2.1, z.2.2)) '' A ↔ (z.1, -z.2.1, z.2.2) ∈ A := by
  refine ⟨?_, fun h => ⟨_, h, Prod.ext rfl (Prod.ext (neg_neg _) rfl)⟩⟩
  rintro ⟨y, hy, rfl⟩
  simpa only [neg_neg] using hy

/-- **Recolouring commutes with reversing all bands.** -/
theorem isDownwardRecolouring_iff {C : Type*} [Category C] [MonoidalCategory C]
    [RightRigidCategory C] {n : ℕ} {Λ Λ' : DownwardDiagram C}
    {κ : Fin n → Fin Λ.shape.graph.ribbons} {V : Fin n → C} :
    IsDownwardRecolouring Λ κ V Λ' ↔ Λ.reversed.IsRecolouring κ V Λ'.reversed := by
  have h (p : ℝ × ℝ × ℝ) (X Y : C) :
      ((∀ i, ∀ s ∈ Icc (0 : ℝ) 1, p ≠ Λ.reversed.strand (κ i) s) ∧ Y = X ∨
        ∃ i, ∃ s ∈ Icc (0 : ℝ) 1, p = Λ.reversed.strand (κ i) s ∧ Y = V i) ↔
      (∃ i, p ∈ Λ.shape.strand (κ i) '' Icc 0 1 ∧ Y = V i) ∨
        (∀ i, p ∉ Λ.shape.strand (κ i) '' Icc 0 1) ∧ Y = X := by
    have h (i : Fin n) : p ∈ Λ.shape.strand (κ i) '' Icc 0 1 ↔
        ∃ s ∈ Icc (0 : ℝ) 1, p = Λ.reversed.strand (κ i) s := by
      rw [← image_strand_reverseWith Λ.colouring.reversed (κ i)]
      simp only [mem_image, eq_comm (b := p)]
      rfl
    rw [or_comm]
    simp only [h, not_exists, not_and, ne_eq, exists_and_right, ← and_assoc]
  unfold IsDownwardRecolouring Diagram.IsRecolouring
  simp only [DownwardDiagram.figure_reversed, h]
  refine and_congr_right' ⟨fun h => Set.ext fun z => ?_, fun h p τ ν W => ?_⟩
  · rw [mem_image_neg_iff, h]
    simp only [mem_image_neg_iff]
    rfl
  · have h := Set.ext_iff.1 h (p, -τ, ν, W)
    simpa only [mem_image_neg_iff, neg_neg, mem_ofPred_eq] using h

variable {r : ℕ} [NeZero r] {n : ℕ} {Λ : DownwardDiagram (WeightModuleB r)} {x : ℂ}

/-- **The renormalised invariant with Kirby colours** in which downward bands stand for their
colours is that of the graph with all its bands reversed in which upward bands do. -/
theorem isDownwardKirbyColouredValue_iff {κ : Fin n → Fin Λ.shape.graph.ribbons}
    {α : Fin n → ℂ} :
    IsDownwardKirbyColouredValue r Λ κ α x ↔ IsKirbyColouredValue r Λ.reversed κ α x := by
  refine and_congr_right fun _ => exists_congr fun v => and_congr_left' <| forall₂_congr fun V _ =>
    ⟨fun ⟨Λ', h, hv⟩ => ⟨Λ'.reversed, isDownwardRecolouring_iff.1 h,
      isDownwardRenormalizedValue_iff.1 hv⟩, fun ⟨Λ', h, hv⟩ => ?_⟩
  have hΛ' := DownwardDiagram.figure_reversed_ofReversed Λ'
  refine ⟨.ofReversed Λ', isDownwardRecolouring_iff.2 ?_, isDownwardRenormalizedValue_iff.2
    (hv.of_isDeformableTo (Diagram.isDeformableTo_of_figure_eq hΛ'.symm))⟩
  unfold Diagram.IsRecolouring
  rwa [hΛ']

end RefinedNotions
